"""Verify FVLT Rule 30 source closures and replay them in disjoint temporary roots."""
from pathlib import Path
import subprocess as sp, hashlib, sys, re, json, tempfile, os, shutil, concurrent.futures as cf
from graphlib import TopologicalSorter
here=Path(__file__).resolve().parent
root=here.parent
pins={'theorems':'5fb591588cfa869bfdc47946799b5ddd70a903d1','kernel-port':'7d665044b904117af9e82328aeb90a30692b2b85','rule30-cube':'abd14eaf1d4ed7f76f40f3b4df3d4e99aa1969ca','garden-of-mathematics':None}
math='56a005855ea17e0b0958f73ec801ae140b0a1679'
lock=here/'dependencies.json'
def check(ok,msg):
 if not ok:raise SystemExit(msg)
def digest(p):return hashlib.sha256(p.read_bytes().replace(b'\r\n',b'\n')).hexdigest()
def imports(p):
 s=p.read_text(encoding='utf-8-sig')
 return re.findall(r'^(?:public +)?import +([\w.]+)',s,re.M)
def index(folder):
 return {'.'.join(p.relative_to(folder).with_suffix('').parts):p for p in folder.rglob('*.lean')}
def plan(group,kit):
 core=index(root/'theorems')
 local=core if group=='theorems' else index(root/'projects'/group)
 own={**core,**local} if group=='kernel-port' else local
 upstream=index(kit/'lean'/'Ruliology') if kit else {}
 src={'Ruliology.'+k:v for k,v in upstream.items()}
 check(not set(src)&set(own),'unexpected kit collision')
 src.update(own)
 seed=set(local) if group=='rule30-cube' else {n for n,p in local.items() if re.search('Rule30|^FVLTS4|^S4|^FVLTWoven',n) or any(i.startswith('Ruliology.') for i in imports(p))}
 while True:
  more={n for n,p in local.items() if set(imports(p))&seed}-seed
  if not more:break
  seed.update(more)
 rows={}
 def visit(n):
  if n in rows or n.split('.')[0] in {'Init','Lean','Std','Mathlib','Lake'}:return
  check(n in src,'unresolved import '+n)
  p=src[n]
  rows[n]=dict(provider='FVLT' if n in own else 'Rule30PrizeKit',path=p.relative_to(root if n in own else kit).as_posix(),sha256=digest(p),imports=imports(p))
  for i in rows[n]['imports']:visit(i)
 for n in sorted(seed):visit(n)
 return rows,src
def replay(group,rows,src,paths):
 graph=TopologicalSorter({n:[i for i in r['imports'] if i in rows] for n,r in rows.items()})
 graph.prepare()
 with tempfile.TemporaryDirectory(prefix='fvlt-r30-') as work:
  env=dict(os.environ,LEAN_NUM_THREADS='2',LEAN_PATH=os.pathsep.join([work]+paths))
  def build(n):
   p=Path(*n.split('.')).with_suffix('.lean')
   (Path(work)/p).parent.mkdir(exist_ok=True,parents=True)
   shutil.copyfile(src[n],Path(work)/p)
   run=sp.run(['lean','-j2','-o',str(p.with_suffix('.olean')),str(p)],cwd=work,env=env,capture_output=True,text=True)
   if run.returncode:raise RuntimeError(n+'\n'+(run.stdout+run.stderr)[-2400:])
   print('compiled',group,n,flush=True)
  with cf.ThreadPoolExecutor(max_workers=3) as ex:
   while graph.is_active():
    batch=graph.get_ready()
    list(ex.map(build,batch))
    graph.done(*batch)
  sp.run(['leanchecker','-v',*sorted(rows)],cwd=work,env=env,check=True)
  print('PASS',group,len(rows),flush=True)
def main():
 home=Path(sys.argv[1]).resolve()
 db={'lean':'v4.35.0','mathlib':math,'groups':{}}
 plans={}
 for g,v in pins.items():
  rows,src=plan(g,home/v[:4] if v else None)
  plans[g]=(rows,src)
  db['groups'][g]=dict(kit=v,modules=rows)
  print(g,len(rows),sum(x['provider']=='FVLT' for x in rows.values()),flush=True)
 if '--generate' in sys.argv:
  lock.write_text(json.dumps(db,indent=2,sort_keys=True)+'\n')
  return
 check(db==json.loads(lock.read_bytes()),'dependency lock differs')
 if '--check' in sys.argv:return
 check('version 4.35.0,' in sp.check_output(['lean','--version'],text=True),'wrong Lean')
 packages=Path(sys.argv[2]).resolve()
 mp=packages/'mathlib'
 manifest=json.loads((mp/'lake-manifest.json').read_bytes())
 paths=[]
 for n,v in [('mathlib',math)]+[(p['name'],p['rev']) for p in manifest['packages']]:
  folder=packages/n
  check(sp.check_output(['git','-C',folder,'rev-parse','HEAD'],text=True).strip()==v,'wrong revision '+n)
  check(not sp.check_output(['git','-C',folder,'status','--porcelain','--untracked-files=no']), 'modified checkout '+n)
  paths.append(str(folder/'.lake/build/lib/lean'))
 for g in sys.argv[3:] or pins:replay(g,*plans[g],paths if g in ('theorems','kernel-port') else [])
if __name__=='__main__':main()

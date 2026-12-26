"""Run from a trusted Lean 4.35 Mathlib project using lake env python -B .../prepare_frontier.py."""
import os,sys,json,subprocess
from pathlib import Path
from structure253 import digest,load
from comparator import ROOT,VER
def main():
    lean=Path.home()/'.elan/toolchains'/VER/'bin'
    suffix='.exe' if os.name=='nt' else ''
    if not all((lean/(name+suffix)).is_file() for name in ('lean','leanchecker')):sys.exit('Install Lean 4.35.0 via elan and build Mathlib before preparing the two cubic challenges.')
    env=os.environ.copy()
    paths=env.get('LEAN_PATH','')
    if not paths:sys.exit('Missing LEAN_PATH. Run under lake env in a built Mathlib project.')
    env['PATH']=str(lean)+os.pathsep+env['PATH']
    env['LEAN_PATH']=str(ROOT)+os.pathsep+paths
    for name in ['cubicIngham','cubicCoordinates']:
        if not load(name,ROOT):raise ValueError(name)
    files={}
    for m in ['Mod9Energy','CubicSupport']:
        src=ROOT/(m+'.lean');target=ROOT/(m+'.olean')
        subprocess.run(['lean','-o',str(target),str(src)],env=env,cwd=ROOT,check=True)
        subprocess.run(['leanchecker',m],env=env,cwd=ROOT,check=True)
        files[src.name]=digest(src);files[target.name]=digest(target)
    (ROOT/'mathlib.path').write_text(paths,encoding='utf8')
    files['mathlib.path']=digest(ROOT/'mathlib.path')
    (ROOT/'runtime.json').write_text(json.dumps(files,sort_keys=True),encoding='utf8')
    print('Both Lean modules built and replayed.')
if __name__=='__main__':main()

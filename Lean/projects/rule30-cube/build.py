import pathlib,re,subprocess,os
seen=set()
def visit(name):
 if name in seen:return
 seen.add(name)
 path=pathlib.Path(name.replace('.','/')+'.lean')
 for dep in re.findall(r'^(?:public )?import (Ruliology[.\w]+)',path.read_text(),re.M):visit(dep)
 print(name,flush=True)
 out=path.with_suffix('.olean')
 if not out.exists(): subprocess.run(['lean','-o',str(out),str(path)],check=True,env=dict(os.environ,LEAN_PATH='.'))
visit('Ruliology.CellularAutomata.Rule30ConeWesternInfluence')

import json,subprocess,sys
from pathlib import Path
def rpc(cases):
    requests=[('initialize',dict(protocolVersion='2025-06-18',capabilities={},clientInfo={'name':'finite-test','version':'1'})),('tools/list',{})]
    requests.extend(('tools/call',dict(name=name,arguments=args)) for name,args in cases)
    data=''.join(json.dumps(dict(jsonrpc='2.0',id=i+1,method=m,params=p))+'\n' for i,(m,p) in enumerate(requests))
    p=subprocess.run([sys.executable,'-B','mcp_server.py'],input=data,text=True,capture_output=True,timeout=90,check=True)
    replies=[json.loads(line)['result'] for line in p.stdout.splitlines()]
    assert len(replies)==len(requests)
    return replies[1]['tools'],replies[2:]
if __name__=='__main__':
    tools,out=rpc([('MultiscaleSignedEnergy',dict(operation='windcap',x=x,**extra)) for x,extra in [(62,dict(row=7,detail=True)),(61,{})]])
    print(len(tools),str(out[0])[:200])
    a,b=[v['structuredContent'] for v in out]
    assert a['support']==[11,13] and [r['labels']['endpoint'] for r in a['records']]==[11,13]
    assert (b['diagonal'],b['energy'])==(21,29)
    print('WindCap PASS',a['support'],b['diagonal'],b['energy'])


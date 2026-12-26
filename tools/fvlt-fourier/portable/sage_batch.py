"""One-shot trusted Sage jobs, independent of the retained-session pool."""
import os,sys
from importlib.util import find_spec
if not sys.platform.startswith("linux"):
    raise SystemExit("Optional SageBatch requires Linux. On Windows use SageMath in WSL, or omit this optional server.")
if find_spec("sage") is None:
    raise SystemExit("SageMath missing. Activate a SageMath environment and run its Python interpreter with -B sage_batch.py.")
import hashlib,time,json,signal,subprocess,uuid,fcntl,resource
from pathlib import Path
root=Path(os.environ.get("FVLT_SAGE_DIR") or Path.home()/'.fvlt-sage').expanduser()
if not root.is_absolute():
    raise SystemExit("Use an absolute path for FVLT_SAGE_DIR.")
try:
    root.mkdir(mode=0o700,parents=True,exist_ok=True)
except OSError:
    raise SystemExit("SageBatch needs a private writable directory. Set FVLT_SAGE_DIR.") from None
schema=dict(name='SageBatch',description='Trusted Python with Sage, no retained session. Full host privileges like SageEvaluator. Use Sage syntax via Python, ** for powers. RBF and CBF use precision bits. Returns bounded stdout/stderr, artifact directory and SHA256 receipt. No automatic proof claim.',
 annotations=dict(readOnlyHint=False, destructiveHint=True, idempotentHint=False, openWorldHint=True),
 inputSchema=dict(type='object',required=['code'],additionalProperties=False,properties=dict(code=dict(type='string',maxLength=65536),precision=dict(type='integer',minimum=53,maximum=4096,default=200),timeConstraint=dict(type='integer',minimum=1,maximum=120,default=60))))
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def limits():
 resource.setrlimit(resource.RLIMIT_FSIZE,(16777216,16777216))
def run(code,precision=200,timeConstraint=60):
 if type(code)!=str or not code.strip() or len(code)>65536 or type(precision)!=int or not 53<=precision<=4096 or type(timeConstraint)!=int or not 1<=timeConstraint<=120:raise ValueError('invalid code, precision or timeConstraint')
 base=root/'batch-results';base.mkdir(mode=0o700,exist_ok=True)
 with (base/'worker.lock').open('a') as lock:
  try:fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
  except BlockingIOError:raise ValueError('Batch in progress. Retry after it finishes.')
  d=base/uuid.uuid4().hex;d.mkdir(mode=0o700)
  src=d/'job.py';src.write_text('from sage.all import *\nimport sage.version as _sv\nprint("Sage",_sv.version,flush=True)\nPREC='+str(precision)+'\nCBF=ComplexBallField(PREC)\nRBF=RealBallField(PREC)\n'+code+'\n')
  r=dict(job=d.name,artifact_dir=str(d),precision_bits=precision,started_ns=time.time_ns(),source_sha256=sha(src),timeout_seconds=timeConstraint,runner_sha256=sha(Path(__file__)))
  with (d/'stdout').open('wb') as out,(d/'stderr').open('wb') as err:
   p=subprocess.Popen([sys.executable,'-B','-u',src],cwd=d,stdin=subprocess.DEVNULL,stdout=out,stderr=err,start_new_session=True,preexec_fn=limits)
   try:r['status']='completed' if p.wait(timeout=timeConstraint)==0 else 'failed'
   except subprocess.TimeoutExpired:r['status']='timeout'
   finally:
    try:os.killpg(p.pid,signal.SIGKILL)
    except ProcessLookupError:pass
    r.update(exit=p.wait(),finished_ns=time.time_ns())
  r['files']={f.name:sha(f) for f in d.iterdir() if f.is_file() and not f.is_symlink() and f.name!='receipt.json' and f.stat().st_size<=16777216}
  receipt=d/'receipt.json';receipt.write_text(json.dumps(r,sort_keys=True))
  return dict(r,receipt_sha256=sha(receipt),**{k:(d/k).read_bytes()[-6000:].decode(errors='replace') for k in ('stdout','stderr')})
def intercept(request):
 try:
  r=run(**request['params'].get('arguments',{}))
  result={'content':[{'type':'text','text':json.dumps(r)}],'isError':r['status']!='completed'}
 except ValueError as e:
  result={'content':[{'type':'text','text':str(e)[:400]}],'isError':True}
 except TypeError:
  result={'content':[{'type':'text','text':'Expected code and optional precision and timeConstraint.'}],'isError':True}
 except OSError:
  result={'content':[{'type':'text','text':'Check the private output directory and Sage interpreter permissions.'}],'isError':True}
 except Exception:
  result={'content':[{'type':'text','text':'SageBatch failed. Check your local Sage installation.'}],'isError':True}
 return dict(jsonrpc='2.0',id=request['id'],result=result)


MAX_FRAME = 1 << 20  # wire bytes, including the line terminator


def rpc_error(code, message, rid=None):
    return dict(jsonrpc='2.0', id=rid, error=dict(code=code, message=message))


def _invalid_constant(_):
    raise ValueError('Expected finite JSON literal')


def stdio_requests(stream):
    """Read bounded JSON-RPC frames. Drain an oversized line before resuming."""
    while True:
        frame = stream.readline(MAX_FRAME + 1)
        if not frame:
            return
        if len(frame) > MAX_FRAME:
            while frame and not frame.endswith(b'\n'):
                frame = stream.readline(65536)
            print(json.dumps(rpc_error(-32600, 'Request exceeds 1 MiB')), flush=True)
            continue
        if not frame.strip():
            continue
        try:
            q = json.loads(frame.decode('utf-8'), parse_constant=_invalid_constant)
        except (ValueError, RecursionError):
            print(json.dumps(rpc_error(-32700, 'Parse error')), flush=True)
            continue
        if (not isinstance(q, dict) or q.get('jsonrpc') != '2.0'
                or not isinstance(q.get('method'), str)
                or type(q.get('id')) not in (int, str, type(None))):
            print(json.dumps(rpc_error(-32600, 'Invalid request')), flush=True)
            continue
        if q.get('id') is None:
            continue  # No responses to notifications, and never execute a notification.
        params = q.get('params', {})
        if (not isinstance(params, dict) or (q['method'] == 'tools/call'
                and (not isinstance(params.get('name'), str)
                     or not isinstance(params.get('arguments', {}), dict)))):
            print(json.dumps(rpc_error(-32602, 'Invalid params', q['id'])), flush=True)
            continue
        yield q


if __name__=='__main__':
 for q in stdio_requests(sys.stdin.buffer):
  response=dict(jsonrpc='2.0',id=q['id'])
  m=q.get('method')
  if m=='initialize':
   response['result']=dict(protocolVersion='2025-06-18',serverInfo=dict(name='fvlt-sage-batch',version='0.25.4'),capabilities=dict(tools={}))
  elif m=='tools/list':response['result']=dict(tools=[schema])
  elif m=='ping':response['result']={}
  elif m=='tools/call' and q.get('params',{}).get('name')=='SageBatch':response=intercept(q)
  else:response['error']=dict(code=-32601,message='Unsupported request')
  print(json.dumps(response),flush=True)

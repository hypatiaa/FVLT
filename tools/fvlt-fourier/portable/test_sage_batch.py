"""Optional Linux test. Activate SageMath and run python -B test_sage_batch.py."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

LIMIT = 1 << 20


def frame(rid, method, params=None):
    data = dict(jsonrpc='2.0', method=method, params={} if params is None else params)
    if rid is not None:
        data['id'] = rid
    return json.dumps(data).encode() + b'\n'


def call(i, name, **args):
    return frame(i, 'tools/call', dict(name=name, arguments=args))


def exchange(cmd, data, env):
    p = subprocess.run(cmd, input=data, capture_output=True, env=env, check=True, timeout=120)
    return [json.loads(line) for line in p.stdout.splitlines()]


def check_stream(cmd, env, *, restricted=False):
    huge = b'x' * (LIMIT + 1) + call(9, 'SageBatch', code="print('discarded')")
    raw = (b'\n \t\r\n' + frame(1, 'initialize') + frame(None, 'notifications/initialized')
           + b'not json\n\xff\n[]\n' + b'[' * 1300 + b']' * 1300 + b'\n'
           + huge + frame(2, 'tools/call', []) + frame(3, 'ping') + frame(4, 'tools/list')
           + call(None, 'SageBatch', code="print('notification')"))
    out = exchange(cmd, raw, env)
    assert [msg['id'] for msg in out] == [1, None, None, None, None, None, 2, 3, 4]
    codes = [r['error']['code'] for r in out[1:7]]
    # Deep array may pass the parser's depth limit but is never a JSON-RPC request.
    assert codes[3] in (-32700, -32600) and codes[:3] + codes[4:] == [-32700, -32700, -32600, -32600, -32602], codes
    assert out[-2]['result'] == {}
    tools = out[-1]['result']['tools']
    names = [t['name'] for t in tools]
    if not restricted:
        batch = next(t for t in tools if t['name'] == 'SageBatch')
        assert batch['annotations'] == dict(readOnlyHint=False, destructiveHint=True,
                                            idempotentHint=False, openWorldHint=True)
    else:
        assert 'SageBatch' not in names
    return names


def check_job(cmd, env):
    results = exchange(cmd, call(10, 'SageBatch', code='print(CBF.prec())') + frame(11, 'ping'), env)
    assert results[1]['result'] == {}
    job = json.loads(results[0]['result']['content'][0]['text'])
    assert job['status'] == 'completed' and job['stdout'].splitlines()[-1] == '200'
    receipt = Path(job['artifact_dir']) / 'receipt.json'
    assert hashlib.sha256(receipt.read_bytes()).hexdigest() == job['receipt_sha256']
    return receipt


if __name__ == '__main__':
    if not sys.platform.startswith('linux'):
        sys.exit('Optional SageBatch test requires Linux and SageMath.')
    with tempfile.TemporaryDirectory() as td:
        root = Path(td)
        script = root / 'sage_batch.py'
        shutil.copyfile(Path(__file__).with_name(script.name), script)
        env = dict(os.environ, HOME=td, FVLT_SAGE_DIR=str(root / 'private jobs'))
        cmd = [sys.executable, '-B', str(script)]
        assert check_stream(cmd, env) == ['SageBatch']
        assert not (root / 'private jobs/batch-results').exists()
        assert check_job(cmd, env).parents[2] == root / 'private jobs'
        print('PASS isolated SageBatch, malformed frames, notifications, recovery, 200-bit job and receipt')

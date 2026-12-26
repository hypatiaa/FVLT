"""Offline desktop regression test for Comparator and M1. No Lean execution."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from unittest.mock import patch

import comparator as c
import fidelity
import structure253 as st
import jepa

HERE = Path(__file__).resolve().parent


def reject(fn, *args, **kw):
    try:
        fn(*args, **kw)
    except ValueError:
        return
    raise AssertionError('expected rejection')


def test_contracts(tmp):
    definition = c.run('show', 'cubicIngham')['definition']
    contract = json.loads(definition[4:])
    def encode(d):
        return 'M1::' + json.dumps(d, ensure_ascii=False)
    for field in ('exponent', 'normalization'):
        a = dict(contract, **{field: {'é': '1/2'}})
        b = dict(contract, **{field: {' e\u0301 ': '0.5'}})
        assert st.compare(encode(a), encode(b)) == {}
        b[field]['é'] = '1'
        reject(st.canonical, encode(b))
        b[field] = {' ': '1'}
        reject(st.canonical, encode(b))
    for n in (1996, 1997, 2000):
        assert st.canonical(definition.ljust(n)) == st.canonical(definition)
    too_long = definition.ljust(2001)
    reject(st.canonical, too_long)
    reject(fidelity.review, definition, too_long, {})
    reading = definition.ljust(2000)
    assert fidelity.review(definition, reading, {})['match']
    mask = dict(discovery=True, visible='synthetic boundary test', baseline=[0])
    reject(jepa.run, 'mask', definition=too_long, **mask)
    t = jepa.run('mask', definition=reading, **mask)['trial']
    args = dict(method='boundary', assumptions='synthetic', values=[1])
    reject(jepa.run, 'predict', t, reading=too_long, **args)
    jepa.run('predict', t, reading=reading, **args)
    assert jepa.run('fidelity', t, reading=reading)['match']


def test_receipts(tmp):
    folder = tmp/'redirected'/'receipts'
    with patch.dict(os.environ, {'FVLT_COMPARATOR_DIR':str(folder)}):
        # Synthetic record to exercise rejection before compilation.
        info = c.run('show','rowSplit')
        reading = info['definition']
        report = c.run('fidelity','rowSplit',reading=reading)
        frozen = c.save(dict(info, operation='freeze', fidelity=report))
        key = frozen['receipt']
        assert c.read_freeze(key)['fidelity'] == report
        rec = folder/(key+'.json')
        assert rec.is_file()
        with patch.object(c, 'compile_src', side_effect=AssertionError('must not run Lean')):
            for proof in ['have h', 'exact sorry', 'rw [← h]', 'exact '+'a'*1800, 'simp\n'*33]:
                reject(c.run,'check','rowSplit',digest=info['digest'],frozen_receipt=key,proof=proof)
        rec.write_text('{}', encoding='utf8')
        reject(c.read_freeze,key)
        reject(c.read_freeze,'../bad')
        reject(c.read_freeze,'a'*64)
    with patch.dict(os.environ, {'FVLT_COMPARATOR_DIR':''}), patch.object(Path,'home',return_value=tmp):
        assert c.receipt_dir() == tmp/'.fvlt-comparator'


def test_stdio(tmp, script, version):
    home = tmp/'blank_home'
    args = {'HOME':str(home), 'USERPROFILE':str(home), 'FVLT_COMPARATOR_DIR':str(tmp/'absent')}
    env = dict(os.environ, **args)
    requests = [('initialize',dict(protocolVersion=version,capabilities={},clientInfo={'name':'smoke','version':'1'})),
                ('tools/list',{})]
    def call(operation,challenge='',**kw):
        requests.append(('tools/call',dict(name='Comparator',arguments=dict(operation=operation,challenge=challenge,**kw))))
    call('list')
    call('show','cubicIngham')
    call('show','invalid')
    call('fidelity','cubicIngham',reading='M1::not-json')
    info = c.run('show','rowSplit')
    report = c.run('fidelity','rowSplit',reading=info['definition'])
    call('check','rowSplit',digest=info['digest'],frozen_receipt='a'*64,proof='rfl')
    call('freeze','rowSplit',reading=info['definition'],fidelity_receipt=report['receipt'])
    call('list')
    body = ''.join(json.dumps(dict(jsonrpc='2.0',id=i+1,method=m,params=p))+'\n'
                   for i,(m,p) in enumerate(requests)).encode()
    raw = subprocess.check_output([sys.executable,'-B',str(script)],input=body,env=env,cwd=tmp,timeout=45)
    init,listing,*rows = [json.loads(line)['result'] for line in raw.splitlines()]
    assert init['serverInfo']['version']=='0.25.4'
    assert len(listing['tools'])==44
    if script.name=='mcp_server.py':
        assert listing['tools']==json.loads((HERE/'catalog.json').read_text(encoding='utf8'))
    data = [json.loads(row['content'][0]['text']) for row in rows]
    assert len(data[0]['challenges'])==17 and data[0]==data[-1]
    for i in [0,1,-1]:
        if version>='2025-06-18':
            assert rows[i].get('structuredContent')==data[i], (version,i,str(data[i])[:100])
        else:
            assert 'structuredContent' not in rows[i]
    for i in [2,3,4]:
        assert rows[i]['isError'] and data[i]['error']=='INVALID_ARGUMENT',data[i]
    assert data[4]['message']=='Missing or stale fidelity freeze'
    assert data[5]['error']=='STAGE_ERROR' and 'Lean 4.35.0' in data[5]['message']
    assert str(tmp) not in str([d['message'] for d in data[2:6]])
    assert not (tmp/'absent').exists()


if __name__=='__main__':
    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        with patch.dict(os.environ, {'FVLT_JEPA_DB':str(tmp/'scratch.sqlite'),'FVLT_JEPA_ISOLATED':'0'}):
            test_contracts(tmp)
            test_receipts(tmp)
            for version in ['2025-11-25','2025-06-18','2025-03-26']:
                test_stdio(tmp,HERE/('unified.py' if (HERE/'unified.py').exists() else 'mcp_server.py'),version)
    print('PASS Comparator, JEPA boundaries, private storage, blank home, three MCP protocol versions')

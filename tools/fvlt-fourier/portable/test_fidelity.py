"""Run with -B on the Nucleus test installation. Never write to production ledgers."""
import hashlib, json, tempfile
from pathlib import Path
from unittest.mock import patch
import jepa, comparator, fidelity as fd

def rejects(fn,**kw):
    try:fn(**kw)
    except ValueError:return
    raise AssertionError('unexpected acceptance')

def test(root):
    jepa.DB=root/'test.sqlite'
    mask=dict(operation='mask',visible='Full cutoff row size at 62,7',target=[2],baseline=[1])
    rejects(jepa.run,**mask)
    def trial(mode,probe=None):
        t=jepa.run(**mask,definition=fd.FULL)['trial']
        jepa.run('predict',t,method='test enumeration',assumptions='positive inputs',values=[len(fd.row(62,7,mode))],reading=mode,probe_row=fd.row(62,7,mode) if probe is None else probe)
        return t
    bad=trial(fd.DIV)
    fail=jepa.run('fidelity',bad,reading=fd.DIV)
    assert not fail['match'] and fail['differences'][0]['omitted']==[11,13]
    rejects(jepa.run,operation='freeze',trial=bad,reading=fd.DIV)
    rejects(jepa.run,operation='fidelity',trial=bad,reading=fd.FULL)
    mislabeled=trial(fd.FULL,[])
    assert not jepa.run('fidelity',mislabeled,reading=fd.FULL)['match']
    rejects(jepa.run,operation='freeze',trial=mislabeled,reading=fd.FULL)
    t=trial(fd.FULL)
    a=jepa.run('fidelity',t,reading=fd.FULL)
    assert a['match'] and not a['differences']
    rejects(jepa.run,operation='freeze',trial=t,reading=fd.FULL)
    rejects(jepa.run,operation='freeze',trial=trial(fd.FULL),reading=fd.FULL,fidelity_receipt=a['receipt'])
    f=jepa.run('freeze',t,reading=fd.FULL,fidelity_receipt=a['receipt'])
    assert jepa.run('audit',t)['fidelity']==a
    jepa.run('reveal',t,commitment=f['receipt'])
    assert jepa.run('score',t)['results']['prediction']['absolute_error_sum']==0
    print('JEPA PASS: wrong domain and mislabeled empty row rejected, reading locked, missing and cross-trial receipts blocked, correct trial frozen and revealed.')
    print('Witness',fail['differences'][0])
    for challenge,proof in [('cutoff62','decide'),('rowSplit','grind')]:
        run=comparator.run
        s=run('show',challenge)
        read=s['definition']
        args={'probe_row':[11,13]} if challenge=='cutoff62' else {}
        if args:
            assert not run('fidelity',challenge,reading=read,probe_row=[])['match']
            rejects(run,operation='freeze',challenge=challenge,reading=read,probe_row=[])
        wrong=run('fidelity',challenge,reading=fd.DIV,probe_row=[])
        assert not wrong['match']
        good=run('fidelity',challenge,reading=read,**args)
        rejects(run,operation='freeze',challenge=challenge,reading=fd.DIV,fidelity_receipt=good['receipt'],**args)
        rejects(run,operation='freeze',challenge=challenge,reading=read,**args)
        rejects(run,operation='check',challenge=challenge,digest=s['digest'],proof=proof)
        f=run('freeze',challenge,reading=read,fidelity_receipt=good['receipt'],**args)
        check=run('check',challenge,digest=s['digest'],proof=proof,frozen_receipt=f['receipt'])
        assert check['status']=='accepted',check['diagnostic']
        print('Comparator PASS:',challenge,check['status'],check['axioms'],check['source_sha256'])
if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp, patch.object(Path,'home',return_value=Path(tmp)):
        print('Scope: isolated ledger and comparator receipts')
        # Locate the installed compiler while storing receipts in an isolated directory.
        import os
        original=comparator.compile_src
        def compile_in_home(*args):
            with patch.object(Path,'home',return_value=Path(os.environ.get('USERPROFILE') or os.environ['HOME'])):
                return original(*args)
        with patch.object(comparator,'compile_src',compile_in_home):
            test(Path(tmp))

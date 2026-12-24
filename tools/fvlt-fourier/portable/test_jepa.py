import tempfile,sqlite3,sys
if hasattr(sys.stdout, 'reconfigure'): sys.stdout.reconfigure(encoding='utf8')
from pathlib import Path
import jepa
from jepa import run
def fails(op,**kw):
 try:run(op,t,**kw)
 except ValueError:return
 raise AssertionError(op)
with tempfile.TemporaryDirectory() as folder:
 jepa.DB=Path(folder)/'test.db'
 for args,vals in [(dict(cutoffs=[1418]),[2848]),(dict(visible='toy',target=[7,-3],baseline=[0,0]),[6,-3])]:
  if 'visible' in args:args['definition']='toy-v1'
  t=run('mask',**args)['trial']
  assert 'target' not in run('observe',t)['visible']
  fails('freeze');fails('reveal');fails('score');fails('predict',values=[])
  reading=run('observe',t)['visible']['definition']
  run('predict',t,reading=reading,method='test',assumptions='integers',values=vals)
  fails('predict');fails('reveal')
  h=run('freeze',t,reading=reading,fidelity_receipt=run('fidelity',t,reading=reading)['receipt'])['receipt'];fails('freeze');fails('reveal',commitment='wrong')
  assert run('audit',t)['revealed'] is None
  y=run('reveal',t,commitment=h)['target'];fails('reveal',commitment=h)
  score=run('score',t)['results']['prediction']
  assert score['underestimates']==int(len(vals)==2) and ('violations' in score)==(len(vals)==1)
  print(run('formalize',t)['lean'])
  assert len(run('audit',t)['events'])==4
  with sqlite3.connect(jepa.DB) as db:db.execute("UPDATE events SET digest='changed' WHERE id=? AND seq=2",(t,))
  db.close();fails('audit')
 print('PASS phase, signed vector, state and tamper tests')

# Unseen discovery
 t=run('mask',discovery=True,definition='exact',visible='example',baseline=[0])['trial']
 run('predict',t,reading='exact',method='toy',assumptions='integers',values=[1])
 receipt=run('fidelity',t,reading='exact')['receipt']
 h=run('freeze',t,reading='exact',fidelity_receipt=receipt)['receipt']
 fails('reveal',commitment=h,target=[1])
 run('reveal',t,commitment=h,target=[1],evidence_source='fixture',evidence_sha256='a'*64)
 assert run('score',t)['results']['prediction']['absolute_error_sum']==0

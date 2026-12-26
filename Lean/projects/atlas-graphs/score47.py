import jepa as j,json,hashlib
from pathlib import Path
e=Path('matching47.json');a=json.load(open('lock47.json'))
print(j.run('reveal',a['trial'],commitment=a['receipt'],target=[r['remaining'] for r in json.loads(e.read_text())],evidence_source=e.name,evidence_sha256=hashlib.sha256(e.read_bytes()).hexdigest())['receipt'])
print(j.run('audit',a['trial'])['chain_valid'])

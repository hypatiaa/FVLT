"""Structured statement comparison. No expression evaluation or natural language entailment."""
import json,hashlib,unicodedata
from fractions import Fraction
from pathlib import Path
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def unique(pairs):
 d=dict(pairs)
 if len(d)!=len(pairs):raise ValueError('duplicate field')
 return d
def label(v):
 if type(v)!=str or not v.strip():raise ValueError('nonempty mathematical symbol required')
 return unicodedata.normalize('NFC',v.strip())
def labels(v):
 if type(v)!=list:raise ValueError('expected list')
 a=sorted(map(label,v))
 if len(set(a))!=len(a):raise ValueError('duplicate assumption')
 return a
def canonical(s):
 if len(s)>1996:raise ValueError('contract too long')
 d=json.loads(s[4:],object_pairs_hook=unique)
 if not isinstance(d,dict) or set(d)!={'domain','quantifiers','normalization','exponent','hypotheses','independent','goal'}:raise ValueError('use math contract fields from Comparator show')
 d['domain']=label(d['domain']);d['goal']=label(d['goal'])
 for k in ('hypotheses','independent'):d[k]=labels(d[k])
 if not isinstance(d['quantifiers'],list) or not d['quantifiers']:raise ValueError('ordered quantifiers required')
 for q in d['quantifiers']:
  if not isinstance(q,list) or len(q)!=3:raise ValueError('use [forall/exists,variable,domain]')
  q[:]=list(map(label,q));q[0]={'∀':'forall','∃':'exists'}.get(q[0],q[0])
  if q[0] not in ('forall','exists'):raise ValueError('invalid quantifier')
 if len(set(q[1] for q in d['quantifiers']))!=len(d['quantifiers']):raise ValueError('duplicate variable')
 for k in ('normalization','exponent'):
  if not isinstance(d[k],dict) or not d[k]:raise ValueError('use a map of rational parameters')
  for key,v in d[k].items():
   import re
   if type(v)!=str or not re.fullmatch(r'-?[0-9]{1,30}(?:/[1-9][0-9]{0,29}|[.][0-9]{1,30})?',v):raise ValueError('use rational strings')
   d[k][key]=str(Fraction(v))
 return d
def compare(a,b):
 x=canonical(a);y=canonical(b)
 diffs={k:dict(expected=x[k],observed=y[k]) for k in sorted(x) if x[k]!=y[k]}
 violations=sorted(set(y['hypotheses']) & (set(x['independent'])|{x['goal']}))
 if violations:diffs['circular_or_forbidden']=violations
 return diffs
def load(name,root):
 path=root/(name+'.json')
 if not path.exists():return None
 m=json.loads(path.read_text())
 if m['prefix']!=digest(root/(name+'.prefix')):raise ValueError('locked Lean statement changed')
 for key,h in m['dependencies'].items():
  if digest(root/key)!=h:raise ValueError('dependency changed '+key)
 return m


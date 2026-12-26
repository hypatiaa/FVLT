import networkx as nx, itertools as it, math,json
from collections import Counter
def check(name,G):
 assert nx.is_directed_acyclic_graph(G)
 H=nx.transitive_reduction(G)
 rows=[]
 for J in [G,H]:
  P={}
  for x,b in J.edges:
   for y in J[b]:P.setdefault((x,y),[]).append(b)
  diamonds=0;covered=set();w=[]
  for (x,y),bs in P.items():
   for b,c in it.combinations(bs,2):
    if J.has_edge(x,y) or J.has_edge(b,c) or J.has_edge(c,b):continue
    diamonds+=1;covered.update([(x,b),(b,y),(x,c),(c,y)])
   if len(bs)>2:w.append([x,y,sorted(bs)])
  rows.append(dict(edges=J.size(),diamonds=diamonds,covered=len(covered),forks=len(w)))
  if J is H:
   print(name,len(G),rows)
   if w:print('fork',min(w,key=lambda a:len(a[2])))
   D={x:nx.descendants(H,x)|{x} for x in H}
   U={x:nx.ancestors(H,x)|{x} for x in H}
   counts=Counter();best=[]
   for x in sorted(H):
    for y in sorted(D[x]):
     V=D[x]&U[y]
     if len(V)<4:continue
     J=H.subgraph(V)
     # Test an exact interval isomorphism to a product of chains via join irreducibles.
     irr=[a for a in V if J.in_degree(a)==1]
     L=nx.Graph();L.add_nodes_from(irr);L.add_edges_from((a,b) for a in irr for b in irr if a!=b and b in D[a])
     C=sorted([sorted(c) for c in nx.connected_components(L)],key=lambda c:(len(c),c))
     if len(C)<2 or math.prod(len(c)+1 for c in C)!=len(V) or any(L.subgraph(c).size()!=len(c)*(len(c)-1)//2 for c in C):continue
     z={a:tuple(len(U[a]&set(c)) for c in C) for a in V}
     if len(set(z.values()))!=len(V):continue
     if not all((b in J[a])==(sum(q-p for p,q in zip(z[a],z[b]))==1 and all(p<=q for p,q in zip(z[a],z[b]))) for a in V for b in V):continue
     counts[tuple(len(c)+1 for c in C)]+=1
     if len(V)>len(best):best=sorted((t,a) for a,t in z.items())
   print('grids',counts,'example',best if len(best)<=10 else len(best))
G=nx.DiGraph()
for s in open('extract42.log'):
 t,x,y,*r=s.strip().split('|')
 if t=='N':G.add_node(x)
 else:G.add_edge(x,y)
check('Lean',G)
check('Pilot',nx.DiGraph([s.strip().split(' -> ') for s in open('direct41.log')]))
for n in [720,1001,720720]:
 ds=[d for d in range(1,n+1) if n%d==0]
 ps=[p for p in ds if p>1 and all(p%d for d in range(2,math.isqrt(p)+1))]
 check(n,nx.DiGraph([(d,d*p) for d in ds for p in ps if n%(d*p)==0]))

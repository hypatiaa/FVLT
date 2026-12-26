import networkx as nx,json,itertools
from collections import defaultdict,Counter
data=[]
for pop in json.load(open('residual47.json')):
 G=nx.Graph();groups=defaultdict(lambda:[[],[]]);left=set();weights={};layers={}
 for n,z,fs in pop:
  G.add_node(n);weights[n]=z;layers[n]=len(fs)
  if z>0:left.add(n)
  for p in fs:groups[n//p][int(z>0)].append(n)
 for neg,pos in groups.values():G.add_edges_from(itertools.product(pos,neg))
 M=nx.bipartite.maximum_matching(G,top_nodes=left)
 cover=nx.bipartite.to_vertex_cover(G,M,top_nodes=left)
 pairs=sorted((a,b) for a,b in M.items() if a<b)
 assert len(cover)==len(pairs) and all(a in cover or b in cover for a,b in G.edges)
 assert all(G.has_edge(a,b) and weights[a]==-weights[b] and layers[a]==layers[b] for a,b in pairs)
 assert len(set(itertools.chain.from_iterable(pairs)))==2*len(pairs)
 counts=Counter(layers[n] for n in G if n not in M)
 print(len(G),G.size(),len(pairs),len(G)-len(M),counts, 'signed',sum(weights[n] for n in G if n not in M))
 data.append(dict(edges=G.size(),pairs=pairs,cover=sorted(cover),remaining=len(G)-len(M)))
json.dump(data,open('matching47.json','w'))

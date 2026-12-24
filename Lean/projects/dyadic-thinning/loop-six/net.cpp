#include<bits/stdc++.h>
using namespace std;
struct Edge {int to,rev,c;};
vector<vector<Edge>> G(2);
int node(){G.emplace_back();return G.size()-1;}
const int inf=1000000000;
void linkE(int a,int b,int c=inf){int x=G[a].size(),y=G[b].size();G[a].push_back({b,y,c});G[b].push_back({a,x,0});}
vector<int>dist,cur;
bool bfs(){dist.assign(G.size(),-1);queue<int>q;q.push(0);dist[0]=0;
while(!q.empty()){int u=q.front();q.pop();for(auto &e:G[u])if(e.c&&dist[e.to]<0)dist[e.to]=dist[u]+1,q.push(e.to);}
return dist[1]>=0;}
int dfs(int u,int x){if(!x||u==1)return x;int r=x;
for(int &i=cur[u];i<int(G[u].size());i++){Edge&e=G[u][i];if(e.c&&dist[e.to]==dist[u]+1){int y=dfs(e.to,min(e.c,r));r-=y;e.c-=y;G[e.to][e.rev].c+=y;if(!r)break;}}
return x-r;}
struct Tree{
 vector<int> lab,nd;
 void build(){int n=lab.size();nd.resize(2*n);for(int i=n-1;i>0;i--){nd[i]=node();linkE(nd[i],nd[2*i]);linkE(nd[i],nd[2*i+1]);}}
 void query(int u,int z){int n=lab.size(),l=n,r=n+int(upper_bound(lab.begin(),lab.end(),z)-lab.begin());while(l<r){if(l%2)linkE(u,nd[l++]);if(r%2)linkE(u,nd[--r]);l/=2;r/=2;}}
};
int main(int argc,char**argv){
 const int n=stoi(argv[1])+1;
 vector<vector<int>>fac(n);
 for(int i=2;i<n;i++)if(fac[i].empty())for(int j=i;j<n;j+=i)fac[j].push_back(i);
 vector<int>A(n),B(n),D(n),S(n);int i,k,a,b,need=0;
 while(cin>>i>>a>>b>>k){assert(k==int(fac[i].size()));A[i]=a;B[i]=b;need+=b;}
 assert(need<inf/2);
 if(string(argv[1]).find(".dense")!=string::npos)for(int&v:A)if(v<=4)v=0;
 map<array<int,3>,Tree> tree;
 auto each=[&](int v,int t,auto use){int m=fac[v].size();for(int mask=0;mask<(1<<m);mask++)if(__builtin_popcount(mask)==t){int p=1;for(int l=0;l<m;l++)if(mask>>l&1)p*=fac[v][l];use(p);}};
 for(i=1;i<n;i++)if(A[i]){S[i]=node();linkE(S[i],1,A[i]);int m=fac[i].size();
 for(int t=max(0,m-1);t<=m;t++)each(i,t,[&](int p){tree[{i%6,m,p}].lab.push_back(i);});}
 for(auto &[key,t]:tree){t.nd.resize(2*t.lab.size());int u=t.lab.size();for(int l:t.lab)t.nd[u++]=S[l];t.build();}
 for(i=1;i<n;i++)if(B[i]){D[i]=node();linkE(0,D[i],B[i]);int m=fac[i].size();
 for(int d=1;d<=m;d++){int t=max(0,(m+d-2)/2);if(t>d)continue;each(i,t,[&](int p){auto it=tree.find({i%6,d,p});if(it!=tree.end())it->second.query(D[i],(2*i+2)/3);});}}
 int flow=0;while(bfs()){cur.assign(G.size(),0);flow+=dfs(0,inf);}
 if(need==flow){
 vector<int> who(G.size());for(int q=1;q<n;q++)if(S[q])who[S[q]]=q;
 ofstream cert(string(argv[1])+".flow");
 // Node 0 is source. From bills to trees and donors, all forward arcs originally had capacity inf.
 function<void(int,int,int)> push=[&](int bill,int u,int amount){
 if(who[u]){cert<<bill<<" "<<who[u]<<" "<<amount<<"\n";return;}
 for(auto&e:G[u])if(e.to!=0&&e.c>inf/2){auto &rev=G[e.to][e.rev];int z=min(amount,rev.c);if(z){rev.c-=z;push(bill,e.to,z);amount-=z;if(!amount)return;}}assert(!amount);};
 for(int q=1;q<n;q++)if(D[q])push(q,D[q],B[q]);}
 int demand=0,slots=0;ofstream out(string(argv[1])+".witness");for(i=1;i<n;i++){
 if(D[i]&&dist[D[i]]>=0){demand+=B[i];out<<"B "<<i<<"\n";}
 if(S[i]&&dist[S[i]]>=0){slots+=A[i];out<<"A "<<i<<"\n";}}
 assert(need-flow==demand-slots);cout<<argv[1]<<" demand "<<need<<" flow "<<flow<<" cut "<<demand<<" "<<slots<<" deficit "<<need-flow<<endl;
}

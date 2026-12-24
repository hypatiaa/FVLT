
#include <bits/stdc++.h>
using namespace std;
using L=long long;
struct Dinic{
  struct E{int to,rev;L cap;};
  vector<vector<E>> g; vector<int> level,it;
  Dinic(int n):g(n),level(n),it(n){}
  void add(int v,int to,L cap){ g[v].push_back({to,(int)g[to].size(),cap}); g[to].push_back({v,(int)g[v].size()-1,0}); }
  bool bfs(int s,int t){ fill(level.begin(),level.end(),-1); queue<int>q; level[s]=0;q.push(s); while(!q.empty()){int v=q.front();q.pop();for(auto&e:g[v])if(e.cap>0&&level[e.to]<0){level[e.to]=level[v]+1;q.push(e.to);}} return level[t]>=0; }
  L dfs(int v,int t,L f){ if(v==t)return f; for(int&i=it[v];i<(int)g[v].size();i++){auto&e=g[v][i];if(e.cap>0&&level[e.to]==level[v]+1){L z=dfs(e.to,t,min(f,e.cap));if(z){e.cap-=z;g[e.to][e.rev].cap+=z;return z;}}} return 0; }
  L flow(int s,int t){ L f=0; while(bfs(s,t)){fill(it.begin(),it.end(),0); while(true){L z=dfs(s,t,LLONG_MAX);if(!z)break;f+=z;}} return f; }
};
struct DSU{ vector<int>p; DSU(int n):p(n,-1){} int find(int x){return p[x]<0?x:p[x]=find(p[x]);} void join(int a,int b){a=find(a);b=find(b);if(a==b)return;if(p[a]>p[b])swap(a,b);p[a]+=p[b];p[b]=a;} };
int main(int argc,char**argv){
  cout<<"h,D,margin,donors,debtors,isolatedDebt,isolatedCount,directUncovered,componentUncovered\n";
  for(int ai=1;ai<argc;ai++){
    int h=atoi(argv[ai]); L x=(1LL*h*h+2)/3;
    vector<int>w(h+1,1),s(h+1),p(h+1),c4(h+1),c5(h+1);
    for(int i=2;i<=h;i++) if(!s[i]){
      for(int k=i;k<=h;k+=i) s[k]=1,w[k]*=-1;
      for(L k=1LL*i*i;k<=h;k+=i*i) w[k]=0;
    }
    for(int i=1;i<=h;i++) p[i]=p[i-1]+((i%2&&i%3)?w[i]:0);
    vector<int> rows;
    for(int d=5;d<h;d++) if(w[d]&&d%2&&d%3){
      L t=6*x/d,c[8]={};
      for(L n=t/h;n*(n+1)*48<=t;n++){
        L hi=min<L>(h,t/n),lo=max<L>({t/(n+1),d,h/d,n});
        if(hi<=lo) break;
        int r=abs(p[hi]-p[lo]); if(r>16) c[__lg(r-1)]++;
      }
      c4[d]=c[4];c5[d]=c[5]; rows.push_back(d);
    }
    int R=rows.size(); vector<int> idx(h+1,-1); for(int i=0;i<R;i++)idx[rows[i]]=i;
    vector<L> sur(R),debt(R); L D=0,S=0;
    for(int i=0;i<R;i++){ L a=c4[rows[i]],b=c5[rows[i]]; sur[i]=max(0LL,a*a-4*b*b);debt[i]=max(0LL,4*b*b-a*a);D+=debt[i];S+=sur[i]; }
    vector<int> donors,debtors; for(int i=0;i<R;i++){if(sur[i]>0)donors.push_back(i);if(debt[i]>0)debtors.push_back(i);}
    L isolated=0;int isolatedCount=0;
    for(int j:debtors){ bool any=false; for(int i:donors) if(std::gcd(rows[i],rows[j])>1){any=true;break;} if(!any){isolated+=debt[j];isolatedCount++;} }
    int nd=donors.size(),nb=debtors.size(),src=0,doff=1,boff=1+nd,snk=boff+nb;
    Dinic din(snk+1);
    for(int a=0;a<nd;a++) din.add(src,doff+a,sur[donors[a]]);
    for(int b=0;b<nb;b++) din.add(boff+b,snk,debt[debtors[b]]);
    for(int a=0;a<nd;a++) for(int b=0;b<nb;b++) if(std::gcd(rows[donors[a]],rows[debtors[b]])>1) din.add(doff+a,boff+b,LLONG_MAX);
    L flow=din.flow(src,snk), directUnc=D-flow;
    DSU dsu(R); map<int,int> first;
    for(int i=0;i<R;i++){ int z=rows[i]; for(int q=2;q*q<=z;q++) if(z%q==0){ while(z%q==0)z/=q; if(!first.count(q))first[q]=i; else dsu.join(i,first[q]); } if(z>1){int q=z;if(!first.count(q))first[q]=i;else dsu.join(i,first[q]);} }
    map<int,pair<L,L>> comp;
    for(int i=0;i<R;i++){auto&v=comp[dsu.find(i)];v.first+=debt[i];v.second+=sur[i];}
    L compUnc=0; for(auto&kv:comp) compUnc+=max(0LL,kv.second.first-kv.second.second);
    cout<<h<<","<<D<<","<<(S-D)<<","<<donors.size()<<","<<debtors.size()<<","<<isolated<<","<<isolatedCount<<","<<directUnc<<","<<compUnc<<"\n";
  }
}

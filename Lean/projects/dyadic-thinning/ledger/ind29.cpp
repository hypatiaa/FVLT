#include <bits/stdc++.h>
using namespace std;
using Z=long long;
int main(){
 int N=100000000; vector<signed char> m(N+1,2);vector<int> p;m[1]=1;
 for(int i=2;i<=N;i++){
 if(m[i]==2){m[i]=-1;p.push_back(i);}
 for(int q:p){if(q>N/i)break;if(i%q==0){m[i*q]=0;break;}m[i*q]=-m[i];}}
 int a[]={1,5,7,11,13,17,19,23,25,29,31,35};
 Z v[36]={},best=0,peak=0,subpeak=0;int where=1,sp=1,uf=0,df=0,tf=0,cf=0;
 for(int x=1;x<=N;x++){
 if(x%2==0)v[(x/2)%36]-=m[x/2];
 v[x%36]+=m[x];if(x<1000)continue;
 Z cost=LLONG_MAX,V=0,D=0;
 for(int j:a){D+=v[j]*v[j];V+=v[j];}
 for(int u:a){Z s=0;for(int j:a){Z t=v[j]+v[(j*u)%36];s+=t*t;}cost=min(cost,3*s);}
 Z sub=0;for(int b:{1,5,7}){Z t=v[b]+v[36-b]+v[b*17%36]+v[b*19%36];sub+=3*t*t;}
 assert(cost>=V*V && sub>=V*V);
 if(cost*where>peak*x){peak=cost;where=x;}
 if(sub*sp>subpeak*x){subpeak=sub;sp=x;}
 uf+=cost>x;df+=6*D>x;tf+=sub>x;cf+=V*V>D;
 if(x==6227||x==30777349){cout<<x<<" V "<<V<<" D "<<D<<" cost "<<cost<<" sub "<<sub<<" vector ";for(int j:a)cout<<v[j]<<" ";cout<<endl;}
 }
 cout<<"failPair "<<uf<<" peak "<<peak<<"/"<<where<<" fail6D "<<df<<" failSub "<<tf<<" subPeak "<<subpeak<<"/"<<sp<<" positiveCross "<<cf<<endl;
}

#include<bits/stdc++.h>
using namespace std;
using L=long long;
L h;vector<int> mu,p;int nodes,depth; L failed,covered;
pair<int,int> bounds(L l,L u){
 int a=p[l],b=a;
 for(;l<=u;l++){a=min(a,p[l]);b=max(b,p[l]);}
 return {a,b};
}
void test(L x,L y,int k){
 ++nodes;depth=max(depth,k);
 L A[6]={},B[6]={},worst[6]={},first[6]={},start[6]={},need[6]={};
 vector<L> stock(h+1),cost(h+1);L loss[6][4]={};for(L d=97;d<h-48;d++)if(mu[d]){
 L a=0,b=0;
 for(L n=6*x/(d*h);(n+1)*48<h && n*(n+1)*48<=6*y/d;n++){
 L H=min(h,6*x/(d*n)),J=min(h,6*y/(d*n));
 L U=max({n,d,h/d,6*x/(d*(n+1))}),V=max({n,d,h/d,6*y/(d*(n+1))});
 if(J<=U+47)continue;
 auto [il,ih]=bounds(H,J);auto [ol,oh]=bounds(U,min(V,h));
 int lower=max({0,il-oh,ol-ih}),upper=max(ih-ol,oh-il);
 if(H>V&&lower>16&&upper<=32)++a;
 if(J>=U+97&&upper>32&&lower<=64)++b;
 }
 int r=d%6;A[r]+=a*a;B[r]+=4*b*b;stock[d]=A[r];cost[d]=4*b*b;
 if(a&&!start[r])start[r]=d;if(b&&!need[r])need[r]=d;
 if(A[r]<B[r]&&!first[r])first[r]=d;
 worst[r]=max(worst[r],B[r]-A[r]);
 }
 L paid[6]={};L demand[6]={};for(L d=1;d<=h;d++){if(!stock[d])stock[d]=paid[d%6];paid[d%6]=stock[d];}
L maxq=0;for(int r:{1,5}){
 L s=r,q=1,D=0,S=0,T=0,U=0,firstQ=0,firstD=0,firstS=0;
 for(L d=r;d<=h;d+=6)if(cost[d]){
 demand[r]+=cost[d];
 while(s<=d&&stock[s]<demand[r])s+=6;
 L needQ=s>d?1000000000:d/(d-s+1)+1;
 if(!firstD)firstQ=needQ,firstD=d,firstS=s;
 if(needQ>q)q=needQ,D=d,S=s,T=demand[r],U=s>d?stock[d]:(s>=6?stock[s-6]:0);
 if(s>d)break;
 }
 maxq=max(maxq,q);cout<<h<<","<<x<<","<<y<<","<<r<<","<<q<<","<<D<<","<<S<<","<<T<<","<<U<<","<<firstQ<<","<<firstD<<","<<firstS<<"\n";}
 if(maxq>3 && x<y){L m=(x+y)/2; test(x,m,k+1);test(m+1,y,k+1);}
}
int main(int argc,char**argv){
cout<<"h,x,y,r,q,d,s,demand,priorSupply,firstQ,firstD,firstS\n";
for(int ai=1;ai<argc;ai++){
 h=atoll(argv[ai]);mu.assign(h+1,1);p.assign(h+1,0);
 for(L i=2;i<=h;i++)if(!p[i]){
 for(L t=i;t<=h;t+=i)mu[t]*=-1,p[t]=1;
 for(L t=i*i;t<=h;t+=i*i)mu[t]=0;}
 vector<int>sign;
 for(int i=1;i<=h;i++){if(gcd(i,6)!=1)mu[i]=0;if(mu[i])sign.push_back(mu[i]);}
 reverse(sign.begin(),sign.end());
 if(getenv("MIX"))shuffle(sign.begin(),sign.end(),mt19937(3661));
 for(int i=1;i<=h;i++){p[i]=p[i-1];if(mu[i]){p[i]+=getenv("PLUS")?1:sign.back();sign.pop_back();}}
 nodes=depth=failed=covered=0;L x=(h*h+2)/3,y=((h+1)*(h+1)-1)/3;if(getenv("EXACT")){L t=x+(y-x)/2;test(t,t,0);}else test(x,y,0);
 if(false)cerr<<h<<" "<<nodes<<" "<<depth<<" "<<covered<<" "<<y-x+1<<" "<<failed<<endl;
}}

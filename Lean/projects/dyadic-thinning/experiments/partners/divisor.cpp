#include<bits/stdc++.h>
using namespace std;using L=long long;
int main(int argc,char**argv){
cout<<"h,x,D,EminusD,shared,coprime,localPositive,restrictedPositive,sharedPositive,sharedMass,totalMass"<<endl;
for(int z=1;z<argc;z++){
L h=stoll(argv[z]),x=(h*h+2)/3;
vector<int>w(h+1,1),s(h+1),cnt(h+1),sums(h+1),ps(h+1),pc(h+1),used;
vector<vector<int>> divisors(h+1);
for(L i=2;i<=h;i++)if(!s[i]){
for(L k=i;k<=h;k+=i)s[k]=1,w[k]*=-1;
for(L k=i*i;k<=h;k+=i*i)w[k]=0;}
for(int i=1;i<=h;i++){
if(i%2==0||i%3==0)w[i]=0;
pc[i]=pc[i-1]+(w[i]!=0);ps[i]=ps[i-1]+w[i];}
for(int g=5;g<=h;g++)if(w[g])for(int e=g;e<=h;e+=g)if(w[e])divisors[e].push_back(g);
L D=0,E=0,S=0,C=0,P=0,R=0,SP=0,SM=0,TM=0;
for(int d=5;d<h;d++)if(w[d]){
 L t=6*x/d;
 for(L n=t/h;n*(n+1)<=t;n++){
 L b=min(h,t/n),a=max<L>({t/(n+1),d,h/d,n});if(b<=a)break;
 L m=pc[b]-pc[a],v=ps[b]-ps[a];D+=m*n;if(m<2)continue;
 L all=v*v-m,shared=0,mass=0;
 used.clear();
 for(int e=a+1;e<=b;e++)if(w[e])for(int g:divisors[e])if(g<=b-a){
 if(!cnt[g]++)used.push_back(g);sums[g]+=w[e];}
 for(int g:used){
 shared-=w[g]*(1LL*sums[g]*sums[g]-cnt[g]);
 mass-=w[g]*(1LL*cnt[g]*(cnt[g]-1));
 sums[g]=cnt[g]=0;}
 L co=all-shared;
 assert(abs(shared)<=mass&&abs(co)<=m*(m-1)-mass);
 E+=n*all;S+=n*shared;C+=n*co;P+=n*max(0LL,all);R+=n*(max(0LL,shared)+max(0LL,co));SP+=n*max(0LL,shared);SM+=n*mass;TM+=n*m*(m-1);
 }}
cout<<h<<","<<x<<","<<D<<","<<E<<","<<S<<","<<C<<","<<P<<","<<R<<","<<SP<<","<<SM<<","<<TM<<endl;
}}

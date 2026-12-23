#include<bits/stdc++.h>
using namespace std;using L=long long;
int main(){
cout<<"h,x,diag,mu,positive,rand1,rand2,rand3,heavyMu,priceMu,Q4,topLoad\n";
for(L h:{4099,8209,16393,32779,65543,131101,262147,300293,524309,720727,1048583,2097169,4194319}){
 L x=(h*h+2)/3; vector<int>w(h+1,1),s(h+1);
 for(L i=2;i<=h;i++)if(!s[i]){
 for(L k=i;k<=h;k+=i)s[k]=1,w[k]*=-1;
 for(L k=i*i;k<=h;k+=i*i)w[k]=0;}
 mt19937 rng(9173);
 vector<array<int,5>>p(h+1);
 for(int i=1;i<=h;i++){
 if(i%2==0||i%3==0)w[i]=0;
 p[i]=p[i-1];if(w[i]){p[i][0]+=w[i];p[i][1]++;for(int k=2;k<5;k++)p[i][k]+=(rng()&1)?1:-1;}}
 L diag=0,z[5]={},heavy=0,Q[32]={};
 for(int d=5;d<h;d++)if(w[d]){
 L t=6*x/d,c[32]={};
 for(L n=t/h;n*(n+1)<=t;n++){
 L b=min(h,t/n),a=max<L>({t/(n+1),d,h/d,n});
 if(b<=a)break;
 diag+=n*(p[b][1]-p[a][1]);
 for(int k=0;k<5;k++){L v=p[b][k]-p[a][k];z[k]+=n*v*v;
 if(!k&&abs(v)>16){heavy+=n*v*v;c[__lg(abs(v)-1)]++;}}}
 for(int k=4;k<32;k++)Q[k]+=c[k]*c[k];}
 L price=0,top=0;for(int j=4;j<31;j++){L bill=(1LL<<(2*j))*Q[j];price+=bill;if(j>4)top=max(top,bill/256);}
 assert(price<=2*heavy);
 cout<<h<<","<<x<<","<<diag;for(auto v:z)cout<<","<<v;cout<<","<<heavy<<","<<price<<","<<Q[4]<<","<<top<<endl;
}}

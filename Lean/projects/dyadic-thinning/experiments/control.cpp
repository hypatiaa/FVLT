#include<bits/stdc++.h>
using namespace std;
using L=long long;
int main(){
cout<<"mode,h,j,Qj,Qnext,failedRows,localDebt,failedBlocks,maxPrefixDebt,baseDebt,quarterDebt"<<endl;
for(int mode=0;mode<3;mode++)for(int h:{90000,180000,360000,720720,1000000,1441440,2000000}){
L x=(1LL*h*h+2)/3;
vector<int>w(h+1,1),s(h+1),p(h+1);
for(int i=2;i<=h;i++)if(!s[i]){
for(int k=i;k<=h;k+=i)s[k]=1,w[k]*=-1;
for(L k=1LL*i*i;k<=h;k+=1LL*i*i)w[k]=0;}
mt19937 rng(357);for(int i=1;i<=h;i++)if(w[i] && mode) w[i]=(mode==1?1:((rng()&1)?1:-1));for(int i=1;i<=h;i++)p[i]=p[i-1]+((i%2&&i%3)?w[i]:0);
L half[32]={},worst[32]={};vector<array<int,14>> rows(h/2+1);L Q[32]={},B[32][32]={},bad[32]={},debt[32]={},mx[32]={},f[32]={},a[32]={},b[32]={};
for(int d=5;d<h;d++){if(d%4==0)for(int j=4;j<13;j++)half[j]+=1LL*rows[d/4][j]*rows[d/4][j];if(w[d]&&d%2&&d%3){
L t=6*x/d,c[32]={};
for(L n=t/h;n*(n+1)*48<=t;n++){
L hi=min<L>(h,t/n),lo=max<L>({t/(n+1),d,h/d,n});
if(hi<=lo)break;
int r=abs(p[hi]-p[lo]);if(r>16) c[__lg(r-1)]++;
}
for(int j=4;j<24;j++){if(d<=h/2&&j<14) rows[d][j]=c[j];Q[j]+=c[j]*c[j];B[__lg(d)][j]+=c[j]*c[j];}
for(int j=4;j<23;j++){
L z=4*c[j+1]*c[j+1]-c[j]*c[j];
if(z>0){bad[j]++;debt[j]+=z;if(!f[j])f[j]=d,a[j]=c[j],b[j]=c[j+1];}
worst[j]=max(worst[j],4*Q[j+1]-half[j]);mx[j]=max(mx[j],4*Q[j+1]-Q[j]);}}}
for(int j=4;j<23;j++)if(Q[j+1]){
int k=0;for(auto&r:B)k+=4*r[j+1]>r[j];
cout<<mode<<","<<h<<","<<j<<","<<Q[j]<<","<<Q[j+1]<<","<<bad[j]<<","<<debt[j]<<","<<k<<","<<mx[j]<<","<<(1LL<<(2*(j-3)))*Q[j+1]-Q[4]<<","<<worst[j]<<endl;}
}}

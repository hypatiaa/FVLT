#include<bits/stdc++.h>
using namespace std;
using L=long long;
int main(){
 cout<<"h,x,j,Q4,demand,debt,isolated,witness,mod,unpaid,worstRow,furthest,used"<<endl;
 for(L h:{2003,3001,4003,5003,6011,8011,10009,12011,14009,16001,18013,20011,24001,28001,32003,35023,50021,90107,193013,300293,537911,1285373,2000003}){
  vector<int>prime(h+1),mu(h+1,1),p(h+1);
 for(L i=2;i<=h;i++)if(mu[i]==1 && p[i]==0){
 for(L j=i;j<=h;j+=i)mu[j]*=-1,p[j]=1;prime[i]=1;
 for(L j=i*i;j<=h;j+=i*i)mu[j]=0;}
 for(L i=1;i<=h;i++){if(gcd(i,6LL)!=1)mu[i]=0;p[i]=p[i-1]+mu[i];}
 for(L x:{(h*h+2)/3,((h+1)*(h+1)-1)/3}){
 vector<array<L,12>> rows(h+1);
  for(L d=97;d<h-48;d++)if(mu[d]){
 L r[24]={};
 for(L top=h;top>d;){
 L n=6*x/(d*top);
 if((n+1)*48>=h || n*(n+1)*48>6*x/d)break;
 L bottom=max({6*x/(d*(n+1)),d,h/d,n});
 if(bottom>=top)break;
 int s=abs(p[top]-p[bottom]);
 if(s>16)r[__lg(s-1)]++;top=bottom;}
 for(int j=4;j<12;j++)rows[d][j]=r[j];}
 for(int j=5;j<12;j++){
 L A=0,B=0,T=0,I=0,W=0;
 auto delta=[&](L d){L a=rows[d][4],b=rows[d][j]<<(j-4);return a*a-b*b;};
 for(L d=1;d<=h;d++){L a=rows[d][4];A+=a*a;B+=a*a-delta(d);if(delta(d)<0){
 T-=delta(d);if(prime[d]&&5*d>h){I-=delta(d);if(!W)W=d;}}}
 if(!B)continue;
 for(L m:{1,6,72,144,576}){
 vector<vector<pair<L,L>>> pool(m); L gap=0,miss=0,first=0,paid=0;
 for(L d=1;d<=h;d++){
 L z=delta(d);auto &v=pool[d%m];if(z>0)v.push_back({d,z});
 while(z<0&&!v.empty()){auto &[t,c]=v.back();L u=min(c,-z);c-=u;z+=u;paid+=u;gap=max(gap,d-t);if(!c)v.pop_back();}
 if(z<0){miss-=z;if(!first)first=d;}}
 assert(paid+miss==T);
 cout<<h<<","<<x<<","<<j<<","<<A<<","<<B<<","<<T<<","<<I<<","<<W<<","<<m<<","<<miss<<","<<first<<","<<gap<<","<<paid<<endl;
 }} }}
}
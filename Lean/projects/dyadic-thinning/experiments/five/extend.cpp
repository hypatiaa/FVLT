#include<bits/stdc++.h>
using namespace std;
using L=long long;
int main(){
 cout<<"h,x,j,Q4,B,C,boost\n";
 for(L h:{40009,55001,75011,99991,125003,150001,150019,149993,151007,155011,160009,163009,175003,181001,193013,221011,257003,310003,381007,480013,537911,977033,1285373,2000003}){
 vector<int>mu(h+1,1),p(h+1);
 for(L i=2;i<=h;i++)if(mu[i]==1 && p[i]==0){
 for(L j=i;j<=h;j+=i)mu[j]*=-1,p[j]=1;
 for(L j=i*i;j<=h;j+=i*i)mu[j]=0;}
 for(L i=1;i<=h;i++){if(gcd(i,6LL)!=1)mu[i]=0;p[i]=p[i-1]+mu[i];}
 for(L x:{(h*h+2)/3,((h+1)*(h+1)-1)/3}){
 L clipped=0,boost=0;L B[24]={},C[24]={},D[24]={},A=0;
 for(L d=97;d<h-48;d++)if(mu[d]){
 L r[24]={};
 for(L top=h;top>d;){
 L n=6*x/(d*top);
 if((n+1)*48>=h)break;
 L bottom=max({6*x/(d*(n+1)),d,h/d,n});
 if(bottom>=top)break;
 int s=abs(p[top]-p[bottom]);
 if(s>16)r[__lg(s-1)]++;top=bottom;}
 L a=r[4];A+=a*a;
 for(int j=5;j<24;j++){
 L b=r[j]<<(j-5);B[j]+=b*b;C[j]+=b*max(0LL,a-b);D[j]+=b*max(0LL,a-3*b);}
 }
 for(int j=5;j<24;j++)if(B[j])cout<<h<<","<<x<<","<<j<<","<<A<<","<<B[j]<<","<<C[j]<<","<<D[j]<<endl;
 }}
}
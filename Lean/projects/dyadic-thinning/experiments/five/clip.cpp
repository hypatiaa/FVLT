#include<bits/stdc++.h>
using namespace std;
using L=long long;
int main(){
 cout<<"h,x,Q4,Q5,mixed,deficient,shortfall,reserve,active4,maxPrefixDebt,clipped,boost\n";
 for(L h:{40009,55001,75011,99991,125003,150001,150019,149993,151007,155011,160009,163009,175003,181001,193013,221011,257003,310003,381007,480013,537911,977033}){
 vector<int>mu(h+1,1),p(h+1);
 for(L i=2;i<=h;i++)if(mu[i]==1 && p[i]==0){
 for(L j=i;j<=h;j+=i)mu[j]*=-1,p[j]=1;
 for(L j=i*i;j<=h;j+=i*i)mu[j]=0;}
 for(L i=1;i<=h;i++){if(gcd(i,6LL)!=1)mu[i]=0;p[i]=p[i-1]+mu[i];}
 for(L x:{(h*h+2)/3,((h+1)*(h+1)-1)/3}){
 L clipped=0,boost=0;L A=0,B=0,M=0,bad=0,loss=0,gain=0,T=0,D=0;
 for(L d=97;d<h-48;d++)if(mu[d]){
 L a=0,b=0;
 for(L top=h;top>d;){
 L n=6*x/(d*top);
 if((n+1)*48>=h)break;
 L bottom=max({6*x/(d*(n+1)),d,h/d,n});
 if(bottom>=top)break;
 int s=abs(p[top]-p[bottom]);
 a+=16<s&&s<=32;b+=32<s&&s<=64;
 top=bottom;
 }
 clipped+=b*max(0LL,a-b);boost+=b*max(0LL,a-3*b);A+=a*a;B+=b*b;M+=a*b;bad+=a<2*b;loss+=max(0LL,4*b*b-a*a);gain+=max(0LL,a*a-4*b*b);T+=b?a*a:0;D=max(D,4*B-A);
 }
 cout<<h<<","<<x<<","<<A<<","<<B<<","<<M<<","<<bad<<","<<loss<<","<<gain<<","<<T<<","<<D<<","<<clipped<<","<<boost<<endl;
 }}
}

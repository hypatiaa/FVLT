#include<bits/stdc++.h>
using namespace std;
using L=long long;
int main(int argc,char**argv){
 int h=stoi(argv[1]);L x=(L(h)*h+2)/3;
 vector<int>spf(h+1),mu(h+1),p(h+1),w(h+1);
 for(int i=2;i<=h;i++)if(!spf[i])for(int j=i;j<=h;j+=i)spf[j]=i;
 mu[1]=1;
 for(int i=2;i<=h;i++){
 int k=i/spf[i];mu[i]=k%spf[i]?-mu[k]:0;w[i]=w[k]+(k%spf[i]!=0);}
 for(int i=1;i<=h;i++)p[i]=p[i-1]+(i%2&&i%3?mu[i]:0);
 vector<L>A(h+1),B(h+1);
 int i,j,k;L a,b;
 while(cin>>i>>a>>b>>k){assert(k==w[i]);A[i]=a;B[i]=b;}
 for(int d=1;d<=h;d++)if(d%2&&d%3&&mu[d]){
 int e=h;L c[32]={};
 while(e>d && d*L(e)>h){
 L q=(6*x)/(L(d)*e);if(q>=e)break;
 int l=max({d,h/d,(int)q,int((6*x)/(L(d)*(q+1)))});
 int z=abs(p[e]-p[l]);e=l;
 if(z>16)c[31-__builtin_clz(z-1)]++;}
 L charge=0;for(int t=5;t<=20;t++)charge+=c[t]*c[t]*(1LL<<(2*t-8));
 assert(c[4]*c[4]==A[d]&&charge==B[d]);
 }else assert(A[d]==0&&B[d]==0);
 cout<<h<<" all rows verified"<<endl;
 for(string mode:{"loop"}){
 auto cap=A,need=B;if(mode=="dense")for(auto &v:cap)if(v<9)v=0;
 string key=string(argv[1])+"."+mode;
 ifstream f(key+".flow");
 assert(f);L spent=0,spent5=0; if(f){while(f>>i>>j>>a){assert(a>0&&(i%6==j%6||(i%6==1&&j%6==5&&w[i]==1&&w[j]==1))&&3*j<=2*i+2&&w[j]<=w[i]&&w[i]+w[j]-2*w[gcd(i,j)]<=3);assert(A[j]>=9);if(i%6!=j%6){spent+=a;if(j%6==5)spent5+=a;}need[i]-=a;cap[j]-=a;assert(cap[j]>=0);}
 assert(count(need.begin(),need.end(),0)==h+1);assert(spent==2731&&spent5==2731);cout<<"cross units "<<spent<<" in class 5 "<<spent5<<" "<<mode<<" flow verified"<<endl;}
 else{
 for(int r:{0,1,5}){
 L s=0,t=0;for(i=1;i<=h;i++)if(!r||i%6==r)s+=cap[i],t+=need[i];
 cout<<mode<<" residue "<<r<<" supply "<<s<<" demand "<<t<<" deficit "<<t-s<<endl;}
 }}
}

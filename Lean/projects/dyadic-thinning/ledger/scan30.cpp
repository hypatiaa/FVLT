#include<bits/stdc++.h>
using namespace std;using Z=long long;using I=__int128;
const int N=2000000000,B=1<<17;
struct Peak{Z q=0,x=1,a=0,b=0,c=0;
void add(Z n,Z t,Z*v){if(I(n)*x>I(q)*t){q=n;x=t;a=v[0];b=v[1];c=v[2];}}
void show(){cout<<","<<q<<","<<x<<","<<a<<","<<b<<","<<c;}};
int main(){
 vector<int> p;
 for(int i=5;i<=44722;i+=2){if(i%3==0)continue;bool ok=true;for(int d:p){if(d*d>i)break;if(i%d==0){ok=false;break;}}if(ok)p.push_back(i);}
 vector<signed char> m(N/3+3);int rem[B];signed char s[B];Z v[3]={};int id[]={3,0,1,3,2,2,3,1,0};Peak Q,V,W;Z stop=200000000,bad=0;
 cout<<"end,Q,X,A,B,C,V2,Xv,Av,Bv,Cv,W2twice,Xw,Aw,Bw,Cw,fail"<<endl;
 for(Z l=1;l<=N;l+=B){
 Z r=min(l+B,Z(N)+1);for(int i=0;i<r-l;i++){rem[i]=l+i;s[i]=1;}
 for(int d:p){if(Z(d)*d>=r)break;
 for(Z j=((l+d-1)/d)*d-l;j<r-l;j+=d){rem[j]/=d;s[j]=-s[j];}
 for(Z j=((l+Z(d)*d-1)/(Z(d)*d))*d*d-l;j<r-l;j+=Z(d)*d)s[j]=0;}
 for(Z x=l;x<r;x++){
 if(x%2){if(x%3){int b=s[x-l]*(rem[x-l]>1?-1:1);m[x/3]=b;v[id[x%9]]+=b;}}
 else if(x%4==2 && x%3){Z n=x/2;v[id[n%9]]-=m[n/3];}
 if(x<=100000000){if(x==6227||x==5240129){Z q=3*(v[0]*v[0]+v[1]*v[1]+v[2]*v[2]);assert(q==(x==6227?1698:5091048));}continue;}
 Z a=v[0],b=v[1],c=v[2],u=(a+b+c)*(a+b+c),w=(a-b)*(a-b)+(b-c)*(b-c)+(c-a)*(c-a);
 Q.add(u+w,x,v);V.add(u,x,v);W.add(w,x,v);bad+=u+w>x;
 if(x==stop){cout<<x;Q.show();V.show();W.show();cout<<","<<bad<<endl;bad=0;Q=V=W=Peak{};stop=min(stop*2,Z(N));}
 }}
}

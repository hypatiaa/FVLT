
#include <bits/stdc++.h>
using namespace std;
using L=long long;
int main(int argc,char**argv){
  cout<<"h,x,j,r,supplyBefore,firstDebt,minPrefix,finalBalance,totalDebt\n";
  for(int ai=1;ai<argc;ai+=2){
    int h=atoi(argv[ai]); L x=atoll(argv[ai+1]);
    vector<int>prime(h+1),mu(h+1,1),p(h+1);
    for(L i=2;i<=h;i++) if(mu[i]==1&&p[i]==0){
      for(L j=i;j<=h;j+=i) mu[j]*=-1,p[j]=1; prime[i]=1;
      for(L j=i*i;j<=h;j+=i*i) mu[j]=0;
    }
    for(L i=1;i<=h;i++){ if(gcd(i,6LL)!=1)mu[i]=0; p[i]=p[i-1]+mu[i]; }
    vector<array<L,12>> rows(h+1);
    for(L d=97;d<h-48;d++) if(mu[d]){
      L r[24]={};
      for(L top=h;top>d;){
        L n=6*x/(d*top);
        if((n+1)*48>=h || n*(n+1)*48>6*x/d) break;
        L bottom=max({6*x/(d*(n+1)),d,h/d,n});
        if(bottom>=top) break;
        int s=abs(p[top]-p[bottom]);
        if(s>16) r[__lg(s-1)]++; top=bottom;
      }
      for(int j=4;j<12;j++) rows[d][j]=r[j];
    }
    for(int j=5;j<=7;j++) for(int residue=1;residue<=5;residue+=4){
      L bal=0,minBal=0,before=0,firstDebt=0,totalDebt=0; bool seen=false;
      for(L d=1;d<=h;d++) if(d%6==residue){
        L a=rows[d][4],b=rows[d][j]<<(j-4),delta=a*a-b*b;
        if(delta<0){ if(!seen){before=bal;firstDebt=-delta;seen=true;} totalDebt-=delta; }
        bal+=delta; minBal=min(minBal,bal);
      }
      cout<<h<<","<<x<<","<<j<<","<<residue<<","<<before<<","<<firstDebt<<","<<minBal<<","<<bal<<","<<totalDebt<<"\n";
    }
  }
}

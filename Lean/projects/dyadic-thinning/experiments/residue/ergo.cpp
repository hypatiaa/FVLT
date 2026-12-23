
#include <bits/stdc++.h>
using namespace std;
using L=long long;
int main(int argc,char**argv){
  cout<<"h,j,Qj,Q4,margin,required_num,Qj_over_Q4"<<"\n";
  for(int ai=1;ai<argc;ai++){
    int h=atoi(argv[ai]);
    L x=(1LL*h*h+2)/3;
    vector<int>w(h+1,1),s(h+1),p(h+1);
    for(int i=2;i<=h;i++) if(!s[i]){
      for(int k=i;k<=h;k+=i) s[k]=1,w[k]*=-1;
      for(L k=1LL*i*i;k<=h;k+=1LL*i*i) w[k]=0;
    }
    for(int i=1;i<=h;i++) p[i]=p[i-1]+((i%2&&i%3)?w[i]:0);
    L Q[24]={};
    for(int d=5;d<h;d++) if(w[d]&&d%2&&d%3){
      L t=6*x/d,c[24]={};
      for(L n=t/h;n*(n+1)*48<=t;n++){
        L hi=min<L>(h,t/n),lo=max<L>({t/(n+1),d,h/d,n});
        if(hi<=lo) break;
        int r=abs(p[hi]-p[lo]);
        if(r>16) c[__lg(r-1)]++;
      }
      for(int j=4;j<20;j++) Q[j]+=c[j]*c[j];
    }
    for(int j=4;j<12;j++) if(Q[j]||j==4){
      __int128 need=(__int128)1<<(2*(j-4));
      __int128 margin=(__int128)Q[4]-need*Q[j];
      cout<<h<<","<<j<<","<<Q[j]<<","<<Q[4]<<","<<(long long)margin<<","<<(long long)need<<","<<(double)Q[j]/(Q[4]?Q[4]:1)<<"\n";
    }
  }
}

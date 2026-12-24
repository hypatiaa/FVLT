#include<bits/stdc++.h>
using namespace std;using L=long long;
int main(int argc,char**argv){
int h=stoi(argv[1]);L X=(1LL*h*h+2)/3;
vector<int>mu(h+1,1),w(h+1),P(h+1),A(h+1),B(h+1),sum(h+1);
vector<array<L,36>> V(h+1);
for(int i=2;i<=h;i++)if(!w[i])for(int j=i;j<=h;j+=i){w[j]++;mu[j]*=(j/i%i)?-1:0;}
for(int i=1;i<=h;i++)P[i]=P[i-1]+(gcd(i,6)==1?mu[i]:0);
int d;
L qa=0,qb=0;int err=0;
for(d=1;d<=h;d++)if(mu[d]&&gcd(d,6)==1){
 L t=6*X/d;int n4=0,n5=0;L C[32]={};
 for(L q=t/h;48*q*(q+1)<=t;q++){
 int hi=min<L>(h,t/q),lo=max<L>({d,h/d,q,t/(q+1)});
 if(hi<=lo)continue;
 int z=mu[d]*(P[hi]-P[lo]);
 if(abs(z)>16&&abs(z)<=32){
 n4++;sum[d]+=z;
 V[d][min(q%72,71-q%72)]+=q%72<36?z:-z;
 }
 if(abs(z)>32&&abs(z)<=64)n5++;if(abs(z)>32)C[__lg(abs(z)-1)]++;
 }
 qa+=n4*n4;qb+=4*n5*n5;
 A[d]=n4*n4;B[d]=4*n5*n5;if(true){L debt=0;for(int r=5;r<20;r++)debt+=C[r]*C[r]*(1LL<<(2*r-8));assert(debt<=INT_MAX);B[d]=debt;}
}


ofstream f(string(argv[1])+".dat");L total=0,kept=0,dem=0;
for(int i=1;i<=h;i++)if(A[i]||B[i]){f<<i<<" "<<A[i]<<" "<<B[i]<<" "<<w[i]<<"\n";total+=A[i];if(A[i]>=9)kept+=A[i];dem+=B[i];}
cout<<h<<" "<<X<<" "<<total<<" "<<kept<<" "<<dem<<" "<<kept-dem<<endl;
}

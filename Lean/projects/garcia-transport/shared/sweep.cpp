#include <iostream>
#include <vector>
#include <numeric>
#include <algorithm>
using namespace std;
int main(){
 const int M=100000000;
 vector<int> rad(M+1,1);
 vector<signed char> mu(M+1,1);
 for(int p=2;p<=M;++p)if(rad[p]==1){
   for(int i=p;i<=M;i+=p){rad[i]*=p;mu[i]*=-1;}
   for(long long i=1LL*p*p;i<=M;i+=1LL*p*p)mu[i]=0;
 }
 for(int i=0;i<=M;i+=2)mu[i]=0;
 for(int i=0;i<=M;i+=3)mu[i]=0;
 int a=0,v=1,h=1,neg=0,zero=0,pos=0,good=0,equal=0,bad=0;
 auto delta=[&](int i){return mu[i]?0:(rad[i]<=h?1:-1)*mu[rad[i]];};
 for(int n=2;n<=M;n++){
   a+=delta(n);v+=mu[n];
   if(n%2==0){a-=delta(n/2);v-=mu[n/2];}
   if(n==(h+1)*(h+1)){
     ++h;
     if(mu[h])for(int j=n;j>n/2;j-=h)if(rad[j]==h)a+=2*mu[h];
   }
   if(n<900)continue;
   auto show=[&](){cout<<"N "<<n<<" V "<<v<<" disjoint "<<v-a<<" correction "<<a<<" counts "<<neg<<" "<<zero<<" "<<pos<<" benefit "<<good<<" "<<equal<<" "<<bad<<endl;};
   bool flag=false; if(a<0)neg++;else if(a==0){if(++zero==1)flag=true;}else if(++pos==1)flag=true;
   if(abs(v)<abs(v-a))good++;else if(abs(v)==abs(v-a))equal++;else if(++bad==1)flag=true;
   if(flag||n==900||n==1000000||n==10000000||n==M)show();
 }
}



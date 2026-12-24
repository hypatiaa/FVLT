#include <bits/stdc++.h>
using namespace std;
using L=long long;
int main(){
 int h=108631; L X=(((L)h*h+2)/3+((L)h*h+2*h)/3)/2;
 vector<int> mu(h+1,1),p(h+1),w(h+1),a(h+1),b(h+1),s(h+1,2),deg(h+1);
 for(int i=2;i<=h;i++)if(!w[i])for(int j=i;j<=h;j+=i){w[j]++;mu[j]=j/i%i?-mu[j]:0;}
 for(int i=1;i<=h;i++)p[i]=p[i-1]+(gcd(i,6)==1?mu[i]:0);
 vector<int>E,D;
 for(int i=97;i<=h;i+=6)if(mu[i]){
 L t=6*X/i;
 for(L q=t/h;q*(q+1)<=t/48 && q+1<=(h-1)/48;q++){
 int z=min<L>(h,t/q),y=max<L>({q,i,h/i,t/(q+1)});
 if(z>y){int v=abs(p[z]-p[y]);a[i]+=v>=17&&v<=32;b[i]+=v>=33&&v<=64;}}
 if(a[i]){E.push_back(i);a[i]*=a[i];}if(b[i]){D.push_back(i);b[i]*=4*b[i];}}
 vector<vector<int>> bills(h+1);
 for(int j:E)for(int i:D)if(3*j<=2*i+2&&w[j]<=w[i]&&w[j]+w[i]<=3+2*w[gcd(i,j)])bills[j].push_back(i);
 const L unit=1000000000000;
 vector<L> z(h+1),u(h+1),lo(h+1);
 for(int step=0;;step++){
 fill(z.begin(),z.end(),0);
 for(int j:E)for(int i:bills[j])z[i]+=a[j]*s[j];
 for(int j:E){u[j]=lo[j]=0;for(int i:bills[j]){
 __int128 n=(__int128)unit*b[i]*s[j];lo[j]+=n/z[i];u[j]+=(n+z[i]-1)/z[i];}}
 bool same=true;
 for(int j:E)if(s[j]==2&&u[j]>unit/2){s[j]=1;same=false;}
 if(same){cout<<"step "<<step<<" X "<<X<<" score "<<s[283]<<" lower "<<lo[283]<<" upper "<<u[283]<<endl;break;}}
 for(int j:E)if(bills[j].size()==1)cout<<"singleton "<<j<<" "<<bills[j][0]<<" "<<w[bills[j][0]]<<endl;
 int hot=0,miss=0;vector<int> single(h+1);
 for(int j:E)if(bills[j].size()==1)single[bills[j][0]]++;
 for(int j:E)if(lo[j]>unit){
 hot++;int c=0;for(int i:bills[j])c+=single[i];if(!c)miss++;}
 int best=h,label=0;
 for(int j:E)if((int)bills[j].size()<best)for(int i:bills[j])if(binary_search(bills[283].begin(),bills[283].end(),i)){best=bills[j].size();label=j;break;}
 cout<<hot<<" missing even without protection "<<miss<<" bills 283 "<<bills[283].size()<<" min degree "<<best<<" donor "<<label<<endl;
 for(int i:bills[label])cout<<i<<" ";cout<<endl;
}

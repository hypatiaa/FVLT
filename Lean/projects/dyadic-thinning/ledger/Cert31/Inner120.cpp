#include <flint/acb.h>
#include <flint/acb_dirichlet.h>
#include <cassert>
#include <cstdio>
#include <vector>
#include <cmath>
using namespace std;
const int P=150;
dirichlet_group_t G;dirichlet_char_t chi;
struct R {
 arb_t x; R(){arb_init(x);} R(double d):R(){arb_set_d(x,d);}
 R(const R& r):R(){arb_set(x,r.x);} ~R(){arb_clear(x);}
 R& operator=(const R&r){arb_set(x,r.x);return *this;}
 void print(){arb_printn(x,32,0);}
};
#define OP(sym,f) R operator sym(const R&a,const R&b){R c;f(c.x,a.x,b.x,P);return c;}
OP(+,arb_add) OP(-,arb_sub) OP(*,arb_mul) OP(/,arb_div)
bool operator<(const R&a,const R&b){return arb_lt(a.x,b.x);}
struct C{
 acb_t x; C(){acb_init(x);} C(double a):C(){arb_set_d(acb_realref(x),a);}
 C(const R&a,const R&b):C(){acb_set_arb_arb(x,a.x,b.x);}
 C(const C& c):C(){acb_set(x,c.x);}~C(){acb_clear(x);}
 C& operator=(const C& c){acb_set(x,c.x);return *this;}
 R mag()const{R r;acb_abs(r.x,x,P);return r;}
};
#define OC(sym,f) C operator sym(const C&a,const C&b){C c;f(c.x,a.x,b.x,P);return c;}
OC(+,acb_add) OC(-,acb_sub) OC(*,acb_mul) OC(/,acb_div)

C eval(double a,double b){C s(a,b),z;acb_dirichlet_l(z.x,s.x,G,chi,P);return z;}
R change; long segments=0;
void edge(double x,double y,double X,double Y,const C &a,const C &b){
 double m=(x+X)/2,n=(y+Y)/2,h=(fabs(X-x)+fabs(Y-y))/2;
 assert(h>1e-12 && h<=1./32);
 C s(m,n),c;const int K=8;
 acb_ptr j=_acb_vec_init(K);acb_dirichlet_l_jet(j,s.x,G,chi,0,K,P);
 acb_set(c.x,j);R d=0,v=1;
 for(int i=1;i<K;i++){R w;arb_abs(w.x,acb_realref(j+i));R t;arb_abs(t.x,acb_imagref(j+i));v=v*h;d=d+v*(w+t);}
 _acb_vec_clear(j,K);
 R q=4*h,p=1;for(int i=0;i<K;i++)p=p*q;
 d=d+2400000*p/(R(1)-q);
 if(d+R(0.00000001)<c.mag()){
  C ratio=b/a;R arg;acb_arg(arg.x,ratio.x,P);
  change=change+arg;segments++;return;
 }
 edge(x,y,m,n,a,c);edge(m,n,X,Y,c,b);
}
void line(double x,double y,double dx,double dy,int count){
 C a=eval(x,y);
 for(int i=0;i<count;i++){C b=eval(x+dx,y+dy);edge(x,y,x+dx,y+dy,a,b);a=b;x+=dx;y+=dy;}
 printf("segments %ld change ",segments);change.print();puts("");
}
int main(){
 dirichlet_group_init(G,9);dirichlet_char_init(chi,G);dirichlet_char_log(chi,G,4);
 line(.25,-120.0625,1./16,0,8);line(.75,-120.0625,0,1./16,3842);
 line(.75,120.0625,-1./16,0,8);line(.25,120.0625,0,-1./16,3842);
 R pi;arb_const_pi(pi.x,P);R w=change/(2*pi);w.print();puts("");assert(R(157.99)<w && w<R(158.01));puts("PASS");
}

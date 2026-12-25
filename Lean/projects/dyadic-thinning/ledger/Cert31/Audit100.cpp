#include <flint/acb.h>
#include <flint/acb_dirichlet.h>
#include <cassert>
#include <cstdio>
#include <vector>
#include <cmath>
using namespace std;
const int P=190;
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
C unit,total,totalK;
void lower(const C&v){
 for(auto a:{acb_realref(v.x),acb_imagref(v.x)}){
  R r;arb_mul_ui(r.x,a,1000000000000UL,P);arb_floor(r.x,r.x,P);
  fmpz_t z;fmpz_init(z);assert(arb_get_unique_fmpz(z,r.x));assert(fmpz_fits_si(z));printf("%ld,",fmpz_get_si(z));fmpz_clear(z);
 }
}vector<R> zeros;
void jet(const R&t, C&z,C&der){
 acb_ptr j=_acb_vec_init(2);C s(.5,t);acb_dirichlet_l_jet(j,s.x,G,chi,0,2,P);
 acb_set(z.x,j);acb_set(der.x,j+1);_acb_vec_clear(j,2);
}
R center(R t){R a;arb_get_mid_arb(a.x,t.x);return a;}
void root(R t,R big){
 R t0=t;
 for(int i=0;i<8;i++){C z,d;jet(t,z,d);C step=z/d;R dt;arb_set(dt.x,acb_imagref(step.x));t=center(t-dt);}
 C z,d;jet(t,z,d);R r(ldexp(1.,-104));
 assert(t+r<t0+big && t0-big<t-r);
 // 4500 (4r)^2/(1-4r) < 100000 r^2
 assert(z.mag()+100000*r*r<d.mag()*r);
 R box=t;arb_add_error(box.x,r.x);assert(R(-100)<box && box<R(100));
 for(auto &o:zeros){
  if(!(o<box||box<o)){assert(o<t0+big && t0-big<o);return;}
 }
 zeros.push_back(box);
 // derivative perturbation <=4500*4*((1-4r)^(-2)-1) < 320000r
 R e=320000*r;acb_add_error_arb(d.x,e.x);
 C s(.5,box),p,phase;R log2;arb_const_log2(log2.x,P);
 C arg=C(0)-s*C(log2,0);acb_exp(p.x,arg.x,P);
 C residue=(C(1)-p)/(s*(C(1)-unit*p)*d);
 assert(residue.mag()<R(10));R y(4828817086873.0),ab;arb_abs(ab.x,box.x);
 C ang(0,y*box);acb_exp(phase.x,ang.x,P);
 R pi,si,co;arb_const_pi(pi.x,P);R x=ab/100;arb_sin_cos_pi(si.x,co.x,x.x,P);
 C f=phase*residue*C(R(1)-x,0);
 C k=phase*residue*C((R(1)-x)*co+si/pi,0);
 total=total+f;totalK=totalK+k;lower(f);lower(k);box.print();puts("");
}
long cells=0;
void cover(double t,double r){
 cells++;
 assert(r>1e-12);
 const int k=6;
 C s(.5,t);acb_ptr j=_acb_vec_init(k);
 acb_dirichlet_l_jet(j,s.x,G,chi,0,k,P);
 R a[k];for(int i=0;i<k;i++)acb_abs(a[i].x,j+i,P);
 _acb_vec_clear(j,k);
 auto tail=[&](double h){
 R f(1);R b(0);for(int i=1;i<k;i++){f=f*h;if(i>1)b=b+f*a[i];}
 R q=4*h,g=1;for(int i=0;i<k;i++)g=g*q;
 return b+4500*g/(R(1)-q);
 };
 if(a[1]*r+tail(r)<a[0])return;
 if(a[0]+tail(4*r)<a[1]*(4*r)){root(t,4*r);return;}
 cover(t-r/2,r/2);cover(t+r/2,r/2);
}
int main(){
 dirichlet_group_init(G,9);dirichlet_char_init(chi,G);dirichlet_char_log(chi,G,4);
 assert(dirichlet_order_char(G,chi)==3 && dirichlet_conductor_char(G,chi)==9);
 acb_dirichlet_chi(unit.x,G,chi,2,P);acb_printn(unit.x,18,0);puts("");
 for(int i=-3200;i<3200;i++)cover((2*i+1)/64.,1./64);
 printf("cells %ld distinct %zu\n",cells,zeros.size());
 acb_printn(total.x,24,0);puts("");R q=2*total.mag()*total.mag();q.print();puts("");
 assert(R(1.05)<q && zeros.size()==126);
 acb_printn(totalK.x,24,0);puts("");R kq=2*totalK.mag()*totalK.mag();kq.print();puts("");assert(R(1.21)<kq);puts("PASS");
}

#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <memory>
#include <numeric>
#include <string>
#include <tuple>
#include <vector>

// Batch counterpart of RankShellTransport, policy 3. A matching and its dual
// cover on a containing band certify whole ranges of smaller active graphs.
using u64 = uint64_t;
using wide = __int128_t;
using uwide = __uint128_t;
constexpr int ranks = 8;
constexpr int scale = 65536;

struct Shell { int q, r; u64 product; u64 coord; };
using Sides = std::array<std::vector<Shell>, ranks>;

struct Data {
    int origin;
    std::vector<int> support;
    std::vector<int8_t> mu;
    Sides plus, minus;
    std::vector<int> totals, boundaries;

    Data(int first, int last) : origin(first), mu(last+1, 1), totals(last-first+1), boundaries(last-first+1) {
        std::vector<uint8_t> rank(last+1);
        for (int p=2; p<=last; ++p) {
            if (rank[p]) continue;
            for (int j=p; j<=last; j+=p) { mu[j]=-mu[j]; ++rank[j]; }
            if (p<=last/p) for (int j=p*p; j<=last; j+=p*p) mu[j]=0;
        }
        for (int n=1; n<=last; n+=2) {
            if (n%3==0 || !mu[n]) continue;
            if ((support.size()&1) && mu[n]==mu[support.back()]) {
                const int q=support.back();
                if (n<2*q) {
                    const int g=std::gcd(q,n);
                    const int k=rank[q]+rank[n]-2*rank[g];
                    assert(k>=2 && k<2*ranks && !(k&1));
                    const u64 a=u64(q)*n;
                    const wide scaled=wide(a)*scale*scale;
                    u64 c=u64(std::sqrt(double(a))*scale);
                    while (wide(c)*c>scaled) --c;
                    while (wide(c+1)*(c+1)<=scaled) ++c;
                    (mu[n]>0 ? plus : minus)[k/2].push_back({q,n,a,c});
                }
            }
            support.push_back(n);
        }
        auto add = [&](const Sides& s) {
            for (auto const& g:s) for (auto const& v:g) {
                int l=std::max(first,v.r), h=std::min(last+1,2*v.q);
                if (l>=h) continue;
                ++totals[l-first];
                if (h<=last) --totals[h-first];
            }
        };
        add(plus); add(minus);
        auto lo=std::upper_bound(support.begin(),support.end(),first/2);
        auto hi=std::upper_bound(support.begin(),support.end(),first);
        int running=0;
        for (int x=first;x<=last;++x) {
            while (hi!=support.end() && *hi<=x) ++hi;
            while (lo!=hi && *lo<=x/2) ++lo;
            int b=0;
            if (lo!=hi && ((lo-support.begin())&1)) b+=mu[*lo];
            if (lo!=hi && ((hi-support.begin())&1)) b+=mu[hi[-1]];
            boundaries[x-first]=std::abs(b);
            running+=totals[x-first]; totals[x-first]=running;
        }
    }

    int weight(int x, int m) const { return 2*(totals[x-origin]-2*m)+boundaries[x-origin]; }
};

struct Radius {
    // Most comparisons are separated by the integer center coordinates. For
    // close edges, compare the squared expressions in four unsigned limbs.
    static std::array<u64,4> multiply(uwide a,uwide b) {
        const uwide a0=u64(a),a1=a>>64,b0=u64(b),b1=b>>64;
        const uwide p=a0*b0,q=a1*b0,r=a0*b1,s=a1*b1;
        const uwide t=(p>>64)+u64(q)+u64(r);
        const uwide u=(t>>64)+(q>>64)+(r>>64)+u64(s);
        return {u64((u>>64)+(s>>64)),u64(u),u64(t),u64(p)};
    }

    wide num, den;
    u64 fixed;
    Radius(wide n,wide d) : num(n),den(d),fixed(u64(std::sqrt(double(n)/double(d))*scale)) {
        while (wide(fixed)*fixed*den>wide(num)*scale*scale) --fixed;
        while (wide(fixed+1)*(fixed+1)*den<=wide(num)*scale*scale) ++fixed;
    }
    bool contains(const Shell& a, const Shell& b) const {
        u64 delta=a.coord>b.coord?a.coord-b.coord:b.coord-a.coord;
        if (delta+2<fixed) return true;
        if (delta>fixed+2) return false;
        const u64 mn=std::min(a.product,b.product), mx=std::max(a.product,b.product);
        const wide excess=wide(mx-mn)*den-num;
        if(excess<=0) return true;
        // At 500 million even a small denominator can overflow a signed
        // 128-bit product, so always compare the full unsigned products.
        return multiply(excess,excess)<=multiply(uwide(4)*mn*den,num);
    }
};

static bool allowed(int p,int n) {
    return p==n || (p==2 && (n==1 || n==3)) || (p==4 && (n==3 || n==5)) || (p==5 && n==4);
}

struct Layout {
    std::array<int,ranks+1> offsets{};
    std::vector<const Shell*> v;
    std::vector<uint8_t> rank;
    Layout(const Sides& in,int first,int last) {
        for (int k=0;k<ranks;++k) {
            offsets[k]=int(v.size());
            auto const& g=in[k];
            auto low=std::upper_bound(g.begin(),g.end(),first/2,[](int x,const Shell& s){return x<s.q;});
            auto high=std::upper_bound(g.begin(),g.end(),last,[](int x,const Shell& s){return x<s.r;});
            for (auto i=low;i<high;++i) { v.push_back(&*i); rank.push_back(uint8_t(k)); }
        }
        offsets[ranks]=int(v.size());
    }
};

static int root(std::vector<int>& parent, int n) {
    while (parent[n]!=n) { parent[n]=parent[parent[n]]; n=parent[n]; }
    return n;
}

struct Route {
    int nrank;
    std::vector<int> low, high;
};

struct Certificates {
    int first,last;
    std::vector<int> matching, cover;
    Certificates(int l,int h) : first(l),last(h),matching(h-l+2),cover(h-l+2) {}
    void add(std::vector<int>& dst,int l,int h) {
        l=std::max(l,first); h=std::min(h,last+1);
        if(l<h) { ++dst[l-first]; --dst[h-first]; }
    }
    void finish() {
        std::partial_sum(matching.begin(),matching.end(),matching.begin());
        std::partial_sum(cover.begin(),cover.end(),cover.begin());
    }
};

struct Match {
    Layout p,n;
    Radius rho;
    std::array<std::vector<Route>,ranks> routes;
    std::vector<int> pm,nm,lp,ln,queue,parent;
    int count=0;

    Match(const Data& data,int first,int last,Radius r)
        : p(data.plus,first,last),n(data.minus,first,last),rho(r),pm(p.v.size(),-1),nm(n.v.size(),-1),
          lp(p.v.size()),ln(n.v.size()),queue(p.v.size()),parent(n.v.size()+1) {
        for (int k=0;k<ranks;++k) {
            const int start=p.offsets[k],end=p.offsets[k+1];
            if (start==end) continue;
            for(int j=0;j<ranks;++j) {
                if(!allowed(k,j) || n.offsets[j]==n.offsets[j+1]) continue;
                int lo=n.offsets[j],hi=lo,stop=n.offsets[j+1];
                Route row{j,std::vector<int>(end-start),std::vector<int>(end-start)};
                for (int i=start;i<end;++i) {
                    auto const& a=*p.v[i];
                    while(lo<stop && n.v[lo]->product<a.product && !rho.contains(a,*n.v[lo])) ++lo;
                    hi=std::max(hi,lo);
                    while(hi<stop && (n.v[hi]->product<a.product || rho.contains(a,*n.v[hi]))) ++hi;
                    row.low[i-start]=lo; row.high[i-start]=hi;
                }
                routes[k].push_back(std::move(row));
            }
        }
    }

    void greedy() {
        for(int cross=0;cross<2;++cross) for(int k=0;k<ranks;++k) for(auto const& row:routes[k]) {
            if (int(k!=row.nrank)!=cross) continue;
            int j=n.offsets[row.nrank];
            const int start=p.offsets[k];
            for(int i=start;i<p.offsets[k+1];++i) {
                if(pm[i]>=0) continue;
                j=std::max(j,row.low[i-start]);
                const int end=row.high[i-start];
                while(j<end && nm[j]>=0) ++j;
                if(j<end) { pm[i]=j; nm[j++]=i; ++count; }
            }
        }
    }

    void seed(const Match& previous) {
        // A neighboring solve uses individual shell addresses through the
        // stable rank-sorted data, so changing band endpoints preserves most edges.
        std::vector<int> map_n(previous.n.v.size(),-1);
        for(int k=0;k<ranks;++k) {
            int j=n.offsets[k];
            const int end=n.offsets[k+1];
            for(int i=previous.n.offsets[k];i<previous.n.offsets[k+1];++i) {
                auto const* old=previous.n.v[i];
                while(j<end && n.v[j]->product<old->product) ++j;
                if(j<end && n.v[j]==old) map_n[i]=j;
            }
        }
        for(int k=0;k<ranks;++k) {
            int i=p.offsets[k];
            const int end=p.offsets[k+1];
            for(int old=previous.p.offsets[k];old<previous.p.offsets[k+1];++old) {
                auto const* a=previous.p.v[old];
                while(i<end && p.v[i]->product<a->product) ++i;
                if(i==end) break;
                if(p.v[i]!=a || previous.pm[old]<0) continue;
                const int j=map_n[previous.pm[old]];
                if(j>=0 && rho.contains(*a,*n.v[j])) { pm[i]=j;nm[j]=i;++count; }
            }
        }
    }

    int layer() {
        std::fill(lp.begin(),lp.end(),-1);
        std::fill(ln.begin(),ln.end(),-1);
        std::iota(parent.begin(),parent.end(),0);
        int size=0,shortest=std::numeric_limits<int>::max();
        for(int i=0;i<int(pm.size());++i) if(pm[i]<0) { queue[size++]=i; lp[i]=0; }
        for(int t=0;t<size;++t) {
            int i=queue[t], level=lp[i];
            if(level>=shortest) break;
            int k=p.rank[i],at=i-p.offsets[k];
            for(auto const& row:routes[k]) for(int j=root(parent,row.low[at]);j<row.high[at];j=parent[j]) {
                parent[j]=root(parent,j+1);
                ln[j]=level;
                int mate=nm[j];
                if(mate<0) shortest=level+1;
                else if(lp[mate]<0) { queue[size++]=mate; lp[mate]=level+1; }
            }
        }
        return shortest;
    }

    void solve() {
        greedy();
        struct Bucket { std::vector<int> v, roots; };
        std::vector<int> path,edges;
        while(true) {
            const int depth=layer();
            if(depth==std::numeric_limits<int>::max()) break;
            std::vector<Bucket> buckets(size_t(ranks)*depth);
            for(int j=0;j<int(nm.size());++j) {
                const int d=ln[j];
                if(d<0 || (d==depth-1 ? nm[j]>=0 : nm[j]<0)) continue;
                buckets[size_t(n.rank[j])*depth+d].v.push_back(j);
            }
            for(auto& b:buckets) if(!b.v.empty()) {
                b.roots.resize(b.v.size()+1); std::iota(b.roots.begin(),b.roots.end(),0);
            }
            const int old=count;
            for(int i0=0;i0<int(pm.size());++i0) {
                if(pm[i0]>=0) continue;
                path.clear();edges.clear();path.push_back(i0);
                while(!path.empty()) {
                    int i=path.back(),d=int(path.size())-1,j=-1;
                    int k=p.rank[i],at=i-p.offsets[k];
                    for(auto const& row:routes[k]) {
                        auto& b=buckets[size_t(row.nrank)*depth+d];
                        if(b.v.empty()) continue;
                        int t=int(std::lower_bound(b.v.begin(),b.v.end(),row.low[at])-b.v.begin());
                        t=root(b.roots,t);
                        if(t<int(b.v.size()) && b.v[t]<row.high[at]) {
                            j=b.v[t]; b.roots[t]=root(b.roots,t+1); break;
                        }
                    }
                    if(j<0) { path.pop_back(); if(!edges.empty()) edges.pop_back(); continue; }
                    edges.push_back(j);
                    if(nm[j]>=0) { path.push_back(nm[j]); continue; }
                    for(int z=0;z<int(path.size());++z) { pm[path[z]]=edges[z]; nm[edges[z]]=path[z]; }
                    ++count; break;
                }
            }
            assert(count>old);
        }
    }

    Certificates verify(int first,int last,u64 num,u64 den) const {
        Certificates profile(first,last);
        const Radius lower(wide(first)*num,den);
        std::vector<int> outside(n.v.size()+1);
        for(int j=0;j<int(nm.size());++j) outside[j+1]=outside[j]+(ln[j]<0);
        int checked=0,in_cover=0;
        for(int i=0;i<int(pm.size());++i) {
            auto const& a=*p.v[i];
            if(lp[i]<0) { ++in_cover; profile.add(profile.cover,a.r,2*a.q); }
            else {
                int k=p.rank[i],at=i-p.offsets[k];
                for(auto const& row:routes[k]) assert(outside[row.high[at]]==outside[row.low[at]]);
            }
            int j=pm[i];
            if(j<0) continue;
            auto const& b=*n.v[j];
            assert(nm[j]==i && allowed(p.rank[i],n.rank[j]) && rho.contains(a,b));
            ++checked;
            int from=std::max({first,a.r,b.r}), until=std::min(last+1,2*std::min(a.q,b.q));
            if(from>=until) continue;
            if(!lower.contains(a,b)) {
                const long double delta=static_cast<long double>(std::max(a.product,b.product)-std::min(a.product,b.product))
                    /(std::sqrt(static_cast<long double>(a.product))+std::sqrt(static_cast<long double>(b.product)));
                const long double start=std::ceil(delta*delta*den/num);
                int cut=int(std::clamp(start,static_cast<long double>(first),static_cast<long double>(last+1)));
                while(cut>first && Radius(wide(cut-1)*num,den).contains(a,b)) --cut;
                while(cut<=last && !Radius(wide(cut)*num,den).contains(a,b)) ++cut;
                from=std::max(from,cut);
            }
            profile.add(profile.matching,from,until);
        }
        for(int j=0;j<int(nm.size());++j) if(ln[j]>=0) {
            ++in_cover; auto const& b=*n.v[j]; profile.add(profile.cover,b.r,2*b.q);
        }
        assert(in_cover==count && checked==count);
        profile.finish(); return profile;
    }
};

int main(int argc,char** argv) {
    if(argc<6 || argc>8) {
        std::cerr<<"usage: transport-sweep FIRST LAST RATIO_NUM RATIO_DEN BLOCK [lower|both] [plan]\n";
        return 2;
    }
    const int first=std::stoi(argv[1]),last=std::stoi(argv[2]),block=std::stoi(argv[5]);
    const int num=std::stoi(argv[3]),den=std::stoi(argv[4]);
    assert(first>0 && first<=last && last<=80000000 && block>0 && num>0 && den>0
           && num<=20000000 && den<=10000000 && num<=2*den);
    Data data(first,last);
    const std::string mode=argc>=7 ? argv[6] : "upper";
    std::vector<std::pair<int,int>> windows;
    if(argc==8) {
        assert(std::string(argv[7])=="plan");
        int l,h,previous=first-1;
        while(std::cin>>l>>h) {
            assert(previous<l && first<=l && l<=h && h<=last);
            windows.emplace_back(l,h);previous=h;
        }
    } else {
        for(int l=first;l<=last;l+=block) windows.emplace_back(l,std::min(last,l+block-1));
    }
    std::cout<<"# first last ratio_num ratio_den block\n"<<first<<' '<<last<<' '<<num<<' '<<den<<' '<<block<<'\n';
    std::unique_ptr<Match> previous_graph;
    for(auto [l,h]:windows) {
        const Radius small(wide(l)*num*num,u64(den)*den), big(wide(h)*num*num,u64(den)*den);
        std::vector<int> lower,upper;
        int graph_matching=-1;
        if(mode=="lower") {
            auto outer=std::make_unique<Match>(data,l,h,small);
            if(previous_graph) outer->seed(*previous_graph);
            previous_graph.reset(); outer->solve();
            auto profile=outer->verify(l,h,u64(num)*num,u64(den)*den);
            lower=std::move(profile.matching);
            upper.assign(profile.cover.size(),data.totals[l-data.origin]+h-l+1);
            graph_matching=outer->count; previous_graph=std::move(outer);
        } else {
            auto outer=std::make_unique<Match>(data,l,h,big);
            if(previous_graph) outer->seed(*previous_graph);
            previous_graph.reset(); outer->solve();
            auto profile=outer->verify(l,h,u64(num)*num,u64(den)*den);
            lower=std::move(profile.matching); upper=std::move(profile.cover); graph_matching=outer->count;
            if(mode=="both" && l<h) {
                bool unresolved=false;
                for(int x=l;x<=h && !unresolved;++x) {
                    const int a=data.weight(x,lower[x-l]),b=std::max(0,data.weight(x,upper[x-l]));
                    unresolved=wide(a)*a>x && wide(b)*b<=x;
                }
                if(unresolved) {
                    Match narrow(data,l,h,small);narrow.seed(*outer);narrow.solve();
                    auto extra=narrow.verify(l,h,u64(num)*num,u64(den)*den);
                    for(int x=l;x<=h;++x) lower[x-l]=std::max(lower[x-l],extra.matching[x-l]);
                }
            }
            previous_graph=std::move(outer);
        }
        int passing=0,failing=0,missing=0,start=l,previous=0;
        int worst_lower=l,worst_upper=l,best_lower_weight=-1,best_upper_weight=-1;
        for(int x=l;x<=h;++x) {
            int a=data.weight(x,lower[x-l]), b=data.weight(x,upper[x-l]);
            assert(a>=b);
            const int state=wide(a)*a<=x?1:wide(std::max(0,b))*std::max(0,b)>x?-1:0;
            if(x==l) previous=state;
            if(state!=previous) { std::cout<<"range "<<start<<' '<<x-1<<' '<<previous<<'\n'; start=x; previous=state; }
            passing+=state==1; failing+=state==-1; missing+=state==0;
            if(best_lower_weight<0 || wide(b)*b*worst_lower>wide(best_lower_weight)*best_lower_weight*x) {
                worst_lower=x;best_lower_weight=b;
            }
            if(best_upper_weight<0 || wide(a)*a*worst_upper>wide(best_upper_weight)*best_upper_weight*x) {
                worst_upper=x;best_upper_weight=a;
            }
            if(l==h) std::cout<<"point "<<x<<' '<<a<<' '<<b<<' '<<graph_matching<<'\n';
        }
        std::cout<<"range "<<start<<' '<<h<<' '<<previous<<'\n';
        std::cout<<"block "<<l<<' '<<h<<' '<<passing<<' '<<failing<<' '<<missing<<std::endl;
        std::cout<<"worst "<<worst_lower<<' '<<best_lower_weight<<' '<<worst_upper<<' '<<best_upper_weight<<std::endl;
    }
}

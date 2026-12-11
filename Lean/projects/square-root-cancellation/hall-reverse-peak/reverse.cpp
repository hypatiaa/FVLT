#define main forward_sweep_main
#include "rank_transport_policy3_base.cpp"
#undef main
#include <bit>

using Selection = std::vector<uint8_t>;

struct Inbound {
    const Route* forward;
    int start;
};

Selection reverse_reachable(const Match& m) {
    std::array<std::vector<Inbound>,ranks> incoming;
    for (int k=1;k<ranks;++k)
        for (auto const& row:m.routes[k])
            incoming[row.nrank].push_back({&row,m.p.offsets[k]});
    Selection picked(m.n.v.size());
    std::vector<int> queue, unvisited(m.p.v.size()+1);
    std::iota(unvisited.begin(),unvisited.end(),0);
    for (int j=0;j<int(m.n.v.size());++j)
        if (m.nm[j]<0) { picked[j]=1; queue.push_back(j); }
    for (size_t a=0;a<queue.size();++a) {
        const int j=queue[a];
        for (const auto& r:incoming[m.n.rank[j]]) {
            auto const& row=*r.forward;
            // Both endpoints of the forward windows are monotone.
            const auto lo=std::upper_bound(row.high.begin(),row.high.end(),j)-row.high.begin();
            const auto hi=std::upper_bound(row.low.begin(), row.low.end(), j)-row.low.begin();
            for (int i=root(unvisited,r.start+int(lo));i<r.start+hi;i=unvisited[i]) {
                unvisited[i]=root(unvisited,i+1);
                const int mate=m.pm[i];
                assert(mate>=0);
                if (!picked[mate]) { picked[mate]=1; queue.push_back(mate); }
            }
        }
    }
    return picked;
}

std::vector<unsigned> supply_masks(const Match& m, const Selection& b) {
    std::vector<int> prefix(b.size()+1);
    for (size_t j=0;j<b.size();++j) prefix[j+1]=prefix[j]+b[j];
    std::vector<unsigned> masks(m.p.v.size());
    for (int i=0;i<int(m.p.v.size());++i) {
        const int k=m.p.rank[i], local=i-m.p.offsets[k];
        for (const auto& row:m.routes[k])
            if (prefix[row.high[local]]>prefix[row.low[local]])
                masks[i]|=1u<<row.nrank;
    }
    return masks;
}

struct Region {
    const Shell* first;
    const Shell* last;
    std::array<int,ranks> demand{}, supply{};
};

std::vector<Region> regions(const Match& m, const Selection& b) {
    std::vector<int> pick;
    for (int j=0;j<int(b.size());++j) if (b[j]) pick.push_back(j);
    std::sort(pick.begin(),pick.end(),[&](int a,int c){return m.n.v[a]->product<m.n.v[c]->product;});
    const Radius twice(4*m.rho.num,m.rho.den);
    std::vector<Region> out;
    for (int j:pick) {
        const auto* s=m.n.v[j];
        if (out.empty() || !twice.contains(*out.back().last,*s)) out.push_back({s,s});
        else out.back().last=s;
        ++out.back().demand[m.n.rank[j]];
    }
    return out;
}

void census(int x, const char* name, const Match& m, const Selection& b,
            const std::vector<unsigned>& mask, bool minimal) {
    std::array<std::array<int,1<<ranks>,ranks> incidence{};
    std::array<int,ranks> demand{},distinct{},same_rank{};
    auto blocks=regions(m,b);
    for (int j=0;j<int(b.size());++j) if (b[j]) ++demand[m.n.rank[j]];
    for (int i=0;i<int(mask.size());++i) {
        if (!mask[i]) continue;
        const int k=m.p.rank[i];
        const auto& s=*m.p.v[i];
        ++incidence[k][mask[i]];
        ++distinct[k];
        same_rank[k]+=bool(mask[i]&(1u<<k));
        auto it=std::lower_bound(blocks.begin(),blocks.end(),s.product,
            [](const Region& r,u64 prod){return r.last->product<prod;});
        const bool right=it!=blocks.end() &&
            (it->first->product<=s.product || m.rho.contains(s,*it->first));
        const bool left=it!=blocks.begin() && m.rho.contains(s,*std::prev(it)->last);
        assert(right!=left);
        ++(right?it:std::prev(it))->supply[k];
        assert(m.pm[i]>=0 && b[m.pm[i]]);
    }
    int d=0,n=0,duplicates=0,peak=0,zero=0,closed=0;
    for (int k=1;k<ranks;++k) {
        d+=demand[k]; n+=distinct[k];
        if (demand[k] || distinct[k])
            std::cout<<"rank "<<x<<' '<<name<<' '<<2*k<<' '<<demand[k]<<' '<<distinct[k]
                     <<' '<<same_rank[k]<<'\n';
        for (int bits=1;bits<(1<<ranks);++bits) if (int c=incidence[k][bits]) {
            duplicates+=(std::popcount(unsigned(bits))-1)*c;
            std::cout<<"incidence "<<x<<' '<<name<<' '<<2*k<<' '<<bits<<' '<<c<<'\n';
        }
    }
    for (size_t i=0;i<blocks.size();++i) {
        auto const& r=blocks[i];
        const int pd=std::accumulate(r.demand.begin(),r.demand.end(),0);
        const int ns=std::accumulate(r.supply.begin(),r.supply.end(),0);
        const int charge=pd-ns;
        assert(minimal?charge>0:charge>=0);
        peak=std::max(peak,charge); zero+=charge==0; closed+=charge;
        std::cout<<"region "<<x<<' '<<name<<' '<<i<<' '<<r.first->product<<' '<<r.last->product
                 <<' '<<pd<<' '<<ns<<' '<<charge;
        for (int k=1;k<ranks;++k) std::cout<<' '<<r.demand[k]<<' '<<r.supply[k];
        std::cout<<'\n';
    }
    const int delta=int(m.n.v.size())-m.count;
    assert(d-n==delta && closed==delta);
    std::cout<<"cut "<<x<<' '<<name<<' '<<d<<' '<<n<<' '<<delta<<' '<<duplicates<<' '
             <<blocks.size()<<' '<<zero<<' '<<peak<<std::endl;
}

int main(int argc,char** argv) {
    for (int a=1;a<argc;++a) {
        const int x=std::stoi(argv[a]);
        constexpr u64 num=1151*1151,den=1000000;
        const Data data(x,x);
        Match m(data,x,x,Radius(wide(x)*num,den));
        m.solve();
        const auto cert=m.verify(x,x,num,den);
        assert(cert.matching[0]==m.count && cert.cover[0]==m.count);
        Selection larger(m.n.v.size()), smaller=reverse_reachable(m);
        for (int j=0;j<int(larger.size());++j) {
            larger[j]=m.ln[j]<0;
            assert(smaller[j]<=larger[j]);
        }
        auto masks_l=supply_masks(m,larger),masks_s=supply_masks(m,smaller);
        for (int i=0;i<int(masks_l.size());++i) {
            assert((masks_l[i]!=0)==(m.lp[i]<0));
            assert(!(masks_s[i]&~masks_l[i]));
        }
        const int p=int(m.p.v.size()),n=int(m.n.v.size());
        const auto lo=std::upper_bound(data.support.begin(),data.support.end(),x/2);
        const auto hi=data.support.end();
        int b=0;
        if (lo!=hi && ((lo-data.support.begin())&1)) b+=data.mu[*lo];
        if (lo!=hi && ((hi-data.support.begin())&1)) b+=data.mu[hi[-1]];
        assert(std::abs(b)==data.boundaries[0]);
        const int direct_sum=std::accumulate(lo,hi,0,[&](int sum,int q){return sum+data.mu[q];});
        assert(direct_sum==2*(p-n)+b);
        std::cout<<"point "<<x<<' '<<p<<' '<<n<<' '<<m.count<<' '<<p-m.count<<' '
                 <<n-m.count<<' '<<2*(p-n)+b<<' '<<b<<'\n';
        census(x,"minimal",m,smaller,masks_s,true);
        census(x,"complement",m,larger,masks_l,false);
        std::cout<<"done "<<x<<std::endl;
    }
}

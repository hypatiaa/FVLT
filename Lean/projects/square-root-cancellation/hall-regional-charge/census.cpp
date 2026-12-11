#include "reachability.hpp"

constexpr u64 radius_num=1151*1151, radius_den=1000000;
constexpr unsigned rank_26=(1u<<1)|(1u<<3);

struct Counts {
    int all_demand=0, all_supply=0, omitted=0, holes=0;
    int correction() const { return holes-omitted; }
};

struct Region {
    const Shell *first, *last;
    std::array<int,ranks> demand{}, supply{};
    Counts inner, collar;
    int reachable_26=0, reachable_other=0, shared=0, left=0, right=0;
};

// Each bit marks one positive demand rank, irrespective of how many of its
// neighbors reach a given negative target. Difference arrays count the union.
std::vector<unsigned> forward_masks(const Match& m) {
    std::vector<unsigned> mask(m.n.v.size());
    std::vector<int> difference(m.n.v.size()+1);
    for (int k=1;k<ranks;++k) {
        if (m.routes[k].empty()) continue;
        std::fill(difference.begin(),difference.end(),0);
        for (int i=m.p.offsets[k];i<m.p.offsets[k+1];++i) {
            if (m.lp[i]<0) continue;
            const int local=i-m.p.offsets[k];
            for (const auto& row:m.routes[k]) {
                ++difference[row.low[local]];
                --difference[row.high[local]];
            }
        }
        int covering=0;
        for (size_t j=0;j<mask.size();++j) {
            covering+=difference[j];
            if (covering) mask[j]|=1u<<k;
        }
    }
    for (size_t j=0;j<mask.size();++j) assert(bool(mask[j])==(m.ln[j]>=0));
    return mask;
}

void census(int x, const Match& m, bool reverse) {
    const auto& demand=reverse?m.n:m.p;
    const auto& supply=reverse?m.p:m.n;
    Selection selected;
    if (reverse) selected=reverse_reachable(m);
    else for (int level:m.lp) selected.push_back(level>=0);
    const auto mask=reverse?supply_masks(m,selected):forward_masks(m);
    std::vector<int> ordered;
    for (int j=0;j<int(selected.size());++j) if (selected[j]) ordered.push_back(j);
    std::sort(ordered.begin(),ordered.end(),[&](int a,int b){
        return demand.v[a]->product<demand.v[b]->product;
    });

    std::vector<Region> regions;
    const Radius twice(4*m.rho.num,m.rho.den);
    for (int j:ordered) {
        const auto* s=demand.v[j];
        if (regions.empty() || !twice.contains(*regions.back().last,*s)) regions.push_back({s,s});
        else regions.back().last=s;
        ++regions.back().demand[demand.rank[j]];
    }
    const auto locate=[&](const Shell& s) {
        return std::lower_bound(regions.begin(),regions.end(),s.product,
            [](const Region& r,u64 a){return r.last->product<a;});
    };
    const auto boundary=[&](const Region& r,const Shell& s) {
        return m.rho.contains(*r.first,s) || m.rho.contains(*r.last,s);
    };
    int outside_demand=0,outside_supply=0;
    for (int j=0;j<int(demand.v.size());++j) {
        const auto& s=*demand.v[j];
        const auto it=locate(s);
        if (it==regions.end() || s.product<it->first->product) {
            assert(!selected[j]);
            ++outside_demand;
            continue;
        }
        auto& part=boundary(*it,s)?it->collar:it->inner;
        ++part.all_demand;
        part.omitted+=!selected[j];
    }
    for (int j=0;j<int(supply.v.size());++j) {
        const auto& s=*supply.v[j];
        auto it=locate(s);
        const bool inside=it!=regions.end() && s.product>=it->first->product;
        if (inside) {
            auto& part=boundary(*it,s)?it->collar:it->inner;
            ++part.all_supply;
            part.holes+=!mask[j];
        } else {
            ++outside_supply;
            if (!mask[j]) continue;
            const bool on_right=it!=regions.end() && m.rho.contains(s,*it->first);
            const bool on_left=it!=regions.begin() && m.rho.contains(s,*std::prev(it)->last);
            assert(on_right!=on_left);
            if (on_right) ++it->left;
            else { --it; ++it->right; }
        }
        if (!mask[j]) continue;
        ++it->supply[supply.rank[j]];
        const bool low=mask[j]&rank_26, other=mask[j]&~rank_26;
        it->reachable_26+=low;
        it->reachable_other+=other;
        it->shared+=low && other;
    }

    const char* const side=reverse?"reverse":"forward";
    int charged=0, seen_demand=outside_demand, seen_supply=outside_supply;
    for (int i=0;i<int(regions.size());++i) {
        const auto& r=regions[i];
        const int d=std::accumulate(r.demand.begin(),r.demand.end(),0);
        const int s=std::accumulate(r.supply.begin(),r.supply.end(),0);
        assert(d==r.inner.all_demand+r.collar.all_demand-r.inner.omitted-r.collar.omitted);
        assert(s==r.inner.all_supply+r.collar.all_supply-r.inner.holes-r.collar.holes+r.left+r.right);
        assert(s==r.reachable_26+r.reachable_other-r.shared);
        assert(d>s);
        charged+=d-s;
        seen_demand+=r.inner.all_demand+r.collar.all_demand;
        seen_supply+=r.inner.all_supply+r.collar.all_supply;
        std::cout<<"regional "<<x<<' '<<side<<' '<<i<<' '<<r.first->product<<' '<<r.last->product
                 <<' '<<d<<' '<<s<<' '<<d-s;
        for (auto part:{r.inner,r.collar})
            std::cout<<' '<<part.all_demand<<' '<<part.all_supply<<' '<<part.omitted<<' '<<part.holes;
        std::cout<<' '<<r.left<<' '<<r.right<<' '<<r.reachable_26<<' '<<r.reachable_other<<' '<<r.shared;
        for (int k=1;k<ranks;++k) std::cout<<' '<<r.demand[k]<<' '<<r.supply[k];
        std::cout<<'\n';
    }
    assert(seen_demand==int(demand.v.size()) && seen_supply==int(supply.v.size()));
    assert(charged==seen_demand-m.count);
    std::cout<<"total "<<x<<' '<<side<<' '<<regions.size()<<' '<<charged
             <<' '<<outside_demand<<' '<<outside_supply<<std::endl;
}

int main(int argc,char** argv) {
    assert(argc>1);
    std::vector<int> xs;
    for (int i=1;i<argc;++i) xs.push_back(std::stoi(argv[i]));
    assert(std::is_sorted(xs.begin(),xs.end()));
    const Data data(xs.front(),xs.back());
    std::unique_ptr<Match> previous;
    for (int x:xs) {
        auto m=std::make_unique<Match>(data,x,x,Radius(wide(x)*radius_num,radius_den));
        if (previous) m->seed(*previous);
        previous.reset();
        m->solve();
        const auto cert=m->verify(x,x,radius_num,radius_den);
        assert(cert.matching[0]==m->count && cert.cover[0]==m->count);
        const int p=int(m->p.v.size()), n=int(m->n.v.size());
        const auto lo=std::upper_bound(data.support.begin(),data.support.end(),x/2);
        const auto hi=std::upper_bound(data.support.begin(),data.support.end(),x);
        const int v=std::accumulate(lo,hi,0,[&](int sum,int q){return sum+data.mu[q];});
        const int b=v-2*(p-n);
        assert(std::abs(b)<=2 && std::abs(b)==data.boundaries[x-data.origin]);
        std::cout<<"point "<<x<<' '<<p<<' '<<n<<' '<<m->count<<' '<<p-m->count<<' '<<n-m->count
                 <<' '<<v<<' '<<b<<std::endl;
        census(x,*m,false);
        census(x,*m,true);
        previous=std::move(m);
    }
}

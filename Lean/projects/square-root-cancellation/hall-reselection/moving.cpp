#include <fstream>
#include <map>
#include <sstream>
#include "census_reused.hpp"

struct OldCut {
    int p=0, n=0, matched=0, weight=0, allowance=0;
    std::array<int,ranks> demand{}, supply{};
    std::array<std::vector<std::pair<u64,u64>>,ranks> spans;
};

using Bools = std::vector<uint8_t>;

Bools neighbors(const Match& m, const Bools& cut) {
    std::vector<int> diff(m.n.v.size()+1);
    for (int i=0; i<int(cut.size()); ++i) {
        if (!cut[i]) continue;
        const int k=m.p.rank[i], at=i-m.p.offsets[k];
        for (const auto& row : m.routes[k]) {
            ++diff[row.low[at]];
            --diff[row.high[at]];
        }
    }
    Bools result(m.n.v.size());
    int running=0;
    for (int j=0; j<int(result.size()); ++j) {
        running+=diff[j];
        result[j]=running>0;
    }
    return result;
}

std::array<int,3> compare(const Bools& old, const Bools& current, int begin, int end) {
    std::array<int,3> result{};
    for (int i=begin; i<end; ++i)
        if (old[i] || current[i])
            ++result[old[i] && current[i] ? 0 : old[i] ? 1 : 2];
    return result;
}

int count(const Bools& values) {
    return int(std::count(values.begin(), values.end(), uint8_t(1)));
}

void analyze(int x, const OldCut& old) {
    const Data data(x,x);
    const Match narrow(data,x,x,Radius(wide(x)*1151*1151,1000000));
    Match wide_graph(data,x,x,Radius(wide(x)*1250*1250,1000000));
    wide_graph.solve();
    hall_certificate(data,wide_graph,x,1250,1000);
    assert(int(wide_graph.p.v.size())==old.p && int(wide_graph.n.v.size())==old.n);
    assert(data.weight(x,old.matched)==old.weight);
    Bools a(old.p), b(old.p);
    for (int k=1; k<ranks; ++k) {
        const auto& spans=old.spans[k];
        auto block=spans.begin();
        for (int i=narrow.p.offsets[k]; i<narrow.p.offsets[k+1]; ++i) {
            const auto prod=narrow.p.v[i]->product;
            while (block!=spans.end() && block->second<prod) ++block;
            a[i]=block!=spans.end() && block->first<=prod;
            b[i]=wide_graph.lp[i]>=0;
        }
        assert(std::count(a.begin()+narrow.p.offsets[k],
                          a.begin()+narrow.p.offsets[k+1],uint8_t(1))==old.demand[k]);
    }
    const auto a_old=neighbors(narrow,a), a_wide=neighbors(wide_graph,a);
    const auto b_wide=neighbors(wide_graph,b), b_old=neighbors(narrow,b);
    for (int j=0; j<old.n; ++j) {
        assert(a_old[j]<=a_wide[j] && b_old[j]<=b_wide[j]);
        assert(b_wide[j]==(wide_graph.ln[j]>=0));
    }
    int pa=count(a), pb=count(b);
    assert(pa-count(a_old)==old.p-old.matched);
    assert(pb-count(b_wide)==old.p-wide_graph.count);
    std::cout<<"movement "<<x<<' '<<pa<<' '<<pb<<' '<<pa-count(a_old)<<' '
             <<pa-count(a_wide)<<' '<<pb-count(b_old)<<' '<<pb-count(b_wide)<<' '
             <<std::max(old.p,old.n)-old.matched<<' '<<std::max(old.p,old.n)-wide_graph.count<<'\n';
    for (int k=1; k<ranks; ++k) {
        auto demand=compare(a,b,narrow.p.offsets[k],narrow.p.offsets[k+1]);
        auto supply=compare(a_wide,b_wide,narrow.n.offsets[k],narrow.n.offsets[k+1]);
        auto added=compare(a_old,a_wide,narrow.n.offsets[k],narrow.n.offsets[k+1]);
        assert(added[0]==old.supply[k]);
        if (!std::accumulate(demand.begin(),demand.end(),0) &&
            !std::accumulate(supply.begin(),supply.end(),0)) continue;
        std::cout<<"movement_rank "<<x<<' '<<2*k;
        for (int v:demand) std::cout<<' '<<v;
        for (int v:supply) std::cout<<' '<<v;
        std::cout<<' '<<added[2]<<'\n';
    }
    census(data,wide_graph,x);
    std::cout<<"moving_done "<<x<<std::endl;
}

int main() {
    std::ifstream f("OLD-CUTS.tsv");
    assert(f);
    std::map<int,OldCut> cuts;
    std::string line;
    while (std::getline(f,line)) {
        std::istringstream in(line);
        std::string tag;
        int x;
        in>>tag>>x;
        auto& c=cuts[x];
        if (tag=="point") {
            int coverage,budget,delta;
            in>>c.p>>c.n>>coverage>>c.matched>>c.weight>>budget>>delta>>c.allowance;
            assert(delta==c.p-c.matched);
        } else if (tag=="rank") {
            int rank,population_p,population_n;
            in>>rank>>population_p>>population_n>>c.demand[rank/2]>>c.supply[rank/2];
        } else if (tag=="component") {
            int rank,a,b,d,e;
            in>>rank>>a>>b>>d>>e;
            c.spans[rank/2].emplace_back(u64(a)*b,u64(d)*e);
        }
    }
    for (const auto& [x,c] : cuts) analyze(x,c);
}

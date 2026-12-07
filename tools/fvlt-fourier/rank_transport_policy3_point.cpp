#define main original_transport_sweep
#include "rank_transport_policy3_base.cpp"
#undef main

#include <bit>

struct RankCut {
    int p=0,n=0,a=0,b=0,rank4_neighbors=0,no_p=0,no_n=0;
};

int sqrt_budget(int x) {
    int k=int(std::sqrt(double(x)));
    while (1LL*k*k>x) --k;
    while (1LL*(k+1)*(k+1)<=x) ++k;
    return k;
}

int rank4_only_deficiency(const Match& m) {
    // Merge the three admissible negative rank lists and use the earliest
    // eligible center. The positive-centered intervals are ordered at both ends.
    std::array<int,3> cursors{m.n.offsets[1],m.n.offsets[2],m.n.offsets[3]};
    int matched=0;
    for(int i=m.p.offsets[2];i<m.p.offsets[3];++i) {
        auto const& a=*m.p.v[i];
        int chosen=-1;
        for(int k=0;k<3;++k) {
            int& j=cursors[k];
            const int stop=m.n.offsets[k+2];
            while(j<stop && m.n.v[j]->product<a.product && !m.rho.contains(a,*m.n.v[j])) ++j;
            if(j<stop && m.rho.contains(a,*m.n.v[j]) &&
               (chosen<0 || m.n.v[j]->product<m.n.v[cursors[chosen]]->product)) chosen=k;
        }
        if(chosen>=0) {++cursors[chosen];++matched;}
    }
    return m.p.offsets[3]-m.p.offsets[2]-matched;
}

void hall_components(const Match& m,int x) {
    const Radius twice(4*m.rho.num,m.rho.den);
    for(int rank=1;rank<ranks;++rank) {
        int first=-1,last=-1,components=0,largest=0;
        const auto dump = [&]() {
            if(first<0) return;
            const int count=last-first+1;
            largest=std::max(largest,count);++components;
            std::cout<<"component "<<x<<' '<<2*rank<<' '<<m.p.v[first]->q<<' '<<m.p.v[first]->r<<' '
                     <<m.p.v[last]->q<<' '<<m.p.v[last]->r<<' '<<count<<'\n';
        };
        for(int i=m.p.offsets[rank];i<m.p.offsets[rank+1];++i) {
            if(m.lp[i]<0) continue;
            if(last<0 || !twice.contains(*m.p.v[last],*m.p.v[i])) {
                dump();first=i;
            } else {
                // Otherwise the two radius-R intervals cover the intervals
                // of all intervening same-rank positive centers.
                assert(last+1==i);
            }
            last=i;
        }
        dump();
        if(components) std::cout<<"components "<<x<<' '<<2*rank<<' '<<components<<' '<<largest<<'\n';
    }
}

void hall_certificate(const Data& data, const Match& m, int x, int num, int den) {
    const auto checked=m.verify(x,x,u64(num)*num,u64(den)*den);
    assert(checked.matching[0]==m.count && checked.cover[0]==m.count);
    std::array<RankCut,ranks> cuts{};
    std::array<std::array<int,16>,ranks> positive_cells{},negative_cells{};
    std::array<std::array<int,ranks>,ranks> matches{};
    std::vector<int> from4(m.n.v.size()+1),neighborhood(m.n.v.size()+1),full(m.n.v.size()+1);
    int budget=sqrt_budget(x),boundary=data.boundaries[x-data.origin];
    auto cell = [x](const Shell& s) {return std::min(15,int(16*s.coord/(u64(x)*scale)));};
    for (int i=0;i<int(m.p.v.size());++i) {
        int rank=m.p.rank[i],at=i-m.p.offsets[rank];
        auto& r=cuts[rank];
        ++r.p;
        bool degree=false;
        if (m.pm[i]>=0) ++matches[rank][m.n.rank[m.pm[i]]];
        const bool reachable=m.lp[i]>=0;
        if (reachable) {++r.a; ++positive_cells[rank][cell(*m.p.v[i])];}
        for(auto const& edge:m.routes[rank]) {
            const int lo=edge.low[at],hi=edge.high[at];
            if(lo==hi) continue;
            degree=true; ++full[lo];--full[hi];
            if(reachable) {
                ++neighborhood[lo]; --neighborhood[hi];
                if(rank==2) {++from4[lo]; --from4[hi];}
            }
        }
        if(!degree) ++r.no_p;
    }
    int from4_running=0,neighbor_running=0,full_running=0;
    for(int j=0;j<int(m.n.v.size());++j) {
        const int rank=m.n.rank[j];
        auto& r=cuts[rank];
        ++r.n; from4_running+=from4[j]; neighbor_running+=neighborhood[j];full_running+=full[j];
        assert((neighbor_running>0)==(m.ln[j]>=0));
        if(neighbor_running) {++r.b; ++negative_cells[rank][cell(*m.n.v[j])];}
        if(from4_running) ++r.rank4_neighbors;
        if(!full_running) ++r.no_n;
    }
    int p=int(m.p.v.size()),n=int(m.n.v.size()),m_required=std::max(0,(2*(p+n)+boundary-budget+3)/4);
    const int deficiency=p-m.count, allowance=p-m_required, weight=data.weight(x,m.count);
    assert((deficiency<=allowance)==(weight<=budget));
    int delta=0,best_unrestricted=0,best_mask=0;
    // Full positive ranks and unlimited distance give a lower bound on the
    // needed deficiency, without any geometric restriction.
    for(int mask=1;mask<(1<<(ranks-1));++mask) {
        int bound=0,allowed_negatives=0;
        for(int i=1;i<ranks;++i) if(mask&(1<<(i-1))) {
            if(!cuts[i].p) continue;
            bound+=cuts[i].p;
            for(int j=1;j<ranks;++j) if(allowed(i,j)) allowed_negatives|=1<<(j-1);
        }
        for(int j=1;j<ranks;++j) if(allowed_negatives&(1<<(j-1))) bound-=cuts[j].n;
        if(bound>best_unrestricted) {best_unrestricted=bound;best_mask=mask;}
    }
    for(auto r:cuts) delta+=r.a-r.b;
    assert(delta==deficiency && best_unrestricted<=deficiency);
    const int rank4_only=rank4_only_deficiency(m);
    assert(rank4_only<=deficiency);
    std::cout<<"point "<<x<<' '<<p<<' '<<n<<' '<<boundary<<' '<<m.count<<' '<<weight<<' '<<budget<<' '
             <<deficiency<<' '<<allowance<<' '<<best_unrestricted<<' '<<best_mask<<' '<<rank4_only<<'\n';
    for(int i=1;i<ranks;++i) {
        const auto r=cuts[i];
        if(!r.p && !r.n) continue;
        std::cout<<"rank "<<x<<' '<<2*i<<' '<<r.p<<' '<<r.n<<' '<<r.a<<' '<<r.b<<' '
                 <<r.a-r.b<<' '<<r.rank4_neighbors<<' '<<r.no_p<<' '<<r.no_n<<'\n';
        for(int j=1;j<ranks;++j) if(matches[i][j])
            std::cout<<"flow "<<x<<' '<<2*i<<' '<<2*j<<' '<<matches[i][j]<<'\n';
        for(int j=7;j<16;++j) if(positive_cells[i][j] || negative_cells[i][j])
            std::cout<<"cell "<<x<<' '<<2*i<<' '<<j<<' '<<positive_cells[i][j]<<' '<<negative_cells[i][j]<<'\n';
    }
    hall_components(m,x);
    std::cout<<"done "<<x<<std::endl;
}

int main(int argc,char** argv) {
    if(argc<4) {
        std::cerr<<"usage: hall-scale RATIO_NUM RATIO_DEN CUTOFF [MORE_CUTOFFS...]\n";
        return 2;
    }
    const int num=2*std::stoi(argv[1]),den=2*std::stoi(argv[2]);
    assert(num>0 && den>0 && num<=2*den && den<=20000000);
    std::vector<int> points;
    for(int j=3;j<argc;++j) points.push_back(std::stoi(argv[j]));
    std::sort(points.begin(),points.end());
    const int last=points.back();
    assert(points.front()>0 && last<=500000000);
    // For distant checkpoints, only endpoint boundary values are needed.
    // Initialize the base dataset at the highest cutoff and recalculate the
    // signed boundary and number of active shells at each requested point.
    Data data(last,last);
    data.origin=0;
    data.boundaries.assign(points.size(),0); data.totals.assign(points.size(),0);
    std::unique_ptr<Match> previous;
    for(int x:points) {
        const auto lo=std::upper_bound(data.support.begin(),data.support.end(),x/2);
        const auto hi=std::upper_bound(data.support.begin(),data.support.end(),x);
        int b=0;
        if(lo!=hi && ((lo-data.support.begin())&1)) b+=data.mu[*lo];
        if(lo!=hi && ((hi-data.support.begin())&1)) b+=data.mu[hi[-1]];
        auto current=std::make_unique<Match>(data,x,x,Radius(wide(x)*num*num,u64(den)*den));
        if(previous) current->seed(*previous);
        previous.reset();
        current->solve();
        data.origin=x;data.boundaries[0]=std::abs(b);data.totals[0]=int(current->p.v.size()+current->n.v.size());
        hall_certificate(data,*current,x,num,den);
        std::cout<<"signed "<<x<<' '<<2*(int(current->p.v.size())-int(current->n.v.size()))+b<<' '<<b<<std::endl;
        previous=std::move(current);
    }
}

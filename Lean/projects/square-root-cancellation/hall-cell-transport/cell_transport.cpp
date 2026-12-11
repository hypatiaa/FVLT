#define main band_sweep_main
#include "rank_transport_policy3_base.cpp"
#undef main

struct Group {
    u64 cell;
    const Shell *first, *last;
    int size, node;
};
using Groups = std::array<std::vector<Group>,ranks>;

Groups group(const Layout& layout,u64 width,int& nodes) {
    Groups out;
    for (int k=1;k<ranks;++k) {
        for (int i=layout.offsets[k];i<layout.offsets[k+1];++i) {
            const auto* shell=layout.v[i];
            const u64 cell=shell->coord/width;
            auto& g=out[k];
            if (g.empty() || g.back().cell!=cell) g.push_back({cell,shell,shell,1,nodes++});
            else { g.back().last=shell; ++g.back().size; }
        }
    }
    return out;
}

struct Arc { int to, reverse, left, initial; };

struct Flow {
    std::vector<std::vector<Arc>> graph;
    std::vector<int> level, cursor, queue;
    std::vector<std::pair<int,int>> path;

    explicit Flow(int n) : graph(n),level(n),cursor(n),queue(n) {}

    int add(int from,int to,int cap) {
        const int a=int(graph[from].size()), b=int(graph[to].size());
        graph[from].push_back({to,b,cap,cap});
        graph[to].push_back({from,a,0,0});
        return a;
    }

    bool layer() {
        std::fill(level.begin(),level.end(),-1);
        queue[0]=0; level[0]=0;
        int end=1;
        for (int i=0;i<end;++i) {
            const int v=queue[i];
            for (const auto& edge:graph[v]) if (edge.left && level[edge.to]<0) {
                level[edge.to]=level[v]+1;
                queue[end++]=edge.to;
            }
        }
        return level[1]>=0;
    }

    int augment(int infinity) {
        path.clear();
        int v=0;
        while (v!=1) {
            const int edge_count=int(graph[v].size());
            auto& next=cursor[v];
            while (next<edge_count) {
                const auto& edge=graph[v][next];
                if (edge.left && level[edge.to]==level[v]+1) break;
                ++next;
            }
            if (next==edge_count) {
                level[v]=-1;
                if (path.empty()) return 0;
                v=path.back().first;
                path.pop_back();
                ++cursor[v];
            } else {
                path.emplace_back(v,next);
                v=graph[v][next].to;
            }
        }
        int amount=infinity;
        for (auto [vertex,i]:path) amount=std::min(amount,graph[vertex][i].left);
        for (auto [vertex,i]:path) {
            auto& edge=graph[vertex][i];
            edge.left-=amount;
            graph[edge.to][edge.reverse].left+=amount;
        }
        return amount;
    }

    int solve(int infinity) {
        int answer=0;
        while (layer()) {
            std::fill(cursor.begin(),cursor.end(),0);
            while (int amount=augment(infinity)) answer+=amount;
        }
        return answer;
    }

    void verify(int matching) const {
        int cut=0;
        std::vector<int> balance(graph.size());
        for (int v=0;v<int(graph.size());++v) {
            for (const auto& e:graph[v]) if (e.initial) {
                const int used=e.initial-e.left;
                assert(0<=used && used<=e.initial && graph[e.to][e.reverse].left==used);
                balance[v]+=used; balance[e.to]-=used;
                if (level[v]>=0 && level[e.to]<0) {
                    assert(!e.left);
                    cut+=e.initial;
                }
            }
        }
        assert(level[1]<0 && cut==matching && balance[0]==matching && balance[1]==-matching);
        for (size_t v=2;v<graph.size();++v) assert(!balance[v]);
    }
};

struct RouteAmount { int vertex, arc, positive_rank, negative_rank; bool cross; };

void potential_census(int x,const Groups& demand,const Groups& supply,const std::vector<unsigned>& mask,
                      const std::vector<int>& fresh,bool reverse,int reward) {
    using RankCounts=std::array<int,ranks>;
    std::vector<RankCounts> counts_d(mask.size()),counts_s(mask.size());
    size_t first=mask.size(),last=0;
    std::array<unsigned,1<<ranks> eligible{};
    for (int k=1;k<ranks;++k) {
        for (const auto& a:demand[k]) {
            counts_d[a.cell+1][k]=a.size;
            first=std::min(first,size_t(a.cell+1)); last=std::max(last,size_t(a.cell+1));
        }
        for (const auto& b:supply[k]) {
            counts_s[b.cell+1][k]=b.size;
            first=std::min(first,size_t(b.cell+1)); last=std::max(last,size_t(b.cell+1));
        }
    }
    for (unsigned set=0;set<eligible.size();++set)
        for (int k=1;k<ranks;++k) if (set&(1u<<k))
            for (int j=1;j<ranks;++j) if (reverse?allowed(j,k):allowed(k,j)) eligible[set]|=1u<<j;

    RankCounts pd{},ps{};
    auto evaluate=[&](unsigned set) {
        int sum=0;
        for (int k=1;k<ranks;++k) {
            if (set&(1u<<k)) sum+=pd[k];
            if (eligible[set]&(1u<<k)) sum-=ps[k];
        }
        return sum;
    };
    long long positive=0,negative=0;
    int max_shortfall=0,cost_at_max=0,jump_at_max=0,bad=0;
    size_t at=0;
    for (size_t j=first;j<=last;++j) {
        for (int k=1;k<ranks;++k) { pd[k]+=counts_d[j][k]; ps[k]+=counts_s[j][k]; }
        const int jump=evaluate(mask[j])-evaluate(mask[j+1]);
        positive+=std::max(0,jump); negative+=std::min(0,jump);
        if (j<last && mask[j]!=mask[j+1]) {
            // Give a switch *both* adjacent fresh-supply credits as a generous
            // control. This can reuse a credit from another switch.
            const int nearby=fresh[j]+fresh[j+1];
            const int shortfall=jump-nearby;
            bad+=shortfall>0;
            if (shortfall>max_shortfall) {
                max_shortfall=shortfall; at=j-1; jump_at_max=jump; cost_at_max=nearby;
            }
        }
    }
    assert(positive+negative==reward);
    std::cout<<"potential "<<x<<' '<<(reverse?"reverse":"forward")<<' '
             <<positive<<' '<<negative<<' '<<bad<<' '<<max_shortfall<<' '
             <<at<<' '<<jump_at_max<<' '<<cost_at_max<<'\n';
}

void ledger(int x,int split,const Groups& demand,const Groups& supply,const Flow& flow,
            bool reverse,int deficit) {
    u64 last=0;
    for (int k=1;k<ranks;++k) {
        if (!demand[k].empty()) last=std::max(last,demand[k].back().cell);
        if (!supply[k].empty()) last=std::max(last,supply[k].back().cell);
    }
    // Pad both ends so j±1 is defined even for the outer cells.
    std::vector<unsigned> selected(last+3);
    std::vector<int> pop_demand(last+3),own_supply(last+3),fresh_supply(last+3);
    for (int k=1;k<ranks;++k) for (const auto& a:demand[k])
        if ((flow.level[a.node]<0)==reverse) {
            selected[a.cell+1]|=1u<<k;
            pop_demand[a.cell+1]+=a.size;
        }
    for (int k=1;k<ranks;++k) {
        unsigned accepted=0;
        for (int l=1;l<ranks;++l)
            if (reverse?allowed(k,l):allowed(l,k)) accepted|=1u<<l;
        for (const auto& b:supply[k]) {
            const u64 j=b.cell+1;
            const bool own=selected[j]&accepted;
            const bool fresh=!own && split<0 && ((selected[j-1]|selected[j+1])&accepted);
            assert((own || fresh)==((flow.level[b.node]<0)==reverse));
            if (own) own_supply[j]+=b.size;
            if (fresh) fresh_supply[j]+=b.size;
        }
    }
    int reward=0,cost=0,changes=0,active=0,positive=0;
    for (size_t j=1;j<selected.size();++j) {
        const int term=pop_demand[j]-own_supply[j];
        reward+=term;
        cost+=fresh_supply[j];
        changes+=selected[j]!=selected[j-1];
        active+=selected[j]!=0;
        positive+=std::max(0,term);
    }
    assert(reward-cost==deficit);
    std::cout<<"ledger "<<x<<' '<<split<<' '<<(reverse?"reverse":"forward")<<' '
             <<reward<<' '<<cost<<' '<<deficit<<' '<<positive<<' '<<active<<' '<<changes<<'\n';
    if (split<0) potential_census(x,demand,supply,selected,fresh_supply,reverse,reward);
}

void solve(int x,const Layout& positives,const Layout& negatives, const Radius& radius,int split) {
    const int subdivisions=std::max(1,std::abs(split));
    const u64 width=std::max(u64(1),radius.fixed/subdivisions);
    const u64 span=(radius.fixed+1)/width+1;
    int nodes=2;
    const auto p=group(positives,width,nodes), n=group(negatives,width,nodes);
    const int P=int(positives.v.size()), N=int(negatives.v.size()), infinity=P+N+1;
    Flow flow(nodes);
    std::vector<RouteAmount> routes;
    for (int k=1;k<ranks;++k) {
        for (auto const& a:p[k]) flow.add(0,a.node,a.size);
        for (auto const& b:n[k]) flow.add(b.node,1,b.size);
    }
    for (int k=1;k<ranks;++k) for (int l=1;l<ranks;++l) if (allowed(k,l)) {
        for (auto const& a:p[k]) {
            const u64 reach=split<0?1:(split?span:0);
            auto it=std::lower_bound(n[l].begin(),n[l].end(),a.cell>reach?a.cell-reach:0,
                [](const Group& b,u64 cell){return b.cell<cell;});
            for (;it!=n[l].end() && it->cell<=a.cell+reach;++it) {
                const auto& b=*it;
                const bool complete=radius.contains(*a.first,*b.last) && radius.contains(*a.last,*b.first);
                if (split<0) assert(complete);
                if (!complete) continue;
                const int at=flow.add(a.node,b.node,infinity);
                routes.push_back({a.node,at,k,l,a.cell!=b.cell});
            }
        }
    }
    const int M=flow.solve(infinity);
    flow.verify(M);
    int cross_cells=0,cross_ranks=0;
    std::array<std::array<int,ranks>,ranks> by_route{};
    for (const auto& route:routes) {
        const int used=infinity-flow.graph[route.vertex][route.arc].left;
        cross_cells+=route.cross?used:0;
        cross_ranks+=route.positive_rank!=route.negative_rank?used:0;
        by_route[route.positive_rank][route.negative_rank]+=used;
    }
    int source_cut=0, neighbor_cut=0;
    for (int k=1;k<ranks;++k) {
        int d=0,s=0,pop_p=0,pop_n=0,m_p=0,m_n=0;
        for (const auto& a:p[k]) { pop_p+=a.size; if (flow.level[a.node]>=0) d+=a.size; }
        for (const auto& b:n[k]) { pop_n+=b.size; if (flow.level[b.node]>=0) s+=b.size; }
        for (int l=1;l<ranks;++l) { m_p+=by_route[k][l]; m_n+=by_route[l][k]; }
        source_cut+=d; neighbor_cut+=s;
        if (pop_p || pop_n)
            std::cout<<"rank "<<x<<' '<<split<<' '<<2*k<<' '<<d<<' '<<s<<' '<<pop_p-m_p<<' '<<pop_n-m_n<<'\n';
    }
    assert(source_cut-neighbor_cut==P-M);
    if (split<=0) {
        ledger(x,split,p,n,flow,false,P-M);
        ledger(x,split,n,p,flow,true,N-M);
    }
    std::cout<<"cell "<<x<<' '<<split<<' '<<width<<' '<<nodes-2<<' '<<routes.size()<<' '
             <<P<<' '<<N<<' '<<M<<' '<<P-M<<' '<<N-M<<' '<<cross_cells<<' '
             <<cross_ranks<<' '<<source_cut<<' '<<neighbor_cut<<std::endl;
}

int main(int argc,char** argv) {
    assert(argc>=3);
    const int max_split=std::stoi(argv[1]);
    assert(max_split>=0 && max_split<=32);
    for (int i=2;i<argc;++i) {
        const int x=std::stoi(argv[i]);
        const Data data(x,x);
        const Layout p(data.plus,x,x), n(data.minus,x,x);
        const Radius rho(wide(x)*1151*1151,1000000);
        const auto start=std::upper_bound(data.support.begin(),data.support.end(),x/2);
        const int v=std::accumulate(start,data.support.end(),0,[&](int sum,int a){return sum+data.mu[a];});
        const int b=v-2*(int(p.v.size())-int(n.v.size()));
        assert(std::abs(b)==data.boundaries[0]);
        std::cout<<"band "<<x<<' '<<v<<' '<<b<<' '<<rho.fixed<<std::endl;
        solve(x,p,n,rho,0);
        solve(x,p,n,rho,-2);
        for (int m=1;m<=max_split;m*=2) solve(x,p,n,rho,m);
    }
}

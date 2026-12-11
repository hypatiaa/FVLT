#define main transport_sweep_main
#include "rank_transport_policy3_base.cpp"
#undef main

int main(int argc, char** argv) {
    for (int i = 1; i < argc; ++i) {
        const int x = std::stoi(argv[i]);
        assert(x > 0 && x <= 500000000);
        const Data data(x, x);
        for (const int num : {1151, 1200, 1250, 1500}) {
            constexpr u64 den_squared = 1000000;
            const auto num_squared = u64(num)*num;
            Match m(data, x, x, Radius(wide(x)*num_squared, den_squared));
            m.greedy();
            const int greedy_weight = data.weight(x, m.count);
            std::fill(m.pm.begin(), m.pm.end(), -1);
            std::fill(m.nm.begin(), m.nm.end(), -1);
            m.count = 0;
            m.solve();
            const auto verified = m.verify(x, x, num_squared, den_squared);
            assert(verified.matching[0] == m.count && verified.cover[0] == m.count);
            std::cout << "radius " << x << ' ' << num << ' ' << greedy_weight << ' '
                      << data.weight(x, m.count) << ' ' << m.count << std::endl;
        }
    }
}

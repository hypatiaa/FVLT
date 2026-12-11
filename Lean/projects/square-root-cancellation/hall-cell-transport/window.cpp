#include "cells_reused.hpp"

int main() {
    constexpr int peak=73791943, first=peak-500000, last=peak+500000, step=25000;
    const Data data(first,last);
    for (int left=first;left<=last;left+=step) {
        const int right=std::min(last,left+step-1);
        const Layout common_p(data.plus,right,left), common_n(data.minus,right,left);
        const Layout outer_p(data.plus,left,right), outer_n(data.minus,left,right);
        std::cout<<"envelope "<<left<<' '<<right<<' '<<outer_p.v.size()<<' '<<outer_n.v.size()<<'\n';
        const Radius bottom(wide(left)*1151*1151,1000000);
        solve(left,common_p,common_n,bottom,-2);
    }
}

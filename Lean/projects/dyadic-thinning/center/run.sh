set -eu
python3 prep.py
g++ -O3 ticks.cpp -o sweep
mkdir -p regen
(cd regen;../sweep 300482;cmp 300482.dat ../300482.dat)
python3 probe.py 1
g++ -O3 net.cpp -o net
./net 300482.loop <rem
cut -d' ' -f1-3 newcross >>300482.loop.flow
sed 's/int z=abs(p\[e\]-p\[l\]);e=l;/int z=abs(p[e]-p[l]);if(w[d]==1\&\&z>16) rec<<d<<" "<<q<<" "<<mu[d]*(p[e]-p[l])<<"\\n";e=l;/;s/int h=stoi/ofstream rec("recomputed");int h=stoi/' check.cpp > independent.cpp
g++ -O3 independent.cpp -o verify
./verify 300482 <300482.dat
python3 validate.py

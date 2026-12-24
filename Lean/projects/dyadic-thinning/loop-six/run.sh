set -eu
python3 test.py
head cross
g++ -O3 net.cpp -o net
./net 300482.loop <rem
cat cross >>300482.loop.flow
g++ -O3 check.cpp -o check
./check 300482 <300482.dat

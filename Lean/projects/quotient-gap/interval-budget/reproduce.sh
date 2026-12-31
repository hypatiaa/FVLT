set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
"${CC:-clang}" -O3 -fno-math-errno -fPIC -nostdlib -shared scan.c -o scan.so
python3 -u run.py >scan.log
python3 summary.py >summary.log
python3 audit.py >audit.log
cat audit.log

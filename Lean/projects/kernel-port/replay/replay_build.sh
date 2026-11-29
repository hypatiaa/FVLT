#!/bin/bash
# replay_build.sh: build the 68-module kernel-port closure in order (Lean 4.35 + v36 Mathlib packages only), then leanchecker each of the 33 linked modules.
cd ~/skel_kernel_port_replay_20261128 || exit 2
V=~/rule30_theorem_library/v36; TC=~/.elan/toolchains/leanprover--lean4---v4.35.0
LP="$PWD/build:$V/.lake/build/lib/lean"; for d in $V/.lake/packages/*/.lake/build/lib/lean; do LP="$LP:$d"; done
export PATH=$TC/bin:$PATH LEAN_PATH=$LP LEAN_NUM_THREADS=1
mkdir -p build logs; : > results.txt
while IFS=$'\t' read -r mod rel; do
  out=build/$(echo $mod | tr . /); mkdir -p $(dirname $out)
  # reuse v36 oleans only for top-level FVLT modules (a build/Ruliology folder would shadow v36's whole Ruliology tree)
  same=""; case $mod in *.*) ;; *) cand=$V/theorems/$(basename $rel); [ -f $cand ] && cmp -s src/$rel $cand && same=$cand;; esac
  if [ -n "$same" ]; then echo "reuse $mod (byte-identical to $same, v36 olean)" >> results.txt; continue; fi
  s=$(date +%s)
  taskset -c 0-3 nice -n 19 timeout 3600 prlimit --as=36507222016 lean -j1 -M12288 -o $out.olean -i $out.ilean src/$rel > logs/$mod.log 2>&1; rc=$?
  echo "build $mod rc=$rc secs=$(( $(date +%s)-s )) sorry=$(grep -c "declaration uses 'sorry'\|declaration uses \`sorry\`" logs/$mod.log)" >> results.txt
  [ $rc -ne 0 ] && echo "STOP at $mod" >> results.txt && break
done < build_order.txt
grep -q "^STOP" results.txt && { echo DONE >> results.txt; exit 1; }
for m in $(cat linked_modules.txt); do s=$(date +%s); timeout 3600 nice -n 19 leanchecker $m > logs/$m.chk 2>&1; echo "check $m rc=$? secs=$(( $(date +%s)-s ))" >> results.txt; done
echo DONE >> results.txt

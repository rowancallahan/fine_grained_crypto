#!/bin/bash
# usage: tender.sh n w B d lo hi   — runs chunks lo..hi-1 at split depth d, 4 in parallel.
# Writes logs/T_n_w_B_d_lo_hi.log and summary_*.txt; exits 1 (loudly) unless every chunk printed RESULT.
set -u
n=$1;w=$2;B=$3;d=$4;lo=$5;hi=$6
g++ -O3 -march=native -o fam fam.cpp || { echo "COMPILE FAILED"; exit 1; }
mkdir -p logs; out=logs/T_${n}x${w}_B${B}_d${d}_${lo}_${hi}.log; : > $out
seq $lo $((hi-1)) | xargs -P 4 -I{} sh -c "./fam $n $w $B $d {} \$(({}+1)) 2>/dev/null | sed 's/^/chunk {} /' >> $out"
want=$((hi-lo)); got=$(grep -c "RESULT" $out); found=$(grep -c "FOUND" $out)
nodes=$(grep RESULT $out | sed 's/.*nodes=\([0-9]*\).*/\1/' | paste -sd+ | bc)
missing=$(comm -23 <(seq $lo $((hi-1)) | sort) <(grep RESULT $out | awk '{print $2}' | sort) | head -5 | tr '\n' ' ')
s=summary_${n}x${w}_B${B}_d${d}_${lo}_${hi}.txt
echo "n=$n w=$w B=$B d=$d range=[$lo,$hi) want=$want got=$got found=$found nodes=$nodes missing_sample=$missing" | tee $s
grep FOUND $out | head -3 | tee -a $s
[ "$got" -eq "$want" ] || { echo "INCOMPLETE: $got of $want chunks"; exit 1; }

#!/bin/bash
# usage: drive.sh LOG T G0 PROB n k [nopromise] ; ascending G until SAT, per-G timeout T
LOG=$1; T=$2; G=$3; shift 3
while true; do
  out=$(timeout $T python3 place_sat.py $1 $2 $3 $G $4); rc=$?
  if [ $rc -eq 124 ]; then echo "$* G=$G TIMEOUT ${T}s" >> $LOG; else echo "$out" >> $LOG; fi
  echo "$out" | grep -q " SAT " && break
  G=$((G+1)); [ $G -gt 40 ] && break
done

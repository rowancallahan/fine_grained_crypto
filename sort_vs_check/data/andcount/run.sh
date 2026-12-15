#!/bin/bash
# usage: run.sh kind n w kmin kmax ; stops at first SAT
kind=$1;n=$2;w=$3
for k in $(seq $4 $5); do
  out=$(timeout 118 python3 mc.py $kind $n $w $k) || out="$kind $n $w $k TIMEOUT"
  echo "$out"; case "$out" in *" SAT"*) break;; *TIMEOUT*) break;; esac
done

#!/bin/bash
# usage: hunt_all.sh B "s list" "lemma list" [w_adv=3]   (4 parallel, each call hard-capped at 118 s wall; timeout => TIMEOUT record)
B=$1; SL=$2; LL=$3; W=${4:-3}
cd "$(dirname "$0")"; mkdir -p hunts
for l in $LL; do for s in $SL; do echo "$l $s"; done; done | xargs -P 4 -L 1 bash -c \
 'f=hunts/w'$W'_${0}_s${1}_B'$B'.json; timeout 118 python3 hunt.py $0 $1 '$B' '$W' > $f 2>/dev/null; rc=$?; if [ $rc -ne 0 ]; then echo "{\"lemma\":\"$0\",\"w_adv\":'$W',\"s\":$1,\"B\":'$B',\"result\":\"TIMEOUT\",\"cap_s\":118}" > $f; fi'

#!/bin/bash
# usage: rcubes.sh W FIX G NCUBES PAR TIMEOUT TAG : $PROG W FIX G cube=K for all K
PROG=${PROG:-resid_sat.py}; W=$1; FIX=$2; G=$3; NC=$4; PAR=$5; T=$6; TAG=$7
seq 0 $((NC-1)) | xargs -P $PAR -I{} sh -c "timeout $T python3 $PROG $W '$FIX' $G cube={} | tail -1 > rc_${TAG}_${G}_{}.log; grep -q 'G=' rc_${TAG}_${G}_{}.log || echo 'G=$G cube={} TIMEOUT ${T}s' > rc_${TAG}_${G}_{}.log"
for k in $(seq 0 $((NC-1))); do echo "cube=$k $(cat rc_${TAG}_${G}_$k.log)"; done > rc_${TAG}_${G}.log

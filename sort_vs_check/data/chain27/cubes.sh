#!/bin/bash
# usage: cubes.sh G NCUBES PAR TIMEOUT : run five_sat.py G qr cube=K for all K, PAR at a time
G=$1; NC=$2; PAR=$3; T=$4
seq 0 $((NC-1)) | xargs -P $PAR -I{} sh -c "timeout $T python3 five_sat.py $G qr cube={} | head -1 > cube_${G}_{}.log; [ -s cube_${G}_{}.log ] || echo 'G=$G cube={} TIMEOUT ${T}s' > cube_${G}_{}.log"
cat cube_${G}_*.log > five_${G}_cubes.log

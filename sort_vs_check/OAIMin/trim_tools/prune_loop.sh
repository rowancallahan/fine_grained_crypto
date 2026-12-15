#!/bin/bash
export PATH=$HOME/.elan/bin:$PATH
T=/tmp/claude-0/s/601994350410/scratchpad/trim
cd /home/user/fine_grained_crypto/sort_vs_check
touch $T/noprune_mods.txt
for i in $(seq 1 40); do
  python3 $T/trim.py final > $T/trim.out
  python3 $T/drv.py 3 > $T/drv.out 2>&1
  echo "round $i: $(tail -1 $T/drv.out)" >> $T/prune.log
  fails=$(grep '^FAIL' $T/drv.out | awk '{print $2}')
  [ -z "$fails" ] && break
  added=0
  for f in $fails; do
    m="OAI.${f#OAIMin.}"
    if ! grep -qx "$m" $T/noprune_mods.txt; then echo "$m" >> $T/noprune_mods.txt; added=1; echo "  noprune $m" >> $T/prune.log; fi
  done
  [ $added = 0 ] && { echo "STUCK" >> $T/prune.log; break; }
done
echo PRUNE_DONE >> $T/prune.log

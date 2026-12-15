#!/bin/bash
T=/tmp/claude-0/s/601994350410/scratchpad/trim
cd $T
for i in $(seq 1 ${1:-30}); do
  python3 fix.py > fix.out
  nd=$(head -1 fix.out | awk '{print $3}')
  echo "iter $i: $(head -1 fix.out) | $(tail -1 fix.out)" >> auto.log
  if [ "$nd" = "0" ]; then break; fi
  ./iter.sh | tail -1 >> auto.log
done
echo AUTO_DONE >> auto.log

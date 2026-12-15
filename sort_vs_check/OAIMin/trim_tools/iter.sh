#!/bin/bash
export PATH=$HOME/.elan/bin:$PATH
cd /home/user/fine_grained_crypto/sort_vs_check
T=/tmp/claude-0/s/601994350410/scratchpad/trim
python3 $T/trim.py | head -2
python3 $T/drv.py 3 > $T/drv.out 2>&1; tail -1 $T/drv.out

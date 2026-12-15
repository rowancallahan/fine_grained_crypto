#!/bin/bash
# usage: sat_batch.sh OUTFILE "NAME w s" ...  runs each job (2-minute cap each, 4 in parallel); appends 'NAME w s RESULT' (SAT/UNSAT/TIMEOUT) to OUTFILE
out=$1; shift
printf '%s\n' "$@" | xargs -P 4 -I{} bash -c 'r=$(timeout 120 python3 problems.py {} 2>&1 | tail -1 | cut -c1-120); case "$r" in *UNSAT*) v=UNSAT;; *SAT*) v=SAT;; *) v=TIMEOUT;; esac; echo "{} $v" >> '"$out"

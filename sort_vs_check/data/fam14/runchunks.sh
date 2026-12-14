#!/bin/bash
# usage: runchunks.sh n w B splitdepth numchunks   -> logs/n_w_B.log (one line per chunk: chunk, RESULT incl. time)
n=$1;w=$2;B=$3;d=$4;N=$5
out=logs/${n}x${w}_B${B}_d${d}.log; : > $out
seq 0 $((N-1)) | xargs -P 4 -I{} sh -c "./fam $n $w $B $d {} \$(({}+1)) 2>/dev/null | sed 's/^/chunk {} /' >> $out"
echo done $out

#!/bin/bash
# append each finished rc_sort32_<G>_K.log result to STATUS.md and push (until the cube run ends)
cd "$(dirname "$0")"; G=$1; seen=""
while true; do
  for f in rc_sort32_${G}_*.log; do
    [ -s "$f" ] || continue; case " $seen " in *" $f "*) continue;; esac
    seen="$seen $f"; echo "- $(date -u +%H:%M) SORT(3,2) G=$G ${f#rc_sort32_${G}_}: $(cat $f)" >> STATUS.md
    (cd ../.. && git add data/chain27 && git commit -qm "STATUS: SORT(3,2) G=$G cube result" -m "Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>" -m "Claude-Session: https://claude.ai/code/session_01MfKuVb5iTfY8zx7SUQM8D7" && git push -q origin lead/machine-motif) >/dev/null 2>&1
  done
  pgrep -f "rcubes.sh 2" >/dev/null || break
  sleep 60
done

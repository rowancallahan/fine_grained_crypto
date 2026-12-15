import sys, json
from prune import prune
from semantic import run
import tempfile, os
for p in sys.argv[1:]:
    c = json.load(open(p))
    for seed in (0, 1, 2):
        q, k = prune(c, seed)
        fn = f"/tmp/claude-0/s/778134310358/scratchpad/pr/_{os.path.basename(p)}_{seed}.json"
        json.dump(q, open(fn, 'w'))
        n, w, N, rows = run(fn)
        s = ' '.join(f"k{kk}:{v:0{w}b} {r['kill']}/{r['kdce']}/{r['kgr']}" for (kk, v), r in rows.items())
        print(f"{os.path.basename(p)} seed{seed} N0={N} [2w={2*w}] ord/dce/greedy: {s}", flush=True)

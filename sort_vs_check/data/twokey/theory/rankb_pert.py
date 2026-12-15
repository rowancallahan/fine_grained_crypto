"""rankb_pert: per-prefix-length t membership of G01_t / G10_t (n=2) in span(S), over stored (2,w) sorters."""
import sys, os, collections
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import rankb_test as T, phi_run as R
cnt = collections.defaultdict(lambda: [0, 0])
for name, d in R.fams(12):
    try: r = T.run(name, d)
    except Exception: continue
    if r is None or r[0] != 2: continue
    n, w, res = r
    for k, (s, o) in res.items():
        if k[0] == 'G': cnt[(w, int(k.split('_')[1]))][0] += 1; cnt[(w, int(k.split('_')[1]))][1] += s
for k in sorted(cnt): print('w=%d t=%d' % k, 'in span(S): %d/%d' % (cnt[k][1], cnt[k][0]))

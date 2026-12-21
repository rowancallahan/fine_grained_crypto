# summarise isolation report: per width, (level class, isolated) -> loss histogram; counterexamples to "not isolated => loss >= 6" at non-top levels
import re, sys, collections
for f in sys.argv[1:]:
    w = int(re.search(r'iso_w(\d)', f).group(1)); H = collections.defaultdict(collections.Counter); bad = []; cur = None
    for l in open(f):
        if l.startswith('circuit'): cur = l.split()[1] + ' ' + l.split()[2]; continue
        m = re.match(r'\s+tie \((\d+),(\d)\) loss=(\d+) isolated=(\w+)', l)
        if not m: continue
        j, c, loss, iso = int(m.group(1)), m.group(2), int(m.group(3)), m.group(4) == 'true'
        cls = 'top' if j == 0 else ('lvl1' if j == 1 else ('bottom' if j == w - 1 else 'interior-deep'))
        H[(cls, iso)][loss] += 1
        if j > 0 and not iso and loss <= 5: bad.append((cur, j, c, loss))
    print(f.split('/')[-1])
    for k in sorted(H): print('   %-14s isolated=%-5s losses %s' % (k[0], k[1], dict(sorted(H[k].items()))))
    print('   non-top, not isolated, loss<=5:', len(bad), bad[:4])

# summarise deep-tie reader report (grow deep)
import re, sys, collections
for f in sys.argv[1:]:
    ties = 0; allr3 = []; six = collections.Counter(); shapes = collections.Counter(); lossd = collections.Counter()
    for l in open(f):
        m = re.match(r'\s+tie \((\d+),(\d)\) loss=(\d+) allR3=(\w+) readers=(\[.*\]) extra=(\[.*\])$', l)
        if not m: continue
        ties += 1; loss = int(m.group(3)); lossd[loss] += 1
        rd = re.findall(r'\((\d+), \((\d), ([^)]*)\)\)', m.group(5))
        nonout = [r for r in rd if r[1] != '0']
        shapes[tuple(sorted(r[1] for r in nonout))] += 1
        ex = re.findall(r'(C-const|C-masked|other)', m.group(6))
        if m.group(4) == 'True': allr3.append(loss)
        if loss >= 6:
            if ex: six[tuple(sorted(set(ex)))] += 1
            elif len(nonout) >= 3: six['third reader'] += 1
            else: six['swap/other S4 kinds'] += 1
    print(f.split('/')[-1], 'deep ties', ties, 'losses', dict(sorted(lossd.items())), '| all-R3 ties', len(allr3), 'losses', collections.Counter(allr3))
    print('   non-output reader shapes (1=both,2=AND,3=XOR):', shapes.most_common(6))
    print('   source of 6th+ at loss>=6 ties:', six.most_common())

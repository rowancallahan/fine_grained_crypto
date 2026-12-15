"""assemble nand_study.md from nand/*.json"""
import json, glob, os
D = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'nand')
AX = ('bit', 'key', 'layer')


def load(pat):
    return {os.path.basename(f): json.load(open(f)) for f in sorted(glob.glob(os.path.join(D, pat)))}


def best_checker_sizes():
    cs = {}
    for f, d in load('kill_*.json').items():
        n, w = d['n'], d['w']
        cs[n, w] = min(r['size'] for r in d['checkers'])
    for f, d in load('checker_*_*_*.json').items():
        if 'size' in d and 'n' in d:
            k = (d['n'], d['w']); cs[k] = min(cs.get(k, 10 ** 9), d['size'])
    return cs


def main():
    kills = {(d['n'], d['w']): d for d in load('kill_*.json').values()}
    cs = best_checker_sizes()
    L = []
    L.append('# NAND study: checker tightening, kill measures of NAND sorters, XOR masking\n')
    L.append('All numbers are constructions / search data (upper bounds, or exhaustive-SAT minima where stated), not proofs. '
             'Circuits verified exhaustively (n*w <= 16). Code: nand_tools.py, nand_checker.py, nand_study.py, nand_pair.py, nand_full.py; data in nand/.\n')
    L.append('## Summary (10 lines)\n')
    L.append("""1. Pair [a<=b] exact NAND minima: 2, 7, 12 for w=1,2,3 (all smaller sizes UNSAT); 5w-3 construction verified to w=5 (w=4,5 no lower proof); slope exactly 5/bit (carry step 5 and 2-bit block 10 are exact minima).
2. No cross-pair sharing at block level: 2 pairs x 1 bit with shared middle key is exactly 10 = 5+5; the only saving found is in the AND chain.
3. Full checker: exact w=1: 5, 8, 11 for n=3,4,5 (=3n-4 = (n-1)*2+(n-2)). Plain chain+AND tree costs (n-1)(5w-3)+2(n-2); a SAT-found 3-key tail (11 gates for two MSB steps + their AND) gives (3,w)=10w-5; annealing: (4,2)=23, (5,2)=30 (one below (n-1)(5w-3)+(n-2)=31).
4. Best nw-coefficients: large w: 5 per input bit (5nw-5w-2n+1 total); large n: about 5w-2 per key (5-2/w per bit) by data, 5w-1.5 per key by explicit grouped-tail construction.
5. Sorters (NAND) shrink a lot under window resynthesis (e.g. (3,2) 57->38, (4,2) 95->66, (4,3) 155->128, (4,4) 215->195, vs side_matrix 54/90/155/215), so earlier NAND sorter upper bounds were loose.
6. Kill of every sorter found, best-choice (max over fixings), semantic: ratio to the checker's per-unit cost (key: checker(n,w)-checker(n-1,w); layer: checker(n,w)-checker(n,w-1); bit: layer unit / n) is > 1 on all three axes for every (n,w) tested: key >= 2.0 (n>=3), layer >= 2.2 (n>=3), bit >= 3.0 (n>=3); (2,w) >= 1.6.
7. So yes, in this data the sorter loses strictly more than the checker pays on each axis; the margin grows with w on the key axis (ratio 2.0 at w=1 to 3.3-4.1 at w=3,4) and is ~3.5 for single bits (kill 12-16 vs ~4 per bit).
8. Caveat: kill-minimising annealing barely moved the best-choice kill (kill stays tied to size; mostly size reduction), so the adversary search is weak; numbers are constructions, not proofs.
9. XOR masking in NAND: semantic kill is blind to it (the unmasked wire merges with the original; unchanged). Structural (plain) kill: random masking raises it; greedy masking lowers the best-choice key plain kill only for w>=3 (e.g. (3,4): 71 -> 50 with +16 gates, kill/size 0.645 -> 0.397; (3,3) 53 -> 46 with +32), at 8 NAND overhead per mask; no effect at w<=2 or on the bit axis.
10. Masking therefore defeats the plain NAND gate-elimination count at best partially and only by dilution (overhead 8 per mask), not the function-level (semantic) count.
""")
    L.append('## 1. NAND checker (priority task)\n')
    L.append('### 1a. Single pair [a <= b], exact NAND minima (SAT, all smaller sizes UNSAT)\n')
    L.append('| w | 1 | 2 | 3 | 4 | 5 |\n|---|---|---|---|---|---|\n| exact / best known | 2 | 7 | 12 | 17 (construction; SAT timeout, no lower proof) | 22 (construction) |\n| 5w-3 | 2 | 7 | 12 | 17 | 22 |\n')
    L.append('Slope exactly 5 per bit: carry step r\' = maj(!a,b,r) has exact NAND minimum 5 (both carry polarities), a 2-bit block has exact minimum 10 '
             '(8,9 UNSAT), and 2 pairs x 1 bit sharing the middle key (5 inputs, 2 outputs) has exact minimum 10 for the four polarity combinations that are SAT up to 10 (no cross-pair sharing at block level). '
             'Construction (nand_checker.pair_nand): nb = NAND(b0,b0); r = NAND(a0,nb) (LSB), then per bit g3=NAND(a,r), g4=NAND(a,g3), g5=NAND(r,g3), g6=NAND(b,g4), r\'=NAND(g5,g6).\n')
    L.append('### 1b. Full checker\n')
    L.append('Exact (SAT): w=1: n=3: 5, n=4: 8, n=5: 11 (= 3n-4 = (n-1)*2 + (n-2)). (3,2): >= 13 (12 UNSAT); 13, 14 unresolved (solver too slow).\n')
    L.append('Best known (NAND gates), constructions in nand/checker_*.json (gate g = wire N+g = NAND(a,b); inputs p = i*w+j, j=0 MSB):\n')
    L.append('| (n,w) | plain chain (n-1)(5w-3)+2(n-2) | + 3-key tail (nand_checker.tail_checker) | best (annealed) | (n-1)(5w-3)+(n-2) |\n|---|---|---|---|---|')
    import nand_checker as NC
    for (n, w) in [(3, 2), (3, 3), (3, 4), (4, 2), (4, 3), (5, 2)]:
        ch = (n - 1) * (5 * w - 3) + 2 * (n - 2)
        tl = NC.tail_checker(n, w).size
        best = cs.get((n, w), tl)
        a = os.path.join(D, f'checker_anneal_{n}_{w}.json')
        if os.path.exists(a): best = min(best, json.load(open(a))['size'])
        L.append(f'| ({n},{w}) | {ch} | {tl} | {best} | {(n-1)*(5*w-3)+(n-2)} |')
    L.append('')
    L.append('The 3-key tail (nand_checker.TAIL, 11 gates for the two MSB carry steps of pairs (k,k+1),(k+1,k+2) together with their AND, SAT-minimal, vs 12 separately) gives (3,w) = 10w-5.\n')
    L.append('Coefficients (multiplied out): chain+tail construction n*w-coefficient: 5nw - 5w - 2n + 1 for the best data (n<=4), i.e. 5 per input bit for large w and (5w-2)/w = 5 - 2/w per input bit for large n; with grouped tails for large n only 5w - 1.5 per key proven by construction.\n')
    # kill tables
    L.append('## 2. Kill of NAND sorters (best-choice = max over choices of the fixing)\n')
    L.append('Definitions: see nand_tools.py docstring. sem = semantic kill (distinct functions, no complement merging, closure from the non-constant outputs); plain = gates removed by NAND constant propagation with inverter cancellation + dead code (no hashing/merging). '
             'Circuits per (n,w): best-size baseline families (batcher/insertion x tie/shared/mux/andmin, box22, bucket, counting) mapped to NAND and cleaned, then annealed (window resynthesis with random forced gates, slack 0) for size, then for each axis minimising the best-choice sem kill with size capped at the annealed size (tight) or 1.25x (loose). '
             'Row: min over all found sorters of best-choice kill (with its circuit size); checker marginal = best known checker size difference.\n')
    L.append('| (n,w) | sorter size base -> best | axis | min best-choice sem kill (size) | min best-choice plain kill | checker unit cost | ratio sem/unit |\n|---|---|---|---|---|---|---|')
    for (n, w), d in sorted(kills.items()):
        so = d['sorters']
        base = d['sort_base_best'][1]
        best = min(r['size'] for r in so)
        for ax in AX:
            msem = min(so, key=lambda r: r['kill'][ax]['sem'][0])
            mpl = min(so, key=lambda r: r['kill'][ax]['plain'][0])
            if ax == 'key': unit = cs.get((n, w), 0) - (cs.get((n - 1, w), 0) if n > 2 else 0); un = 'checker(n,w)-checker(n-1,w)'
            elif ax == 'layer': unit = cs.get((n, w), 0) - (cs.get((n, w - 1), 0) if w > 1 else 0); un = 'checker(n,w)-checker(n,w-1)'
            else:
                unit = (cs.get((n, w), 0) - (cs.get((n, w - 1), 0) if w > 1 else 0)) / n; un = 'layer unit / n'
            ratio = msem['kill'][ax]['sem'][0] / unit if unit else float('nan')
            L.append(f'| ({n},{w}) | {base} -> {best} | {ax} | {msem["kill"][ax]["sem"][0]} ({msem["size"]}, {msem["name"]}) | {mpl["kill"][ax]["plain"][0]} ({mpl["size"]}) | {unit:.1f} [{un}] | {ratio:.1f} |')
    L.append('')
    # masks
    masks = {(d['n'], d['w']): d for d in load('mask_*.json').values()}
    if masks:
        L.append('## 3. XOR masking in NAND\n')
        L.append('Base = annealed-size sorter. mask_circuit: pick wire v and an earlier wire m, v -> (v xor m) xor m (two 4-NAND XORs = 8 gates of overhead per mask), consumers use the unmasked wire. '
                 'greedy = best of 25 random candidates per mask minimising the sum of the three best-choice PLAIN kills; random = a single random choice. '
                 'NOTE: semantic kill is blind to this masking by construction (the unmasked wire has the same function as v and is merged with it, the mask gadget is never in the closure), so sem kill is unchanged; the structural (plain) kill is the meaningful column.\n')
        L.append('| (n,w) | k | mode | size (+overhead) | plain best-choice bit/key/layer | base plain | max-axis plain kill per size (key) | base | delta key kill per overhead gate |\n|---|---|---|---|---|---|---|---|---|')
        for (n, w), d in sorted(masks.items()):
            bp = d.get('base_plain', {})
            for r in d['rows']:
                p = r['plain']
                dk = (p['key'] - bp.get('key', 0)) / r['overhead'] if r['overhead'] else 0
                L.append(f"| ({n},{w}) | {r['k']} | {r['mode']} | {r['size']} (+{r['overhead']}) | {p['bit']}/{p['key']}/{p['layer']} | {bp.get('bit')}/{bp.get('key')}/{bp.get('layer')} | "
                         f"{p['key']/r['size']:.3f} | {bp.get('key', 0)/d['base_size']:.3f} | {dk:+.2f} |")
        L.append('')
    open(os.path.join(os.path.dirname(D), 'nand_study.md'), 'w').write('\n'.join(L) + '\n')


if __name__ == '__main__':
    main()

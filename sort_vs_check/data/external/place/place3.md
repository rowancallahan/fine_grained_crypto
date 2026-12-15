# PLACE(3,w) > 8w-5 by gate elimination: what is provable (goal b)

**Plain summary**
1. Verdict: NOT proved. The pure-routing reduction is valid and clean (below), and it gives PLACE(3,w) >= ROUTE slice costs, but the per-slice cost it reaches is only >= 9 (data), and slices are not shown to add.
2. Provable now: PLACE(3,1)=4 > 3; PLACE(3,2) >= 10 (new, exact UNSAT at 9 for E1,E2,E3; checker 11, so still 1 BELOW the checker); PLACE(3,w) >= 9 for w >= 3. Needed: >= 8w-4 (12 at w=2, 20 at w=3, 8w-4 in general). Shortfall at w=2: 2; at w=3: 11; asymptotically the proved bound is constant, shortfall 8w-13.
3. If slices added (direct sum) with cost 9 each, the argument gives 9(w-2)+c, which beats 8w-5 only for w >= 14-c (so not for small w, and not at all if only the data-gate marginal cost 8 is used: slope ties the checker).
4. Weakest step: the direct sum over bit-slices (gates may mix slices, and advice-only gates are shared). Second weakest: the marginal slice cost with shared control is only shown >= 8 (SAT, free controls), which is exactly the checker slope.

Labels: **proved** = exact SAT/UNSAT or explicit verified circuit; **data**; **argued**; **fails**.

## A. The reduction (proved, simple)
Use E1 advice (rank of key i in 2 bits). Substitute the two top bits of key i by the two advice wires of rank(i) (a literal substitution, so a PLACE circuit stays a circuit of no larger size). The promise holds (ranks distinct, top bits = rank, so the order is fixed by the top bits and stability is automatic), the low w-2 bits of every key are free, and in the restricted function the top 2 output bits are constants and every other output bit is x^(j)_{pi^-1(r)}: pure routing of the free data bits by the advice. So for w >= 2: PLACE_E1(3,w) >= R(3, w-2) := cost of (w-2)-slice routing, three keys, advice = pi (6 valid patterns), shared by all slices. This restricted function is identical to promise-free ROUTE: the promise costs nothing, a promise-respecting slice IS ROUTE(3). (E2/E3 differ from E1 by an advice-only conversion, an additive constant independent of w, `place.md` item 4.) Fixing the advice to one pi instead makes every output a wire (fails, as in PLACE.md section 4); fixing the advice to a subset S of perms keeps a routing problem with a smaller cost.

## B. Exact data (scripts `place3.py`, `p32.py`; logs `logs/q_*.log`, `logs/p32_tight.log`)
| item | result | status |
|---|---|---|
| PLACE(3,2), E1 / E2 / E3 | UNSAT at 9 (maplechrono 24 s / 110 s / 66 s; glucose4 also 93 s for E1), so >= 10; s=10 times out (cadical, maplechrono, glucose4). Upper 22 (12w-2). Checker 11. | proved lower bound >= 10 (was 9) |
| ROUTE(3) 1 slice, E1 (= promise-respecting slice) | UNSAT 8, so >= 9; s=9 times out (cadical, maplechrono); upper 12 | proved >= 9 |
| ROUTE restricted to 4 perms {012,102,021,120} | exactly 9 (SAT) | proved |
| ROUTE restricted to the 3 perms {012,102,021} | exactly 8 (SAT, 4 s) | proved |
| ROUTE restricted to the 3 cyclic perms {012,120,201} | UNSAT 8, so >= 9 | proved >= 9 |
| 1 slice, all E2/E3 control wires + 6 perm indicators supplied free | UNSAT 7 (cadical), s=8 times out | proved >= 8 |
| n=2 slices m=1,2: ROUTE(2,m), E1 | 4, 8 exactly (no sharing gain at m=2) | proved |
| n=2, m=3 | UNSAT 9, s=10 times out (expected 12) | proved >= 10 |
| n=3, m=2 | not resolved (s=10,12 time out) | none |
Note: ROUTE with 3 perms {012,102,021} costs 8 and the full set costs >= 9, and PLACE.md's per-slice 9 is thus not driven by the full symmetric group alone: the cyclic subgroup already forces 9. Any kill-a-slice argument that restricts the advice to a smaller perm set therefore loses at most 1 gate per slice relative to 9.

## C. Provable pieces and shortfalls (need >= 8w-4 for a strict separation)
| piece | bound | needed | shortfall |
|---|---|---|---|
| trivial (outputs depend on advice) | 3w | 8w-4 | 5w-4 |
| w=1 exact | 4 | 5 (8w-4=4; strict sep needs > 3) | none: 4 > 3 proved |
| w=2 exact SAT | >= 10 | 12 | 2 |
| w>=3: single-slice route inside PLACE (A + UNSAT 8) | >= 9 | 8w-4 | 8w-13 |
| conditional on direct sum, slice cost 9 (A) | 9(w-2)+c | 8w-4 | 0 iff w >= 14-c; (w-2) top slices free in A is where the 14 comes from |
| conditional on direct sum, marginal data cost 8 (free controls) | 8(w-2)+A_adv | 8w-4 | 12-A_adv, A_adv = advice-only gates (<= 6 plausible), i.e. slope ties, not exceeds |
Where the 14 comes from: the substitution spends the 2 top bits of each key on the advice, so only w-2 slices are charged and those two slices of real PLACE are not charged at all (exact value PLACE(3,2) >= 10 shows they cost something, but nothing is proved to add on top).

## D. The attempted gate-elimination argument and where it fails
- Per data bit (argued): a data bit x must reach all 3 outputs under different advice; SAT gives 9/3 = 3 gates per data bit for the slice (promise or not). A gate-elimination proof would need: setting any data bit to a constant eliminates >= 2.67 gates on average in some branch. The classical measure gives only 2 per data bit (multiplexer-like; fan-out 1 into a XOR-type gate kills 1 gate and leaves a routing function with one constant data bit), i.e. slope 2*3 = 6 < 8. The 3n-type XOR-aware measure (Demenkov-Kulikov) would give 3 per data bit = 9w, which exceeds 8w-5, but it needs the function class to stay non-constant under affine substitutions of data bits; for fixed advice the outputs are linear (variables), so the disperser property fails and the argument needs the advice to stay free through the whole elimination. I have not carried this through. **argued, not proved**.
- Direct sum (fails as stated): to add slices one needs a lemma "fixing the 3 data bits of one slice to 0 removes >= t gates for every circuit". Gates may be shared between slices (XOR of the same bit of different slices, a control gate depending on advice only, a gate mixing two slices' data), and the data does not exclude sharing: SAT n=2 m=2 gives exactly 2x, but m=3 and all n=3 m>=2 cases are out of SAT reach. A cleaner bound: size >= A + |union of data-touching gates| where A is the advice-only part. Per slice the marginal data-touching cost is >= 8 only (free controls), so even a rigorous direct sum would give slope 8 = checker slope, not above it. To exceed 8 one must also charge the advice-only gates, whose count is not bounded below by anything proved (the 3 comparison bits c12,c13,c23 are 3 free inputs in E3, 0 gates).
- Fix advice + consistent top bits (the other restriction asked for): fixing advice is useless (outputs are wires); fixing the top-bit patterns while leaving advice varying forces them to be literals of the advice, which is exactly A.
- Per-slice cost with the promise = ROUTE(3) = 9..12, so "what is the promise-respecting slice cost" has the answer >= 9, upper 12; exact value unknown (s=9 SAT/UNSAT undecided within 2 min).

## E. Conclusion
PLACE(3,w) > 8w-5 is not obtained. The honest chain: PLACE(3,w) >= 9 (w >= 3) and >= 10 (w=2) proved; the route to a linear bound needs (i) a direct-sum lemma (not available; weakest step) and (ii) a per-slice charge strictly above 8, which data supports only for the total slice cost (9) and not for the data-touching part (8). Exact new data: PLACE(3,2) >= 10 for all three encodings.

## Files
`place3.py` (m-slice routing with perm subsets, optional free controls, solver via env SV), `p32.py` (PLACE(3,w) with alternate solvers), `logs/q_*.log`, `logs/p32_tight.log`. No Lean file: nothing here is a Lean-worthy proved statement beyond exact SAT.

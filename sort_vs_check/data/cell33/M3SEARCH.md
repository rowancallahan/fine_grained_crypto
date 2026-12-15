# M3SEARCH: is there a 3-key sorter family with max single-top kill M = 3?

Scripts (all in data/cell33): `m3lib.py` (bigint truth tables, N/kills/IsSort/SL, own code), `m3_verify.py` (cross-check vs `h3check_impl2.py`:
N, all six kills, IsSort, SL agree), `m3_extend.py` / `m3_extend2.py` (build M=3), `m3_hyp.py` (thin-lemma hypotheses via `h3check_impl2.analyse`, c=0 and
the dual circuit for c=1), `m3_struct.py` (which classes die), `m3_sa.py` + `m3_run_sa.sh` (annealing). Data: `m3/` (52 M=3 families as json,
`hyp_ext.out`, `hyp_multi.out`, `struct_isoadv.out`, `sa_runs.out`, `seeds.txt`). Search data, not a proof. An outside M=3 example (data/astra on main) was NOT run;
its trick is the same as ours (below), and ours is verified by independent code.

## (1) Answer: M = 3 exists, trivially, for LARGE families
Kill monotonicity: adding a class f to S changes kill_j by `+1 - eps_j` (f new nontrivial class; eps_j = 1 iff its image under fixing j is a NEW nontrivial class), so by 0 or 1.
Start from isoadv_3_3 (pruned: 770 live gates, N = 761, all six kills 2). Live pad: for a gate o reading wire a and any earlier wire p, insert g = a xor p and
h = g xor p (table of a) before o and let o read h. S' = S + {a xor p}; no other table changes; SL valid, outputs untouched, so still an exact sorter.
`m3_extend.py`: 286931 distinct new classes a xor p; **4053 of them have some eps_j = 0** (=> M becomes exactly 3). 40 built and fully verified
(IsSort on 512 inputs, SL, kills by `m3lib` and by `h3check_impl2`): e.g. `m3/ext_3_3_0.json` N = 762, 772 gates (771 after dedup of the pad
in the other implementation), kills (0,c),(1,c),(2,c) = 2,2 / 3,3 / 2,2. `m3_extend2.py`: 12 more with 1-6 pads: kills like [3,2,2,2,2,2], [2,2,2,2,2,3], N 764-767. All saved.
Sorter families with M = 3 therefore exist at 3x3 (N 762..767). At 3x2: isoadv build fails (ISO_ADV.md), no M<=3 family found.

Minimum M found (annealing `m3_sa.py`, function-preserving moves alt/pad/dedup, 30 s per seed, all 119 stored 3-key sorters of 3x2 / 3x3 as seeds, all outputs re-verified sorters):
* 3x2 (39 seeds): best M = 6 (ls_3_2_s2 N=31 kills 6,6,5,5,6,6); the N=27 circuits stay at 8 (stored: 7).  No M <= 5.
* 3x3 (80 seeds): isoadv M = 2; every other seed ends at M >= 7 (stored best 6). No new M <= 3 family not derived from isoadv.
No SAT was run (a 3x2 family with all six kills <= 3 needs >= ~100 gates with masked wires; the plain tops-reading argument in (3) suggests it fails there, but unproved).

## (2) Thin-lemma hypotheses on the M=3 families (52 families, `hyp_ext.out`, `hyp_multi.out`; c=0 and dual c=1)
At every top with kill 3 (both orders (a,b)): admissible (g,t) = 2, |KSet| = 3, Masked = TRUE (hypotheses hold), **TwoKill = TRUE in all 200 instances (isolated = 0)**,
k1 = 4, conclusion kill N(S2) - N(S2|a:=0|b:=0) = **10 >= 5** everywhere; ThinMaskedAdapt satisfied. So the corrected statement holds on all this data.
Reason it cannot fail on this route: all these S contain the isoadv family, conclusion kill is monotone in S, and isoadv itself has conclusion >= 10; so NO superset of isoadv
(any number of added gates) can give conclusion < 5. A counterexample would need an M = 3 family that does not contain an M = 2 isoadv-type family.
N S = 762..767 versus 8*3 - 4 = 20: these are not small.

## Small families: the case is VACUOUS at bits = 3 (and 2)  (reply to coordinator)
Lean widths: `SmallP w S` = NoKill4 /\ 1 <= w /\ N S < 8(w+2) - 4, with w+2 = bits per key (Cell33ThinFix.lean:57). Minimum N of 3-key sorter families:
* 2 bits: proved `SortFamBound 3 2 12` (`sortFamBound_general`, 2nw+n-3 = 12; fam14 search-checked 13). Bound 8*2-4 = 12; w >= 1 excludes it anyway. Smallest stored N = 27.
* 3 bits: **proved** `sortFamBound_three_three : SortFamBound 3 3 20` (Cell33Theta.lean:167), bound 8*3-4 = 20. So N >= 20, never < 20: no small family; smallest stored N = 50.
* 4 bits: bound 28, proved only 24 (general 2nw+n-3), so a small window 24 <= N < 28 is NOT excluded; from 4 bits on the small case is non-vacuous (and the chain needs it).
Hence ThinMaskedSmall is only content at bits >= 4 (3x4: 12 variables), outside what this task could enumerate. The rewrite/pad trick applies to any sorter with an XOR gate (any gate o(a,.)),
but only ADDS a class, so it can never lower M: from a small sorter (M >= 6 here, N 27..53) it gives M >= 6, not 3. The trick is not what makes M small; the masks of isoadv do.

## (3) Why isoadv has kills exactly 2 (`struct_isoadv.out`)
Under top_i := c exactly two classes die, nothing merges:
 (i) the global min output (3-var AND-type, gate 714) for c = 0 / the max output (gate 762) for c = 1 (trivial image);
 (ii) one 2-variable gate reading x_i, e.g. gates 0, 2, 4 = x_i xor (low bit): trivial under both c.
Every sorter must read each top x_i by some gate op(x_i, m); with m an atom the image is a literal/const (trivial, dies for both c), and with m a nonatomic member the image is a
literal of m (merges with m, dies as well). So kill >= 1 per top for the min/max output plus >= 1 reading gate: floor 2 = 1 + (number of direct readers of x_i). isoadv makes
each top read by exactly one gate, whose other input is a mask XOR of LOW bits, so everything else (masked wires) stays a non-constant distinct class.
Hence M = 2 is the floor for this construction and "M = 3" is exactly one extra dying class (one extra reader or merge), which the pad provides.
Verdict: "M = 3 impossible" is false (large families); evidence supports "M = 3 => thin hypotheses are fine (TwoKill, conclusion 10)" for isoadv-descended families, open for others.

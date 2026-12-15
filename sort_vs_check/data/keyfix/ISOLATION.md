# ISOLATION fixing iota_{k,0} / iota_{k,1}  (numerics + analysis)

Scripts (this dir): `isolation.py` (kill, kill'_dce, greedy per fixing), `isolation_all.py` -> `isolation_out.txt`,
`isolation_summary.py` -> `isolation_summary_out.txt`, `iso_paul.py` / `iso_paul_all.py` -> `iso_paul_out.txt` (ordinary kill with
Paul substitution of key k's low bits), `nat.py` (natural insertion network, makes `nat_n_w.json`, used for w=4).
iota_{k,0}: top(k):=0, top(others):=1.  iota_{k,1}: top(k):=1, top(others):=0.  n variables fixed; key k's low w-1 bits stay free.
Residual target = (n-1)-key (w-1)-bit sorter of the other keys' low bits (key k's low bits are not an input of it; rank-0/rank-(n-1) low outputs become atoms).
kill = N(S) - N(S|iota) (ordinary, up to complement); kill'_dce = N(S) - M_dce, M_dce = classes in the backward cone (first derivation) of the residual sorter outputs.
All families re-verified (SL valid, sorter outputs are wires) by `verify_sl.checks`. Blockzero masked sorters (`blockzero/sorter_4_3_1`, `layermenu/bzfam/sorter_3_3_*`) converted
(wire map in `isolation.load`); `blockzero/fam_*`/`check.py` families are threshold families (no sorter outputs), not convertible. Wire-checked: 84 families.

## (1) Numbers  (`isolation_summary_out.txt`; per cell: min over families of max over (k,side) = what the prover gets with the best iota)
| cell | #fam | 4w-2 | 4w+4n-10 | min_fam max kill (family) | min_fam max kill'_dce | min_fam min_{k,s} kill | min_fam min kill'_dce |
|---|---|---|---|---|---|---|---|
| (2,3) | 4 | 10 | 10 | 12 (plain_2_3) | 18 | 12 | 18 |
| (2,4) | 1 | 14 | 14 | 15 (nat_2_4) | 25 | 15 | 25 |
| (3,2) | 20 | 6 | 10 | 23 (adv_sem_3_2_best) | 24 | 21 | 22 |
| (3,3) | 62 | 10 | 14 | 32 (ls_3_3_s2) | 42 (adv_sem_3_3_best) | 27 (hunt cap30_s110) | 42 |
| (3,4) | 1 | 14 | 18 | 41 (nat_3_4) | 57 | 37 | 57 |
| (4,2) | 9 | 6 | 14 | 36 (adv_sem_4_2_best) | 38 | 36 | 38 |
| (4,3) | 5 | 10 | 18 | 45 (ls_4_3_s1) | 57 | 29 (blockzero sorter_4_3_1) | 57 |
Findings.
* Every (k,side) of every n>=3 family has ordinary kill >= 2.0x the literature target 4w+4n-10 and >= 3.5x 4w-2 (worst single fixing: 27 at (3,3) vs 14; 29 at (4,3) vs 18). No averaging over keys needed.
* No masked family caps iota. The families whose key-fixing kill is capped at 2w (two_*, adv_*: ordinary 4-8 at (3,2)) have iota kill 273-651, kill'_dce 291-742; blockzero/thin hunt
  families (ordinary key kill 2n..) have iota kill 27-154, kill'_dce 194-774. kill'_dce >= kill everywhere; semantic accounting adds nothing on natural families, a lot on masked ones.
* n=2 is the tight cell (kill 12 vs 10, 15 vs 14; natural slope in w is 3, below 4, so ordinary kill at n=2 will cross below 4w-2 near w=6); there the residual is a 1-key sorter (M_dce=0) so kill'_dce = N(2,w) and the statement is just B(2,w) >= 4w-2, i.e. the base case, not a new fact.
* w=4 natural: (2,4) 15/25, (3,4) 41/57 (kill/kill'_dce) vs 14, 18.  Only natural nets exist at w=4 (adversaries stop at w=3); extrapolation to w ~ 1000 is NOT supported by data.
* Important decomposition (`iso_paul_out.txt`): iota with key k's low bits then set to 0 (iota o L:=0) is exactly "key k := 0^w, then top bits of the other n-1 keys := 1". Its ordinary kill is
  already >= kill'_dce on essentially all families (e.g. two_3_2_42: ordinary key kill 4 = 2w, composite 432; bzfam 3_3: 60 -> 403). The big number on capping families is
  the SECOND step (top layer := 1 on the (n-1)-key image), not the key step. Best Paul substitution (h in constants, literals, wires structurally not reachable from key k's low bits) adds only 0-14 over h=0.
  Min over families of max over (k,s) of the best-h composite kill: (3,2) 24, (3,3) 42, (4,2) 38, (4,3) 59, (3,4) 57 (4w+4n-10: 10,14,14,18,18).

## (2) Which rigorous lemmas apply
Facts used: SortFamBound(n,w,B) quantifies over SL families containing a sorter; `sl_key_zero`: N(S) >= N(S|key k:=0) + 2w (Lean, KeyZero.lean).
* **iota as an embedding.** iota o L:=c is an atom embedding (key k := const, others' tops := const, remaining (n-1)(w-1) variables free), so S|iota' is SL and contains the (n-1,w-1) sorter:
  the same device as `embK` / `embc_atom`. Rigorous: kill(iota o L:=0) = [key-zero kill >= 2w] + [layer kill of the (n-1)-key image S1 under tops:=1]. Hence
  **IsolationStep follows from key_zero + WidthStep(n-1,c) with (a,b,K) = (2, .., ..)**, e.g. with TS-A style c = 2(n-1)+1: B + 2w + 2n - 1, i.e. (2,2,1). Nothing with a > 2 is obtained this way,
  because the layer part of the composite is a constant (per bit) in the width, while the data's big kills on masked families (400+) are layer kills that are NOT bounded below by any proved constant > c.
* **reader_drop / touch lemma.** Applies to the n fixed top variables: each top variable has a reader class that dies or becomes trivial; the n top outputs (thresholds thr_1..thr_n)
  become constants 0,1,...,1 and the w-1 low outputs of rank 0 become atoms (trivial): X has n + (w-1) classes dying (compare the key step: X = w extreme outputs). Readers of key k's LOW bits
  are not forced to die by iota (that is the semantic part: they become junk, counted only in kill'). If the low bits are substituted by constants, reader_drop on each low bit gives the
  usual <= 1 reader per bit with the touch-lemma ceiling (<= w readers per key): a total of at most 2w, the same as sl_key_zero. No gain.
* **Lemma O (lemmaO).** Its hypothesis is two-sided: the output g_i equals c on Q_c for BOTH c. Under iota the cubes are two points iota_{k,0}, iota_{k,1}. Only the n-2 middle thresholds thr_j (2<=j<=n-1)
  separate them (=1 on iota_{k,0}, =0 on iota_{k,1}); thr_n = 0 on both and thr_1 = 1 on both (absorbing, nothing forced). For a middle threshold realised by an AND-type gate, the rare value is attained
  on exactly one side, so both inputs are constant on that side (the one-sided consequence of lemmaO; the adversary picks the side per gate by polarity). So per fixing only about (n-2)/2 outputs
  are forced (n=3: one, the median); P_c is O(n), TS-A delivers b*n only. For n=3,4 almost nothing beyond X u R. Note TS-A's uniform patterns force all n outputs, iota forces n-2 outputs on a chosen side.
* **Lemma OUT (R1 of SEM_STRATEGIES).** kill'(iota_{k,c}) >= d_c(iota) := N - min|C|, C closed subfamily of S containing the n-1 residual rank outputs (ranks 1..n-1 for c=0, low bits only).
  k-independent; equals the private cone of {rank-0 output, all n top outputs}. Natural nets: ~w+n. Masked: 11..176 and growing. Not >= 4w provable (DICH unchanged).
* **Paul / irrelevance (new lever, rigorous).** x := h for any x in key k's low bits and any wire h structurally not reachable from key k's low bits keeps SL and keeps the sorter. Data: this adds only 0-14, and
  on natural nets it is no better than constants. What it cannot do: turn the layer part into >= 2w+4n-10 by a lemma, because per-variable Paul gives >= 2 (reader + successor, Paul 1977), which is again 2w.
* **Dichotomy that the data supports and that would prove IsolationStep (4,.,.):** for every S, kill_key(S) + kill_layer(S1) >= 4w+4n-10 with S1 = S|key k=0, whenever key kill is at its cap 2w, the layer kill is
  >= 2w+4n-10. Unproved; masked adversaries have layer kill 400+ at w <= 3 only.

## (3) The invariant and what a, b, K must be
State (Lean text, NOT compiled/committed to Lean files):
```
def IsolationStep (a b K : ℕ) : Prop :=
  ∀ n w B : ℕ, 2 ≤ n → 1 ≤ w → SortFamBound n w B → SortFamBound (n+1) (w+1) (B + a*(w+1) + b*(n+1) - K)
```
Natural-number subtraction is harmless (lower bound only gets weaker where truncated). Proof obligation: for S containing the (n+1,w+1) sorter, the atom embedding (key k:=0^{w+1}, others' tops:=1, low bits free)
gives S' containing the n-key w-bit sorter with N(S) >= N(S') + a(w+1) + b(n+1) - K (for some k, or choice of side). Needs a "sorter with tops fixed (0,1,..,1)" lemma analogous to `embc_atom`/`isWire_sort2_embc`
(n-key generalisation, not in the repo yet).
Arithmetic. checker(n,w) = (n-1)(4w-3)+(n-2); checker(n,w) - checker(n-1,w-1) = 4w+4n-10 exactly. So with D(n,w) = B(n,w) - checker(n,w) and a base B(2,v):
  D(n,w) = D(2, w-n+2) + sum_{i=0}^{n-3} [ (a-4)(w-i) + (b-4)(n-i) - (K-10) ].
* (a,b,K)=(4,4,10): D(n,w) = D(2,w-n+2) = 3 with base 4v, = w-n+2 with the (conditional) two-key base 5v-3 (`TwoKeyFive`): strict separation for all w >= n (checked numerically for 6 (n,w) pairs).
* a = 4 exactly, any b >= 0, any K: with base 5v-3, D(n,w) = (w-n+2) - O(n^2 (4-b) + n K), positive for w >~ n K + n^2 (e.g. (4,0,40): w >= 44 at n=3, 91 at n=4, 319 at n=8). So only the SLOPE 4 per peel matters; b and K are free for large w.
* a < 4 (in particular the rigorous a = 2, also a = 3): D(n,w) ~ -(4-a)(n-2) w -> -infinity for every n >= 3, any b,K. NO separation. (a=2: slope (2n+1) vs 4(n-1).)
* a > 4: base 4v suffices and any b,K, large w.
Width loss: n-2 peels cost n-2 bits of width: the chain ends at (2, w-n+2); separation needs w >= n + w0 (fine for fixed n, w large; useless for n ~ w, which the paper does not need).
Composition with the width step: they are alternative, not additive, sufficient conditions on the slope s_n = lim B(n,w)/w. Width: s_n >= c_n with c_n >= 4(n-1) needed. Isolation: s_n >= s_{n-1} + a, with s_2 >= 5 (two keys),
so s_n >= 5 + a(n-2) > 4(n-1) iff a >= 4 (a=4 gives margin 1 per unit w). A mixed route is possible (peel to n0 by iota with a, then width step at n0) but it needs the same slope information.
Where this leaves the project: IsolationStep(a=4) is a "key step with slope 4 on the cone", the same open key-step slope, but with two advantages: (i) the requirement is a=4 per peel, not 4(n-1) per bit (the width step must pay for all n-1 keys at once),
(ii) b, K arbitrary. Data: min over all stored families of max-kill/(4w+4n-10) is 2.3x at (3,2), 2.3x at (3,3), 2.6x at (4,2), 2.5x at (4,3), 2.3x at (3,4). What is rigorous today: a = 2 (+ layer constant). What is missing:
a layer-step lemma that grows like 2w on the capped-key families (equivalently a proof that kill_key >= 4w-2 or kill_layer(S1) >= 2w+4n-10).

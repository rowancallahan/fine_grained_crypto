# Adversary "deciding positions p != q" for 3-key B2 sorters: verdict and failure analysis

1. The claim as stated fails: the family D(p,q) is empty for q > p, and for q < p the residual under D(p,q) is pure ROUTING; every comparison gate is dead, so "forced = the comparisons at p and q" is false.
2. D(p,q) is an affine subspace, realised by substituting literals of free variables; size is monotone under this (proved, and already covered by `triv_cmp`/`contr_drop` in `TwoKey.lean`/`TwoKeyAM0.lean`). Identification is not a constant restriction and kills far fewer gates than constants.
3. The forced sets do not add. They are nested (alive(D(p,q)) is essentially inside alive(D(1,0))), so the usable bound is the maximum over (p,q), attained at (p,q)=(1,0) up to roles, never a sum. Measured overlap Sigma/union = 4x (N50), 6.7x (ripple w=4).
4. What survives is one inequality: size(S) >= dead(D) + C(R_D), with R_D the routing function, C(R_D) = r3 (w-p-1) + r2 (p-q-1) + 2. SAT: r2 = 4, r3 >= 8 (single slice, even with all selector functions free), r3 <= 9. So the idea reduces to (A) an amortised routing bound of rate >= 8, and (B) a constant-size dead count under an identification restriction. Neither is proved.
5. Weakest step: (B)+(A) jointly, i.e. the masking obstruction. A masked wire x xor rho survives identification, so dead(D) can be 0 on masked circuits, and routing gates can be masked and unmasked across slices (no direct-sum theorem). This is the same obstruction as `ThinMaskedOpen3`/`L8Rest`; the idea does not circumvent it. Verdict: not a proof of StrictSeparation 3 w.

Scripts and data: `adversary_pq/` (adv.py, run1.py, run2.py: restriction and alive/observable counts; slice.py, swap.py: exact SAT synthesis of the routing slices). Paths below relative to `sort_vs_check/`.

---

## 0. Setting

Keys a,b,c in {0,1}^w, bit 0 most significant (repo encoding, `Defs.lean`). B2 sorter S of three keys, size = gate count. Facts used: checker 8w-5 (`CompareProps.lean`, `exists_checker_B2`), proved sorter bound N(3,w) >= 7w-1 (`widthStep_three_seven`, `Cell33Theta*.lean`; per layer 7, target 8 = `WidthStep 3 8`, open: `ThinMaskedOpen3`, `L8Rest`). `StrictSeparation 3 w` needs sorter >= 8w-4. Note `NoShare3Open`/`CmpLowerOpen` in `CompareProps.lean` are a different route (3 comparisons, no sharing); nothing here uses them.

## 1. The family

**Step 1 (family as stated; PROVED, and the statement is false for q > p).**
Suppose a,b agree above p and differ at p, and c agrees with a and with b above q and differs from them at q. If q > p then c agrees with a and b at position p, but a_p != b_p. Contradiction, so D(p,q) is empty for q > p. Reason: three binary strings form a trie; the first branching (position q) splits the keys 1+2 and the second (position p) splits the pair, so q < p always. The case q = p cannot occur either (a binary split of three keys leaves a pair agreeing at that position).
The correct family is indexed by (p,q) with 0 <= q < p <= w-1, plus p = infinity (the pair is equal), and by a ROLE rho = (loner L, ordered pair (x,y)); a role is needed because the sorter is not symmetric: 3 loners x 2 orders = 6 roles.

    D(p,q,rho):  y_i = x_i (i < p),  y_p = not x_p,  z_i = x_i (i < q),  z_q = not x_q     (z = the loner)

Free variables: all of x, y_{>p}, z_{>q}: 3w - p - q - 2 of them (for p = infinity, y := x entirely: 2w - q - 1 free variables).

**Step 2 (D is not a coordinate subcube, but is realised by literal substitution; PROVED).**
D is the affine subspace {y_i + x_i = 0 (i<p), y_p + x_p = 1, z_i + x_i = 0 (i<q), z_q + x_q = 1}. It is the image of the substitution e that sends every non-free variable to a literal of a free one. It is a subcube only after a further sub-restriction by constants, and that kills exactly what we need: with all prefix bits constant the selectors are constants and the residual is a bare permutation, 0 gates (`technique_map.md` Transfers (a)). So the selectors x_q, x_p must stay free, and identification at positions q and p is unavoidable.

**Step 3 (size is monotone under identification; PROVED).** Substituting a literal of another input for an input never increases the gate count (apply e to every gate; gates with constant/atom image are deleted, equal images merged). In the repo's currency: `TwoKey.lean` `precomp`, `norm_cmp_norm`, `cmp_congr`, `triv_cmp (he : forall p, Atom (fun y => e y p))` already take an e whose coordinates are atoms (a variable or its complement, or a constant), and `TwoKeyAM0.contr_drop` (l.127) says that for a substitution e, a member that is contractible under e (one input constant, or both inputs equal up to complement under e) has image constant or equal to an earlier wire, so N(S|e) + |K| <= N S. The identification b_i := a_i makes the XOR gate x_i xor y_i contractible. So (1) of the brief answers YES: B2 gate elimination handles identification, but only for gates whose two inputs both become the same atom; a gate reading b_i and some unrelated wire is merely renamed, NOT killed (contrast with constants, which kill every reader of a fixed variable: `TwoKeyCore.readers_drop`).

## 2. The residual function (item (2) of the brief)

**Step 4 (the restricted sorter is routing; PROVED, and checked).**
Under D(p,q,rho) with loner z and pair (x,y): [z < pair] = [z_q = 0] = x_q (the selector s1 is the literal x_q), and [y < x] = x_p (s2 = x_p). Let m,M be min and max of the pair. The sorted outputs are

* bits i < q: all three outputs equal x_i (wires, 0 gates);
* bit q: (0, x_q, 1) (constants and a literal, 0 gates);
* bits q < i < p: the pair shares x_i, the loner has free z_i: outputs (s1 ? z_i : x_i, x_i, s1 ? x_i : z_i), a conditional swap of (x_i,z_i) by s1;
* bit p: the pair contributes (0,1), the loner has free z_p: outputs (s1 & z_p, not s1, s1 | z_p), 2 gates;
* bits i > p: full 3-way routing of (x_i,y_i,z_i) by (s1,s2): out0 = s1 ? z : m, out1 = s1 ? m : M, out2 = s1 ? M : z, with (m,M) = s2 ? (y,x) : (x,y).

Numerical check (`adversary_pq/run2.py`): for the Lean-extracted 3-key sorter N50 (w=3, `data/twokey/newupper/circ_3_3_N50_s4.json`) and 3 designs I built (ripple = LSB-first comparator chain, prefix = MSB-first equality chain, three compare-exchanges (a,b),(a,c),(b,c); verified sorters at w=2,3), for EVERY (p,q) and ALL 6 roles the restricted circuit sorts the restricted keys (so the residual is the function above). The Step 1 emptiness claim is trivial; the role count was checked by enumeration.

Consequence: **under D the comparator is gone.** The selectors are atoms; a gate computing "c < pair" has function x_q or its complement. So the residual "does not compute comparisons at p and q"; what is forced alive is the mux/routing layer plus whatever selector fan-out is needed, and the dead set contains the comparison logic on the prefix. The brief's claim that D(p,q) forces comparison gates is FALSE; the comparison cost has to be charged on the dead side (Step 7).

**Step 5 (complexity of the residual; exact for one slice, UNPROVED for w slices).**
Write C(R) for the minimum B2 circuit size (equal to the minimum number of classes of a straight-line family containing the outputs, so lower bounds for C(R) are lower bounds for the class count). Exact synthesis by SAT (`adversary_pq/slice.py`, `swap.py`, CaDiCaL; UNSAT = no circuit of that size):

| piece | inputs | exact / bounds |
|---|---|---|
| 2-way swap slice (bits q<i<p), r2 | x,z,s1 | exactly 4 (swap2: sizes 0..3 UNSAT, 4 SAT) |
| 3-way slice (bits i>p), selectors raw literals s1,s2, r3(raw) | x,y,z,s1,s2 | >= 8 (sizes <= 7 UNSAT) |
| 3-way slice, all 14 selector functions of (s1,s2) given FREE as inputs, r3(free) | x,y,z + 14 wires | >= 8 (sizes <= 7 UNSAT), <= 9 (size 9 SAT; size 8 not decided, solver still running at commit time) |
| bit p piece | z_p,s1 | exactly 2 |

r3(free) is the amortised per-slice rate if only O(1) selector-only gates are shared. So the heuristic complexity is C(R_D) ~ r3 (w-p-1) + 4 (p-q-1) + 2 with 8 <= r3 <= 9, maximised at (p,q) = (1,0): about r3 (w-2) + 2. (Upper bound: the explicit routing circuit has 4+9 = 13 gates per slice with raw selectors; SAT finds 9 with free selector functions.) At w = 3, (p,q) = (1,0): C(R) >= 8 (the raw slice alone; the 2 gates of bit p are expected to add, giving about 10, but I did not prove they cannot be shared); compare 8w-4 = 20.
For w slices the claim C >= r3 (w - p - 1) is a DIRECT-SUM statement. Circuit size has no direct-sum theorem in general; a gate may combine data bits from several slices (e.g. x_i xor x_j masks). **Status: plausible, UNPROVED.** It is also not weaker than the open problem it is meant to solve: 8 gates per slice of 3 input bits is 8/3 = 2.67 per input, above the 2-per-input rate that single-variable gate elimination yields (the proved 6w, and the proved 7 per layer needed a 3-input-layer case analysis), within the literature's ~3.1 n barrier but not reached by `Cell33Theta`-type arguments for the masked cases.

## 3. How the bounds combine (item (3) of the brief: overlap)

**Step 6 (basic inequality; PROVED).** Let K(D) be the set of gates of S that are constant, atoms, or duplicates (up to complement) of an earlier wire under D ("dead"), and A(D) the rest. Then A(D) computes (a circuit for) R_D, so |A(D)| >= C(R_D), and |S| = |K(D)| + |A(D)| >= |K(D)| + C(R_D).

**Step 7 (the claimed sum over (p,q); FALSE).** The sets A(D(p,q)) for different (p,q) are not disjoint, and their union is controlled by the single maximal D:
* Structural reason. The routing gates for slice i belong to A(D(p,q)) for every pair (p,q) with p,q < i, roughly i^2/2 families, the same gates each time. The selector fan-out chain feeding them is shared by all. For the comparison side, in the prefix design the equality chain of a comparator whose inputs are two RAW input keys is constant 1 up to the splitting position and constant 0 after it, hence DEAD for every (p,q), not forced; only comparators of already-routed keys keep live (but unobservable or literal-valued) gates.
* Measured (alive = non-constant, non-literal restricted function, gates of the circuit; `adversary_pq/run2.py`), per circuit: sum over (p,q) of max-over-roles alive, versus the union over all (p,q,roles):

| circuit | size | sum_(p,q) max alive | union | ratio |
|---|---|---|---|---|
| N50 (w=3) | 50 | 158 | 39 | 4.1 |
| ripple w=3 | 57 | 169 | 43 | 3.9 |
| ripple w=4 | 78 | 427 | 64 | 6.7 |
| prefix w=4 | 93 | 329 | 62 | 5.3 |

 In N50 and the ripple designs every alive set lies inside the union of the (1,0) role-sets (`alive sets not inside ... : []`): the (1,0) family already dominates, union = max single (N50, ripple; prefix design nearly so). In the prefix design some sets from (2,*),(3,*) escape the (1,0) union, by a few gates (w=3: union 40 vs best single 38; w=4: 62 vs 58).
* Also the alive counts are NOT lower bounds on anything: in N50 under D(1,0) 29-39 of 50 gates are alive (36 observable), while C(R_D) is about 10 at w=3. Most alive gates are useless: the second and third comparators compare routed keys, whose result is a literal after restriction but whose low-order chain is still computed (unobservable or masked by a constant selector). Any proof must use the minimum complexity C(R_D), not the alive count of the unknown circuit.

So the honest bound from the family is  |S| >= max over (p,q,rho) of [ dead(D(p,q,rho)) + C(R_D) ]  with no additivity across D. The maximum of C is at (1,0).

**Step 8 (arithmetic: what would suffice; PROVED as arithmetic).** Take D = D(1,0) and w >= 3. Then |S| >= dead + r3 (w-2) + 2.
* if the routing rate were r3 = 9 (no sharing beyond constants): 9(w-2)+2 = 9w-16 >= 8w-4 iff w >= 12, with dead = 0;
* if r3 = 8: need dead >= 8w-4 - 8(w-2) - 2 = 10, a constant;
* if r3 = 7: need dead >= w + 8, growing with w; not obtainable from a constant-size dead count.
The SAT results say a single slice has rate 8 (<= 9 achieved), so the plausible target is "amortised routing rate 8 plus dead(D(1,0)) >= 10". Combine with the proved layer step: first fix q' top layers by constants (7 per layer, `widthStep_three_seven`, adaptive c is harmless since the residual is again a family containing a sorter), then apply D(1,0) to the remaining w' >= 2 layers: |S| >= 7 (w - w') + dead + 8 (w' - 2) + 2; choosing w' = w is best since 8 > 7.

## 4. The weakest point

Two steps carry the entire weight and neither follows from the repo's proved tools.

**(B) dead(D(1,0)) >= 10 (a constant) under an IDENTIFICATION restriction. Weakest.** Under constants, every reader of a fixed variable dies (`readers_drop`), and the proved 7 per layer comes from this plus a case analysis whose open residue is exactly the masked case (`ThinMaskedOpen3`, `L8Rest`; `TwoKey.lean` header: "a masking gate x xor rho(rest) can serve as the first non-symmetric gate"). Under b_0 := a_0, c_0 := not a_0 the masked reader b_0 xor rho becomes a_0 xor rho, still a live non-literal gate; only gates reading two of the identified wires die. Heuristically (plausible, not constructed), a circuit that masks input bits with functions of other inputs and unmasks later could make dead(D) small on the top layers; I have no explicit circuit, only that the proof tools give nothing. So (B) is strictly harder than the constant-restriction step it would replace; the identification buys the selector (hence the routing structure) but costs the kills. On the sorters in this repo (not masked) dead is 11-21 of 50 (N50, w=3), so numerics give no hint of trouble; they cannot, since pools contain no masked circuits.

**(A) the multi-slice routing rate 8 (direct sum).** Needs a gate-elimination proof for the function G_w = (3-way routing of w slices by two selector variables) at 8 per slice. Setting data bits constant kills readers only in a pure-mux circuit; masked/xor-combined data wires across slices (pairs x_i xor x_j feeding two slices) are the obstruction. It is a self-contained, much cleaner open problem than the sorter (selectors are inputs, not computed; no comparator interaction), and it is falsifiable numerically (does an amortised circuit beat 8 per slice at w = 2,3?). I did not test w >= 2 exact synthesis (24 outputs at w=2 is beyond the SAT encoding here).

Not weak (checked): Steps 1-4, 6, 8; identification monotonicity (item (1)); the formula for the residual function (item (2)).

## 5. Item (3): an explicit sorter where the forced sets overlap

The ripple and prefix designs above (`adversary_pq/adv.py: build(w, 'ripple'|'prefix')`), three compare-exchanges, are such sorters; the table in Step 7 gives the overlap (union is 15-25% of the sum). The structural cause: the routing slice for bit i is a single set of ~9-13 gates, a member of A(D(p,q)) for all q < p < i, and the selector wires s1 = [c<pair], s2 = [a>b] are single gates fanned out to every slice. A prefix-equality chain e_k (shared by all comparisons at positions > k) is, as computed, dead rather than forced, so no sorter needs to pay for it separately per (p,q).

## 6. What to do with the idea

1. Discard the sum-over-(p,q) formulation; the family gives a MAX, with D(1,0) optimal.
2. The salvageable content is the pair (A),(B). Investigate (A) first as a standalone circuit-complexity question (routing function of three w-bit keys by two selector bits: single-slice value is in [8,9] (SAT above); try w=2 with symmetry breaking, and a gate-elimination proof of rate 8).
3. For (B) the right object is not "dead gates under identification" but the existing class-count `drop_set` with e = identification at the top layer plus the constants elsewhere; the open masked case is the same open case as `WidthStep 3 8`. A proof of (B) without handling masking would also give WidthStep 3 8 for the masked configuration, which is the current open frontier.

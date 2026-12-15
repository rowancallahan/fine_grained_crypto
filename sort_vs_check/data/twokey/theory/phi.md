# Phi on the layer axis: numerics, soundness, what is provable   (scripts `phi_*.py` in this directory)

Source of the definition: `data/ideas/counting.md` (M7).  Phi(S) = |Out| + rank_GF2(span(1, inputs, non-output classes)) - 1 - m, Out = non-trivial classes of the n*w sorter
outputs, classes = truth tables up to complement, m = number of free input variables.  Everything below was recomputed independently
(`phi_lib.py`: own evaluator on sub-cubes, bit-packed GF(2) elimination; it does not use `kf`/`Fam`).  Z(j,c) = layer j (bit j of all n keys) := c.  The image family
is the SAME circuit evaluated on the sub-cube; Out' = classes of the outputs of the other layers (= residual sorter(n,w-1) outputs, since all keys share bit j);
the n layer-j outputs are the constant c.  Circuits tested: 273 sorter circuits (natural xor/mux/prefix n=2-4, w<=4; rank sorters; Gray/chain/layer-masked builds
and the n=2 reader gadget; all 165 minimal (2,2); machine best-known n=2-7; the new 7w-4 sorters (2,3..6), (3,3)=50, (3,4)=72; blockzero; cell33/hunt capping
families and keystep adv_compose/sa from origin/lead/k8-column; keyfix/twokey adv_*; layermenu best*).  `phi_run.py` (table), `phi_summary.py`, `phi_peel.py`,
`phi_mask.py`, `phi_tsa.py`, `phi_nat.py`.

## 1. Numerics

Per-layer drop D(j,c) = Phi(S) - Phi(S|Z(j,c)).  "best c" = max over c.  Target 5n-6 per layer (checker: 4(n-1)).

| n | 5n-6 | min over (family,layer) of best-c drop | where | min over families of (max over layers of best-c drop) | #families with some layer < 5n-6 |
|---|---|---|---|---|---|
| 2 | 4 | **3** | machine (2,3),(2,4), new 7w-4 sorters (2,3..6): layer 0 (and last layer of N17, N38) | 4 (natural xor, tight) | 6 of 197 |
| 3 | 9 | **6** | new (3,3)=50 layer 2 (layer drops 8,9,6); (3,4)=72: 8,9,10,7; machine (3,3),(3,4) layer 0: 8 | 9 (natural xor, tight) | 5 of 50 |
| 4 | 14 | **13** | machine (4,3)=90 layer 0 (13,14,14) | 14 (natural xor, tight) | 1 of 22 |
| 5,6,7 | 19,24,29 | 21, 34, 40 | machine (5,3),(6,2),(7,2) (only w=2,3 available; w=2 images are 1-bit, large drop) | 23, 34, 40 | 0 |

* c does not matter: the two sides gave the same drop in all non-masked circuits (min over any c equals min over best c).
* Verdict: the per-layer drop is **not >= 5n-6 at every layer** (extreme layers of annealed/best circuits lose 1-3).  It IS >= 5n-6 at the **best layer** in every
  family tested (n=2..7), with equality exactly at the natural comparator-network circuits (4, 9, 14).  Masked/capping families (blockzero, adv_*, cell33 hunt,
  keystep): drops 46-385, never small.  Gray-chain/chain/layer masks and the reader gadget: Phi and drops equal the unmasked ones (gadget: bigger).
* Phi <= N: holds in all 273 (0 violations).
* XOR-mask invariance (`phi_mask.py`, 3 seeds, 11 circuits, masks u=(g^m)^m with m an XOR of 1-3 input bits): masking NON-output wires: dPhi = 0 always while N grows by 8-50.
  Masking OUTPUT wires: dPhi in {0,+1} per masked output (the new class g^m is outside the span when g is an output) - never negative.  So "invariant under XOR masks" is true for
  non-output wires; for output wires it is only "never decreases" (Phi is monotone in the class set).  Harmless for lower bounds.
* Formula (5n-6)w-1: exact on machine best circuits (2,2),(2,3),(2,4),(3,2),(3,3),(3,4),(4,2),(4,3) (7,11,15,17,26,35,27,41).  **Not a lower bound**: new (2,3)=17 has Phi=10,
  (2,6)=38 has 22 (formula 11, 23); new (3,3)=50 has **23** (26), (3,4)=72 has 33 (35); three minimal (2,2) circuits have Phi=6 (7); keystep sa_3_2_b 16 (17); (5,2): 36 (37); natural
  circuits are above it (nat_xor Phi = w(n+2C), C = 1,3,5 comparators).  Peeling the N=50 circuit (`phi_peel.py`) gives images that are families for sorter(3,2) with Phi=14 (N=30), for
  sorter(3,1) with Phi=6.  Hence Phi_min(3,2) <= 14 < 17, Phi_min(3,3) <= 23, Phi_min(2,3) <= 10: **ΦBound n w ((5n-6)w-1) is FALSE** already at (2,3) and (3,3).
  What the data still allow: slope 5n-6 with a constant: n=3: 14, 23, 33(w=4) = 9w-4 (resp. 9w-3); n=2: 4w-2 at w=3,6.

## 2. Soundness on the layer axis (PROVED)

Setting: S a finite set of functions on {0,1}^V (V = nw) containing the sorter outputs O (|O| = nw distinct non-trivial classes, n >= 2), S_no = non-trivial non-output classes,
U = span(1, x_1..x_V, S_no), Rno(S) = dim U - 1 - V, Phi(S) = nw + Rno(S).  Fix layer j := c (a set F of n variables).  Let pi be the restriction map (linear):
pi(x_v) = c*1 for v in F, pi(x_v) = x_v otherwise; S' = pi(S) restricted to the sub-cube.

1. Phi <= N and Phi monotone: Phi(S) = nw + rank(S_no mod inputs) <= nw + |S_no| = N(S); adding functions to S (same O) cannot lower Phi.  So ΦBound ⇒ SortFamBound.
2. Image is a family for sorter(n,w-1): for j' != j the output bit j' of the i-th smallest key is a function of the other bits only (all keys share bit j, the order is
   lexicographic on the remaining bits), the n layer-j outputs are the constant c.  So O' = {pi(o) : o in O, layer(o) != j} = the residual sorter outputs, n(w-1) distinct non-trivial classes.
3. Non-output classes of S' are contained in pi(S_no) (a class of S' that is pi of an output of S is either constant (layer j) or in O'; a pi(g) that lands in O' or is trivial is *not* a
   non-output of S').  Hence U'_no := span(1, free inputs, nonout(S')) is contained in U' := pi(U) = span(1, free inputs, pi(S_no)).
4. ker(pi|U) contains the n elements x_v - c*1 (v in F), independent.  Put rl := dim ker - n >= 0.  Then dim U' = dim U - n - rl, and
   Rno(S') = dim U'_no - 1 - (V-n) <= dim U' - 1 - V + n = dim U - 1 - V - rl = Rno(S) - rl.
5. Therefore **Phi(S') <= n(w-1) + Rno(S) - rl = Phi(S) - n - rl**, in particular Phi(S') <= Phi(S) - n.  Equality iff dim U'_no = dim U' (no dimension is lost by deleting the
   trivial/merged-into-output classes).  The quotient by span(inputs,1) is NOT a problem: the n fixed inputs are exactly the n kernel elements that are subtracted (that is where the
   "n" and the exactness come from); restriction cannot increase the rank part.  CHECKED: in all 273 circuits x all (j,c): drop >= n + rl, min slack 0 (equality attained
   in most families; slack >= 2 only for the w=2 circuits with n=5,6,7).
6. Induction: S' contains sorter(n,w-1), so Phi(S') >= Phi_min(n,w-1) and Phi_min(n,w) >= Phi_min(n,w-1) + n + min_S max_{j,c} rl(S;j,c).  The prover may choose (j,c) per family.
   The target is the OPEN lemma K_layer: every family for sort(n,w) has some (j,c) with rl >= 4n-6-K.  Data: min over families of max_{j,c} (drop - n) = 4n-6 (tight at natural nets).
   Note the base must be Phi_min(n,w0), not the best-known circuit values: Phi_min(3,2) <= 14, Phi_min(3,1) <= 5 (6-gate circuit), Phi_min(2,2) <= 6.

## 3. What is provable / the gap

Natural circuit, one comparator at one layer: shared XOR t = a^b; compare u = a^gt (XOR), v = u&t (AND), gt' = v^gt (XOR); move p = gt&t (AND), min = a^p, max = b^p (XOR).
Only the 2 ANDs (v,p) carry rank (XOR gates are in the span of their inputs; the mux style has 4 AND/OR per bit but rank 3 per bit).  Output classes: the n final min/max XORs per layer.
`phi_nat.py`: nat_xor has rank_no = #AND classes = 2wC exactly, Phi = w(n+2C); Z(j,c) kills both ANDs of every comparator at layer j: rl = 2C = 2,6,10, drop n+2C = 4,9,14 = 5n-6 for n=2,3,4.
So 5n-6 = n + 2(2n-3) is the numerology C_opt(n) = 2n-3 = 1,3,5; for n=5 networks give n+2*9 = 23 > 19 and the best circuits (5,2): 36 (18 per layer) beat networks.

TS-A set at layer 0 (`phi_tsa.py`; R = readers of top literals, X = top outputs, P_c = Lemma-O inputs; |R u X u P_c| = 4..17, kill >= 2n+1 as proved there):
* It is **not linearly independent mod inputs**.  T = (R u P_c) minus all output classes has |T| = 2,6,14,11,12,.. but rank(T mod span(1,inputs)) = 1,3,7,7,8: XOR-type readers t^e and
  mux members lie in the span of their inputs (rank 0).  rank(T) is not even a lower bound for the kernel: machine (2,3) has rank(T) = 2 but rl = 1; N17 (2,3): 1 vs 1.
* The AND-type part T_and has rank 0-6 (n=2: 0-2; n=3: 1-6; n=4: 3-4) and rank(T_and) <= rl in all 17 rows checked (data only, no proof: dependence of dying AND members on other members).
* Hence TS-A does not give a Phi-drop >= 2n+1.  The drop is n (outputs) + rl, and a class-kill count converts to rank loss only on AND-type independent members.  Per-layer "drop >= 2n+1" is false:
  new (3,3)=50 layer 2 drop 6 < 7; n=2 machine drops 3 < 5.  Provable today: drop >= n (+ rl >= 0), i.e. Phi_min(n,w) >= Phi_min(n,w-1) + n.
* For 5n-6 one needs rl >= 4n-6 per layer: about 2n-3 independent AND-type non-output members dying per layer, i.e. the SECOND-order deaths (members reading a dying member:
  p = gt&t reads the dying carry gt in deeper comparators; SL2/SL3 cascade; twosided.md: first-order deaths give <= 3n class-kills of which only the AND-type independent ones count).  Missing: (i) a lemma that the
  dying set contains k independent AND-type members (rank, not count; XOR gates must be excluded), (ii) a cascade lower bound linear in n with slope 4 per key (4n-6 rank), which is the multiplicative-complexity
  statement of counting.md lemma K in layer form; (iii) the constant K_n (the slope is only conjecturally 5n-6; best-known circuits are not Phi-optimal families).

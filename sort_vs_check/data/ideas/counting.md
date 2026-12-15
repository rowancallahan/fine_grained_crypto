# Counting what wires must know (2026-12-15, idea note; data only, nothing here is Lean)

Scripts and raw outputs: `/tmp/claude-0/s/060627261387/scratchpad/count/` (`meas.py`, `ext.py`, `mask.py`, `c1.py`, `fdead.py`,
`dprof.py`, `xdeg.py`, `phi.py`, `mcnet.py`, `mach.py`, `chk_drop.py`, `netcharge.py`, `check_all.py`). They import `data/keyfix/kf.py`
read-only. Circuits: `data/keyfix/*.json` (natural, `plain_*`, `nat_*`, masked `adv_*`, `two_*`, `gen_*`, `opt_2_2`), `data/layermenu/best_*.json`,
`data/machine/circuits/sort_n_w.json` (best known sizes: (2,2) 9, (2,3) 18, (3,2) 27, (3,3) 54, (4,2) 45, (4,3) 90, ...), plus my own
3-key 1-bit AND/OR network (`net_3_1`, 6 gates) and comparator networks (`mcnet.py`).
Status words: PROVED (short proof given), CHECKED (brute force on the stated circuits only), SKETCH, OPEN.

## 0. Verdict in six lines

* Information / cut / subfunction counts (candidates a, b, c) are rigorous and they DO see masking (the capped key has 50-130 "foreign" wires against an
  information need of 3-6), but they bound the number of gates that depend on a key, not the number that disappear. They are capped at about one gate per
  bit of information, i.e. coefficient about 1, and information about W is shared with the residual sorter. No drop lemma, no a > 2.
* The support-charge scheme (b) is circular as a proof device; on natural networks its worst key gets only 4.2w-4.7w (n = 3), so it cannot certify a > 4.5 even there.
* GF(2)-span rank loss is capped at 4w on small natural nets for two concrete reasons (section 4.5), one of which is fixable.
* **New, and the only measure below that has all three properties (i)-(iii) with a PROVED drop lemma:**
  `Phi(S) = |outputs| + rank(span(1, inputs, NON-output wires)) - 1 - nw`. It satisfies `Phi <= N`, it is invariant under XOR masks, and
  `Phi(S) - Phi(S|rho) >= w + rl_noout(rho)`. On every best-known circuit with n = 2, 3, 4 and w = 2, 3: `Phi = (5n-6)w - 1` exactly, and the best single key fixing
  drops `Phi` by exactly `5w` (n >= 3). If the rank-loss of non-output wires is >= 4w - K for some fixing (lemma K, OPEN, an MC-type statement), then `N >= 5nw - O(n K + w)`,
  i.e. KeyStepLin with a = 5 and ratio 5/4 over the checker.
* Why strategy f stopped at 4w: it counted a dependent output wire (min = a xor t) as 0, although it is a gate. Counting outputs as gates and ranking only the rest gives +w per key.
* Not proved: lemma K. I do not claim any bound beyond what the repo already has.

## 1. Definitions

Notation: circuit S over B2 computing sort(n,w), V = nw inputs, key k has bit set `bits(k)`. Wires are classes up to complement; N(S) = number of non-trivial gate classes.
`rho = (key k := c^w)`, c in {0,1}; S|rho is an SL family containing the (n-1)-key sorter (as in `sl_key_zero`).

* **M1 (cut count).** `A_k` = gates syntactically depending on key k (syntactic key support contains k). `B_k` = other gates. `F_k` = set of syntactically k-independent wires
  (inputs included) read by a gate of `A_k`. `H_k = log2 C(2^w + n - 2, n - 1)` = log2 of the number of multisets of n-1 w-bit values.
* **M2 (subfunction counts).** For a wire g and key k, `F_k(g)` = number of distinct functions of x_k (up to complement) that g induces as the other keys range over all assignments;
  `T_k` = number of distinct such functions pooled over all wires; `Sigma_k = sum_g log2 F_k(g)`; `cone_k(g)` = number of `A_k` gates that are ancestors of g (g included).
* **M3 (support charges).** `S(g)` = syntactic key support. `c_k = sum_{g in A_k} 1/|S(g)|`. Identity quantity `Sym = sum_g |S(u_g) delta S(v_g)|` over the two inputs u,v of g.
* **M4 (balls).** `r1` = number of gates reading a bit of key k; `r2` = gates (not in r1) reading an r1 gate.
* **M5 (rank loss, strategy f).** `U = span(1, inputs, all wires)`, `R = dim U - 1 - nw`, `rl = dim U - dim U|rho - w`.
* **M6 (interface excess).** `E_k = |F_k| - (n-1)w`; `G_k` = foreign wires that are gates (mask wires).
* **M7 (Phi, new).** Out = set of distinct non-trivial output classes (nw of them for n >= 2). `U_no = span(1, inputs, non-output wire classes)`,
  `Rno = dim U_no - 1 - nw`, `Phi(S) = |Out| + Rno`. For S|rho: Out' = classes of the residual outputs, non-output = every other non-trivial class, same formula.
  `rl_noout(rho) = dim ker(U_no -> U_no|rho) - w` (rank loss of the non-output part only).
  `Phi_min(n,w)` = minimum of Phi over all SL families containing the n-key w-bit sorter.

## 2. Values (CHECKED)

All numbers from the scripts; circuits V <= 12 (some 14-15) so truth tables are exact.

### 2.1 Cut / subfunction measures (M1, M2, M6), per key (k = 0,1,.. in order)

| circuit | N | A_k (syn.) | F_k = cut wires | H_k (info bound) | pooled T_k | Sigma_k | G_k foreign gates |
|---|---|---|---|---|---|---|---|
| net_3_1 | 6 | 6,6,4 | 2,2,2 | 1.58 | 2 | 6,6,4 | n/a |
| opt_2_2 | 9 | 9,8 | 2,3 | 2.0 | 7 | 9,9 | 0,1 |
| plain_2_3 | 18 (21 raw) | 21,21 | 3,3 | 3.0 | 27 | 30.4 | 0,0 |
| nat_2_4 | 25 (29 raw) | 29,29 | 4,4 | 4.0 | **75** | 51.3 | 0,0 |
| plain_3_2 | 33 | 39,39,26 | 4,4,4 | 3.32 | 7 | 57.6,57.6,35.0 | 0,0,4 |
| plain_3_3 | 54 | 63,63,42 | 6,6,6 | 5.17 | 39 | 132,132,78 | 0,0,6 |
| plain_4_2 | 55 | 52 (all keys) | 6 | 4.32 | 7 | 82 | 4 |
| adv_3_2_0 (masked) | 327 | 327,327,222 | 9,8,**57** | 3.32 | 8 | 585,584,333 | 6,5,**53** |
| two_3_2_42 (masked) | 437 | 438,438,308 | 8,8,**81** | 3.32 | 8 | 807,814,481 | 5,5,**77** |
| two_3_3_1 (masked) | 718 | - | 15,14,**122** | 5.17 | - | - | 9,11,**116** |
| gen_3_2_1000_0 (all keys masked) | 904 | 906,903,905 | 4,5,4 | 3.32 | 8 | ~2250 | 0,3,1 |

Facts. (i) `|F_k| >= H_k` and `log2 F_k(g) <= cone_k(g)` held in all 89 (circuit, key) pairs with V <= 12 (these are the two lemmas of 4.1; the check is a sanity check on the proofs).
(ii) For natural nets `F_k = (n-1)w` = the raw inputs or the residual sorter's outputs, so E_k = 0; for the keys that the repo's adversaries cap at ordinary kill 2w, E_k = 48-122.
(iii) T_k grows exponentially (7, 27, 75 for two keys, w = 2,3,4: the threshold functions [x <= y], [x >= y] and intervals), so only log T_k can ever be <= O(N).
(iv) `A_k` is 67%-100% of all gates on natural nets, while the ordinary kill is 40-70% of N.

### 2.2 Charges, balls (M3, M4)

| circuit (4w) | c_k, per key | r1, r2 per key |
|---|---|---|
| net_3_1 (4) | 2.3, 2.3, 1.3 | (2,4),(2,4),(2,2) |
| opt_2_2 (8) | 5.0, 4.0 | (4,3),(5,3) |
| plain_2_3 (12) | 10.5, 10.5 | (11,7) |
| plain_3_2 (8) | 15.2, 15.2, 8.7 | (7,11),(7,11),(7,4) |
| plain_3_3 (12) | 24.5, 24.5, 14.0 (= 4.67w) | (11,18),(11,18),(11,7) |
| best_3_3 (12) | 22.2, 22.2, 12.7 (= 4.2w) | |
| adv_3_2_0 / two_3_2_42 (designated key last) | 128,130,75 / 170,170,103 | k0 (71,140), k1 (77,124), **k2 (2,2)** / **k2 (2,2)** |
| gen_3_2_1000_0 | 303,301,302 | (4,58),(2,80),(2,82) |

Syntactic-support charges on comparator networks with 7-gate-per-bit comparators (`netcharge.py`; Batcher rows only for n a power of 2, my recursion is wrong for n = 3):
insertion network, min_k c_k / w = 4.33 (n=3), 4.88 (4), 5.69 (8), 6.09 (16) at w = 4, 4.58 / 5.16 / 6.02 / 6.45 at w = 16, while the average is N/(nw) = 6.9 / 10.3 / 24 / 52; Batcher: all keys equal N/n.
The capped key of the masked families has a radius-2 ball of exactly 2w gates (r1 = r2 = w): this is the signature of the ordinary-kill cap.

### 2.3 Rank loss and kill (M5; per key, side 0 / side 1)

| circuit | R | rl | ordinary kill |
|---|---|---|---|
| net_3_1 | 3 | 2/2 all keys | 4/4 |
| opt_2_2 | 4 | 3/3, 3/3 | 7/7 |
| plain_2_3 | 7 | 7/5, 5/7 | 18/14, 14/18 |
| nat_2_4 | 10 | 7/10, 10/7 | 19/25, 25/19 |
| plain_3_2 | 12 | 8/6, 7/7, 6/8 | 22/18, 20/20, 18/21 |
| plain_3_3 | 21 | 14/10, 12/12, 10/13 | 36/28, 32/32, 28/32 |
| adv_3_2_0 | 47 | 37/36, 37/36, **36/36** | 256/224, 256/226, **4/41** |
| two_3_2_42 | 54 | 44/43, 44/43, **43/43** | 338/316, 356/305, **4/4** |
| gen_3_2_1000_0 | 57 | 46/46 (all keys) | 142-226 |

Rank sees through masking (designated key: rl 36-43 against ordinary kill 4). Degree filtration of the kernel by degree in the bits of x_k (`xdeg.py`):
the kernel part linear in x_k is about 2w+1 on natural nets (inputs, extreme outputs, mux wires), the part of x-degree >= 2 is only 2 / 4 / 3 for two keys w = 2,3,4 (= w-1 or so) and
6-10 for n = 3 (w = 3). On masked families the linear part is 23-35 (junk linear in x), the degree >= 2 part 15-30.

### 2.4 Phi (M7), best-known circuits (`mach.py`)

`maxdrop` = max over (k, side) of Phi(S) - Phi(S|rho) with Phi(S|rho) computed exactly (Out' = residual outputs).

| (n,w) | N | Phi | rank of non-outputs | maxdrop | Phi - Phi(n-1) | (5n-6)w-1 |
|---|---|---|---|---|---|---|
| (2,1) | 2 | 2 | 0 | 2 | | |
| (2,2) | 9 | 7 | 3 | 7 | | 7 |
| (2,3) | 18 | 11 | 5 | 11 | | 11 |
| (3,1) | 6 | 5 | 2 | 3 | | |
| (3,2) | 27 | 17 | 11 | 10 | 10 = 5w | 17 |
| (3,3) | 54 | 26 | 17 | 15 | 15 = 5w | 26 |
| (4,1) | 10 | 8 | 4 | 3 | | |
| (4,2) | 45 | 27 | 19 | 10 | 10 = 5w | 27 |
| (4,3) | 90 | 41 | 29 | 15 | 15 = 5w | 41 |
| (5,2) | 68 | 36 | 26 | **9** | 9 | 37 |
| (6,2) | 90 | 48 | 36 | 12 | 12 | 47 |
| (7,2) | 109 | 57 | 43 | **9** | 9 | |
| (5,3) | 162 | 67 | 52 | 24 | | |

So `Phi = (5n-6)w - 1` for n = 2,3,4 and w = 2,3, and the best fixing gives exactly 5w. For n = 5, 7 at w = 2 the best-known circuits (found by search, probably not
optimal) give 9 = 4.5w, so a constant K is needed. Comparator networks with rank-minimal (2 AND per bit) comparators (`mcnet.py`): Phi = 4w, 9w, 14w for n = 2,3,4 (N = 12/19/26, 36/57/78, 60/95 at w = 2/3/4),
maxdrop exactly 5w for n >= 3. The repo's rank-heavy natural circuits have larger Phi (plain_3_3: 30, maxdrop 17).
Masked families: Phi = 53 (adv_3_2_0, N 327), 60 (two_3_2_42, N 437), 144 (two_3_3_1, N 718), 63 (gen_3_2, N 904); drop over EVERY (key, side) >= 38, 45, 81, 48
(the capped key of two_3_2_42 loses 45/45 against ordinary kill 4/4).

### 2.5 Interface dichotomy (M6 versus ordinary kill), all 89 pairs

For every (circuit, key): `max(kill_min(k), E_k) >= 1.17 (4w-2)`; minimum attained at opt_2_2 (kill 7 vs 6). Natural: kill >= 17 and E = 0. Capped keys: kill 4-6, E = 48-122.
No pair has both small. (CHECKED only; the 89 pairs are the repo's families.)

## 3. What bound each measure would give if its drop lemma held

| measure | would give |
|---|---|
| M1/M2 (cut, cone entropy) | not a drop measure. As a bound on `|A_k|`: `N >= |A_k| >= (n-1)w - log2((n-1)!)`; per middle output bit `cone_k >= log2 F_k(out) = 2w - O(1)` (numerically 2.81 / 4.86 at w = 2/3). Coefficient about 1 per key bit. |
| M3 (charges) | `c_k >= a w - K for all k` is equivalent to `N >= n(aw-K)`; nothing is saved. The valid identity gives `N * max_g|S(u)deltaS(v)| >= n((n-1)w - log2 (n-1)!)`. |
| M4 (balls) | radius 2 ball >= 2w (the cap) is all that data supports; radius 3 unexplored. |
| M5 (rank) | F1 (`rl >= 4w-K`) gives `R >= R(3,w) + (n-3)(4w-K)` and N >= R: about 4nw, equal to the checker size, so only goal 1 would need extra gates. |
| M6 (E_k) | dichotomy `kill + E >= 4w` would give `|B_k| >= 4w` or kill >= 4w, but see 4.6: the excess is NOT removable, so no bound on N - N(n-1,w). |
| **M7 (Phi)** | lemma K (`max rl_noout >= 4w-K`) gives `N >= Phi_min(n,w) >= Phi_min(2,w) + (n-2)(5w-K)`. With `Phi_min(2,w) >= 4w - K0` this is `N >= 5nw - 6w - O(nK)`: a = 5 (KeyStepLin 5), sorter/checker ratio -> 5/4, strict separation for all n >= 3 at large w. |

## 4. Proofs and exact failing steps

### 4.1 Cut lemma, cone entropy, symmetric-difference identity (PROVED)

**Lemma 1.** For every circuit S for sort(n,w) and every key k: `|A_k| >= |F_k| >= H_k`.
Proof. Let a range over assignments of the other keys. Every wire of `A_k` is a function of x_k and of the values of the wires in `F_k` (a gate of `A_k` has at most one input outside
`A_k` and outside bits(k): if both inputs were k-independent the gate would be k-independent syntactically). Hence the output vector as a function of x is determined by `beta(a)` = values
of `F_k` at a, so the number of distinct output functions O_a is at most `2^{|F_k|}`. O_a(0^w) is the sorted list of a with 0^w prepended, so O_a determines the multiset of a; there are
`C(2^w+n-2, n-1)` multisets. Every output depends syntactically on every key (semantic dependence implies syntactic), so outputs lie in `A_k` and no output is counted outside it. Each wire of
`F_k` that is a gate is a gate of S; each gate of `A_k` has at most one foreign wire, so `|A_k| >= |F_k|` once we note that an input wire in `F_k` is read by some `A_k` gate (otherwise drop it). []

**Lemma 2 (cone entropy).** For every wire g: `log2 F_k(g) <= cone_k(g)`. Proof: same argument restricted to the `A_k`-ancestors of g: g|a is determined by the values of the foreign wires read in
that cone, one bit per cone gate at most. [] (Consequence: along any chain each gate adds at most ONE bit of subfunction information, the one carried by its single foreign input;
the carry chain of a comparison attains it with equality: `c_j` has `F_k = 2^j`.)

**Lemma 3 (identity).** `sum_k (number of edges u->g with k in S(g), k not in S(u)) = sum_g |S(u_g) delta S(v_g)|`, with S the syntactic key support. Proof: count per edge. [] CHECKED:
plain_3_3 gives 66 = 66. Corollary (SKETCH/trivial): each key needs cut >= (n-1)w - log2 (n-1)!, so the average gate of any sorter with `N = O(n w log n)` merges two wires whose key supports
differ in `Omega(n / log n)` keys.

**Why none of this is a drop lemma (the failing step).** Lemma 1 lower-bounds `|A_k|`. The restriction rho does not delete `A_k`: in S|rho the gates of `A_k` become functions of W; the ones that die
are those that collapse onto a constant/existing class, and the information about W that the cut carries ((n-1)w bits) is exactly what the residual (n-1)-sorter needs again. The only key-specific
information is log2 n bits (the rank of x_k among W) plus routing w bits; the remaining cost of insertion is the COMPUTATION of the comparison (x_k against W), which a counting of distinct
functions cannot see. Concretely on data: natural nets have `|A_k|` = 42-63 but kill 28-36; the capped key has `|A_k| = 222-308` and kill 4. Proposition (SKETCH): any bound of the form
`N >= max over a family of cuts V of H(V)/(max per-gate crossing)`, where H(V) is a log-number of subfunctions, is at most about `max_V |V^c| <= nw - 1`, because `H(V) <= |V^c|` and a gate whose two
inputs have large disjoint supports crosses every V with probability close to 1; so subfunction counting cannot reach 4 or 5 per bit by itself.

### 4.2 Candidate (b), charges (b-failure, exact)

`sum_k c_k = N` identically, so "every key receives >= aw - K" is just `N >= n(aw-K)` restated. A local proof would need gates of small key support to exist: SKETCH of why they need not:
a circuit may mix all keys in its first gates (x_{1,j} xor x_{2,j'}), and masked circuits do (every gate of `gen_*` has support n). Data (2.2): on natural n = 3 nets the worst key gets 4.2-4.7w with
7-gate comparators, and about 3.3w with a 5-gate comparator (scaling by 5/7), so even the natural charge cannot certify a > 4.5; for n = 2 it is N/2 = 2.5w. The "last key in a fixed order" version
is the same sum split differently. Valid version found: none. (Lemma 3 is the only clean statement that survives.)

### 4.3 Candidate (a), nonlinear analogue of the span

Pooled restriction functions `T_k` and the union `U_k = |union_v {g|v}|` over all 2^w fixings v are exponential in w (T: 7, 27, 75; `U_k`/N 2-3 at w = 2,3 and growing), hence not <= cN.
The usable invariant is log T_k or the joint count, which Lemma 2 bounds by cone size, i.e. gives again about w to 2w. The number of distinct residual circuits `S|v` is at most 2^w
(observed exactly 2^w). No drop lemma.

### 4.4 Candidate (c), Hall beyond direct readers

CHECKED: balls of radius 1 and 2 (2.2). For the capped key `r1 = w` (Hall's bound is tight there) and `r2 = w`: the radius-2 ball is exactly 2w = the ordinary cap, so a second-level Hall
bound can at best explain 2w; no family in the data has `r1 + r2 < 2w`, but I have no proof that `r2 >= w`. Where the kills of a masked key actually sit (`dprof.py`): dead classes (after
dead-code elimination, kill') sit at syntactic distance 12-25 from the key and in the key-independent mask gates `B_k` (20-48 of them), not near the readers: the interior is far from the key.

### 4.5 Why GF(2)-span rank is capped at about 4w, and what is fixable

1. Rank counts only AND-type independent wires: about 2w per comparator in rank-minimal comparators (carry `f_j` and mux `t_j`), 3w-2 in the repo's `plain/nat` circuits (R(2,w) = 4, 7, 10), 2w-1 in the best
   sorters (`rank of non-outputs` 3, 5 at w = 2, 3). A key sits in 2 comparators of the optimal n = 3, 4 networks, so rl = 2 * 2w = 4w; for n >= 5 it sits in more (rl grows, as strategy f saw).
   R(2,w) < 4w-1, so rank alone cannot even reproduce the proved two-key bound.
2. XOR-type gates cost size but never rank; a dependent output wire (min = a xor t) counts 0. FIXABLE: outputs are gates, so each is counted once regardless of dependence (the Phi measure).
3. F2 (outputs alone give only w) stays true: outputs mod inputs have rank (n-1)w; the other 3w of rl lives in non-output wires, i.e. it is a multiplicative-complexity statement (lemma K below).
4. Nonlinear analogue with more fixings: the rank of the span of restrictions over ALL fixings v is exponential (same T_k phenomenon), so not <= N; the rank over the two extreme fixings
   is what `rl` already is.

### 4.6 Interface excess E_k and overhead-aware induction (failing step)

The dichotomy `max(kill, E) >= 1.17(4w-2)` holds on all data, but E_k cannot be charged: of the 77 foreign gates of the capped key of `two_3_2_42`, only 16 die (either side, after dead-code elimination),
of 53 in `adv_3_2_0` 33 either side, 38/116 in `two_3_3_1` (`fdead.py`). Masks of the designated key are woven into the residual computation of the other keys, so the residual S|rho is itself
bloated (only 33 of 308 `A_k` gates die). The induction hypothesis `N(S|rho) >= N(n-1,w)` forgets this overhead, so E_k is useful only inside a strengthened hypothesis `N(S) >= f(n,w) + lambda*E(S)`;
I could not prove E monotone under restriction, and E is a poor proxy for total overhead (E is about 20% of N - N_best in `adv_3_2_0`, ~0 in `gen_*`). OPEN, not recommended.

### 4.7 Phi: drop lemma (PROVED) and the open lemma

**Lemma P1.** `Phi(S) <= N(S)`. Proof: classes split into outputs and non-outputs; the rank of the non-output classes is at most their number.

**Lemma P2 (drop).** For every S and rho = (key k := c^w), n >= 3 (so the residual outputs are (n-1)w distinct non-trivial classes):
`Phi(S) - Phi(S|rho) >= w + rl_noout(rho)`.
Proof. `|Out| - |Out'| = nw - (n-1)w = w`. The non-output classes of S|rho are contained in `X = {g|rho : g non-output wire of S}` (outputs restricted to the removed rank are constants,
the others are in Out' and excluded), so `Rno(S|rho) <= dim span(1, free inputs, X) - 1 - (n-1)w`, and by rank-nullity on `U_no -> U_no|rho` (image = span(1, free inputs, X)):
`Rno(S) - [dim span(1,free,X) - 1 - (n-1)w] = dim ker - w = rl_noout`. []
CHECKED on 66 fixings (best-known and natural/masked families): `Phi(S) - Phi(S|rho) >= w + rl_noout` always, slack 0-4 (`chk_drop.py`).

**Recursion.** `Phi(S|rho) >= Phi_min(n-1,w)` because S|rho is an SL family containing the (n-1)-sorter (same device as `sl_key_zero`/`embc_atom`; Phi_min is a minimum over families so no
circuit-versus-family subtlety arises beyond what `sl_key_zero` already handles). Therefore `Phi_min(n,w) >= Phi_min(n-1,w) + w + max_{k,c} rl_noout(S)` for the minimising S, and `N_min(n,w) >= Phi_min(n,w)`.

**Lemma K (OPEN, the whole problem).** For every circuit S for sort(n,w), n >= 3 (n >= 2 for the base), some (k,c) has `rl_noout >= 4w - K`.
Data: best-known circuits n = 3,4: rl_noout = D - w = 4w exactly (8, 12; 8, 12); rank-minimal networks 4w; rank-heavy natural circuits 4.7w-5w; masked families 36-110;
n = 5,7 at w = 2: 7 = 3.5w (K needed). Elementary pieces I can prove (SKETCH): (1) every AND-type reader g = x_j & e (absorbing side) is a non-output kernel element independent of the inputs; XOR-type readers
(g = x_j xor e) give g xor e = x_j, an input, which rl_noout already excludes, so masking by XOR readers removes these elements: this is exactly where the masking dichotomy bites in rank language;
(2) unmasking forces kernel elements: if h = (x_j xor e) q is used, the circuit must later cancel e q by a wire equal to e&q, and h xor (e&q) = x_j q is then a kernel element (x_j q vanishes
on x_j = 0) that is nonlinear and independent of the inputs; making this precise for arbitrary circuits is the open step (the cancelling wire may be an output, may be formed by two different gates, etc.).
Equivalent restatement: a lower bound on the multiplicative complexity of the part of the circuit that is not an output, in the form "U_no contains >= 4w independent functions
vanishing on x_k = c besides x_k's inputs". Known MC lower-bound techniques (degree, Mirwald-Schnorr) give O(w) per key with constants far below 4, so this needs a sorter-specific argument.
Also OPEN: base `Phi_min(2,w) >= 4w - K0` (best-known: 7, 11 = 4w-1, which equals the proved size bound N(2,w) >= 4w-1; it would be interesting to prove it by this route).

## 5. Masking robustness (CHECKED)

(a) Hand-made masks (`mask.py`): for wires g in `A_k` (all of them, last key) replace consumers of g by u = (g xor m) xor m, m an input bit of another key ('in') or a fresh AND of two other-key bits ('and').

| circuit, key | variant | N | Phi | max Phi-drop (best k,side) | min Phi-drop | R | rl | cut |F_k| | ordinary kill |
|---|---|---|---|---|---|---|---|---|---|
| plain_3_3, key 2 | plain | 54 | 30 | 17 | 13 | 21 | 10/13 | 6 | 28/32 |
| | 'in' mask all | 92 | **30** | **17** | **13** | 21 | 10/13 | 6 | 44/56 |
| | 'and' mask all | 110 | 42 | 26 | 14 | 33 | 11/13 | 48 | 38/51 |
| plain_3_2, key 2 | plain / 'in' / 'and' | 33 / 57 / 61 | 18 / **18** / 22 | 10 / **10** / 13 | 8 / 8 / 9 | 12 / 12 / 16 | 6/8 / same / 7/8 | 4 / 8 / 30 | 18/21 / 31/39 / 29/32 |
| plain_2_3, key 1 | plain / 'in' / 'and' | 18 / 33 / 41 | 13 / **13** / 16 | 13 / 13 / 16 | 11 / 11 / 12 | 7 / 7 / 10 | 5/7 / same / 6/7 | 3 / 3 / 24 | 14/18 / 23/30 / 24/33 |

Reading. Phi, R, rl and the drop are exactly invariant under linear (XOR) masks with input masks, while N doubles and the ordinary kill GROWS (these naive masks are dead on arrival, which is also why the
repo's `adv_/two_/gen_` families use fan-out-1 AND/unmask gadgets). Masks that are fresh nonlinear wires raise Phi by at most the number of gates added (+3..+12) and never decrease the drops.
Cut |F_k| is invariant under input masks and rises with fresh mask gates (3 -> 24, 6 -> 48): it detects masks that are gates, but is blind to XOR masks by inputs.
On the repo's capping adversaries (`adv_*`, `two_*`, designated key): ordinary kill 4-8, but rl 36-43, Phi-drop 45 (`two_3_2_42`), 81 (`two_3_3_1`), cut |F_k| 52-128, radius-2 ball 2w.
I did NOT build a rank-aware adversary (a circuit that keeps rank_noout and every rank loss small); that is the decisive experiment for lemma K (section 6).

## 6. Most promising measure and next lemma

**Measure: Phi = |outputs| + rank(non-output wires mod inputs).** Reasons: (i) `Phi <= N` and Phi(best known) = (5n-6)w - 1; (ii) the drop lemma is proved and the data meet it with
the constant that matters (max drop = 5w for n = 3,4; rank drop of non-output wires = 4w); (iii) invariant under XOR masking, increases (never decreases) under nonlinear masking, and the capped key
that defeats every ordinary kill count loses 45-81. It is the strategy-f rank measure with one change (dependent output wires are gates), and that change is worth exactly +w per key, turning the
ceiling a = 4 (no gap to the checker) into a = 5.

**Next lemma to attack (in order of difficulty):**
1. **K0.** `max_{k,c} rl_noout >= w - K` for every sorter circuit (so `Phi`-drop >= 2w, which re-proves `sl_key_zero` in rank language and tests the technique). Route: AND-type readers give kernel elements (4.7 (1));
   for XOR-type readers use unmasking forcing (4.7 (2)) on the first nonlinear gate reading `x_j xor e`. Rigorous version needs the first-nonlinear-reader argument of `Fac`/`first-bad` (INDUCTION.md G7) transcribed into rank.
2. **K1.** `>= 2w - K` (Phi drop 3w, beyond everything proved), then `4w - K`.
3. **Decisive experiment, no proof needed:** a rank-aware adversary search (generalise `kadv.py`/`hunt.py`: objective = minimise `max_{k,c}(Phi(S) - Phi(S|rho))` over circuits for (3,2), (3,3), (4,2), with masks allowed to be linear combinations and fan-out-1 gadgets).
   If it cannot get below about 4.5w the conjecture `max drop >= 5w - K` is credible and lemma K is the thing to prove; if it can, the exact structure of the escape tells which unmasking argument fails.
4. Base `Phi_min(2,w) >= 4w - K0` (equal to the proved two-key size bound at the best-known circuits).

What I do not claim: that lemma K holds; any bound beyond `sl_key_zero` (a = 2); anything for n = 2 beyond what is already proved. The pure counting measures M1-M4, M6 should be dropped as size bounds
(they stay useful as diagnostics: |F_k| and the radius-2 ball identify the capped key).

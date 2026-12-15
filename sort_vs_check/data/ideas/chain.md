# Chain argument for two keys: what is provable, what is not (2026-12-15)

Scripts and logs: `/tmp/claude-0/s/060627261387/scratchpad/chain/` (`synth.py` SAT circuit synthesis with pysat/Cadical, normal gates f(0,0)=0,
non-degenerate ops, outputs up to complement; `relax.py`, `depexp.py`, `ana.py`, `nat.py`, `nest.py`, `dstat.py`; logs `r3_*.log`).
Nothing in the Lean files or other data files was touched. Read: README, PARTS, INDUCTION (G1-G14), ISOLATION, ISO_PROOF, twokey/README
(`twokey/theory/iso_move.md`, `isolation.md` do not exist in this checkout; `keyfix/ISO_PROOF.md` and `external/keystep_literature.md` were only skimmed/not used).

**Bottom line (no overclaim).** No coefficient above 4 was obtained. What this note does produce:
(i) an exact reformulation of the chain argument as "controlled swap CS plus compare chain", with the identification lemma proved;
(ii) a rigorous (modulo the repo's `first_bad`/`drop_set`) proof that the controlled swap needs >= 3 gates per bit pair, with 4 per pair
verified by SAT for m <= 2 (m = 3: >= 11);
(iii) a precise explanation, with numbers, of why the "union of needed sets under the two decisive restrictions" cannot see the interior
chain: it lives in the set of classes that die under BOTH restrictions, so the chain argument does not reduce to anything easier than the open
kill-per-layer step;
(iv) exact SAT values for relaxed sorters (promise versions) at w = 2, 3 that localise where the 7th gate per level comes from.

## 0. Notation

Keys a, b, bit 0 = top. S = SL family (circuit), N = number of non-trivial classes up to complement. Restrictions (all verified valid, sorter residual exact):
* tau_j: a_i = b_i = 0 for i <= j. Residual SORT(2, w-j-1). (the proved top-layer step iterates it.)
* iota_j: a_i = b_i = 0 for i < j, and b_j := NOT a_j (functional identification; Paul-type, one fewer free variable, not a constant fixing).
  Then min_j = 0, max_j = 1, and for i > j: min_i = a_i if a_j = 0, b_i if a_j = 1; max_i the other. The residual is exactly the
  controlled swap **CS_m(c; x_1..x_m; y_1..y_m)**: x_i' = c ? y_i : x_i, y_i' = c ? x_i : y_i, with m = w-j-1, c = a_j.
  (Proof: direct, a < b iff a_j < b_j once the prefix is equal and a_j != b_j.)  So **iota_j gives CS_m, the identity/swap on the low bits that the task asks about; it is TRUE and trivial.**
* Needed set (semantic cone) of a restriction rho: the classes in the structural backward cone (first derivation, stop at constants/literals) of the
  residual outputs. T = needed set under tau_0 (residual SORT(2,w-1)), I = needed set under iota_0 (residual CS_{w-1}).

## 1. Lemmas tried

### L1 (identification). iota_0 sends SORT(2,w) to CS_{w-1}.  TRUE (above). Consequence: N(S|iota) >= CS(w-1) where CS(m) = min size.

### L2 (controlled swap size). CS(m) = 4m ?
* Upper bound 4m: g = x_i xor y_i, t = c AND g, x' = x xor t, y' = y xor t.
* SAT (exact, `synth.py`): CS(1) = 4 (s=3 UNSAT), CS(2) = 8 (s=7 UNSAT 0.8 s), CS(3): s=10 UNSAT (283 s), so CS(3) in {11,12} (s=11 not finished; killed to free CPU).
* **Proved (3m):** CS(m) >= 3m. Proof (class-counting, uses the repo's `first_bad` and `drop_set`; sketch at the level of those lemmas).
  Zero the pairs in order i = 1..m: S_i = S | (x_1=y_1=...=x_i=y_i=0). Claim N(S_{i-1}) - N(S_i) >= 3. Classes x_i', y_i' are non-trivial,
  distinct, unchanged in S_{i-1}, and both become 0. Let h = op(x_i, q) be the first member of S_{i-1} depending on x_i (`first_bad` with
  P = "independent of x_i"); q is independent of x_i. Cofactor test: if h were class of x_i' (= c?y:x) its two cofactors in x_i, c AND y_i and NOT c OR y_i,
  are both non-constant, so both would be +-q; but c AND y_i is not +-(NOT c OR y_i). Same for y_i' (NOT c AND y_i vs c OR y_i). So class(h) not in {x_i', y_i'}.
  Under x_i := 0, y_i := 0, h becomes const or +-q|rho and q is independent of x_i, hence q is not the class of x_i' or y_i' (both depend on x_i), so h merges
  with a class outside K = {x_i', y_i', h} or becomes trivial. `drop_set` gives 3. At the end N = 0 (all outputs functions of c).
* **Not proved (4m).** Same argument with the first reader h_y of y_i gives a 4th class provided class(h_x) != class(h_y). It fails exactly when the first readers coincide
  in one class H, i.e. H = op(x_i, y_i), the shared XOR. This is the same obstruction as in the sorter (x_i = a_i xor b_i is the shared first reader of both variables of a layer;
  proof of 4 per layer needs `last_two` / non-symmetric-gate arguments there). In CS the missing fourth class is t = c AND H (c-dependent). Not completed.
* Evidence for the c-dependent version, **L2'**: "any circuit family computing CS_m has >= 3m classes depending on c", with no size limit on other gates.
  SAT (`depexp.py`): m=1 (s<=8): <=2 UNSAT, 3 SAT; m=2 (s<=9): K=4,5 UNSAT, K=6 SAT; m=2, s=11: K=5 UNSAT (6.8 s). So 3 per pair, equal to the outputs plus the
  shared control product. Conjecture, supported m<=2, unproved.

### L3 (union of needed sets: |T u I| >= |T| + 5 or similar).  FALSE as a route, with an exact reason.
Brute force of T, I on the natural circuit (xor ripple, `nat.py`, verified sorting) and on 400 distinct optimal 9-gate SORT(2,2) circuits (`ana.py`):

| circuit | N | |T| | |I| | |T u I| | |I \ T| | gates in neither |
|---|---|---|---|---|---|---|
| ripple w=3 | 19 | 11 | 8 | 12 | 1 | 7 |
| ripple w=4 | 26 | 18 | 12 | 19 | 1 | 7 |
| ripple w=5,6 | 33,40 | 25,32 | 16,20 | 26,33 | 1 | 7 |
| 9-gate SORT(2,2), 400 circuits | 9 | 3 or 4 | 4 or 5 | 5 or 6 | 2 | 3 or 4 |

So I = 4(w-1) exactly (the CS part, optimal) and I is almost inside T: **the CS gates are the move gates, which the residual sorter under tau also needs.**
The compare chain is in T only (T\I = 3(w-1)+1), and the 7 gates of level 0 are in neither. Hence N >= |T u I| + 7 is what natural circuits satisfy, but proving ">= 5 outside"
is the same statement as "kill under tau AND iota simultaneously >= 5", i.e. the open per-layer step. The chain does not make it easier. This is a negative
result about the method "two restrictions, take the union".

### L4 (kill sets nested/disjoint across levels).  Observed, not usable.
Ripple w=4,5: ordinary kill of Z(j) (a_j=b_j=0) is 8 for every j and the sets for different j overlap in <= 3 gates (pairs {0,1} and {w-2,w-1} overlap 2-3, others 1);
ordinary kill of iota_j (prefix zero, b_j := not a_j) is 7(j+1). So kills across levels are essentially disjoint (good for summation) but the per-level size 7-8 is the thing to prove.

### L5 (re-derivation of 4w-1 via iota).  TRUE conditional on CS(m) = 4m. It shows why the swap alone cannot beat 4.
N(S) = N(S|iota_0) + kill(iota_0) >= CS(w-1) + kill >= 4(w-1) + 3 = 4w - 1 (kill >= 3: min_0, max_0 become constants, first reader of a_0). With the proved 3m: 3w.
Interpretation: the controlled swap costs 4 per bit and nothing in it is a comparison. To exceed 4 per bit through iota one must show that S|iota contains,
as DISTINCT classes, the CS gates (4 per bit) and 3 more per bit of comparison gates that iota left alive (they are alive and non-trivial there: the low comparison chain
is independent of the top bits so it is unchanged by iota; this is exactly why ordinary kill(iota) = 7, not 7w). I.e. one needs: "every class of S|iota that is needed
(semantically) by tau-residual but not by CS is distinct from the CS classes" - false in general, since I almost lies in T, so the distinctness is not the problem; the problem is
proving that the chain classes must exist as classes of S|iota at all (they could be replaced by a different mechanism, e.g. top-down prefix-equality chain whose gates all depend on the top
pair and are therefore killed or merged by iota).

### L6 (the chain E_j, precise statement attempted).
(a) Family F_j = { restriction of S to prefix-equal-zero (a_i=b_i=0, i<j) }. F_j contains SORT(2, w-j). Under rho_j^{01} (a_j=0,b_j=1) and rho_j^{10} the
residual is identity / swap (0 gates). Nestedness: the needed set of F_{j+1} is contained in F_j's, N(F_j) - N(F_{j+1}) >= 4 (proved), data 7 (natural), 6-7 (menu).
(b) What a forced 7 would need: that the 3-valued state sign(a_{<j} - b_{<j}) in {<, =, >} must be carried by >= 2 "wires" and that these wires cost 3 compare + 3 move +1 xor gates per level.
The cut/communication version ("information about the top j bits passes through the frontier of gates reading them") only bounds the NUMBER OF FRONTIER CLASSES (>= 2) not the interior, and the
partition "gates depending on the prefix / gates not depending on it" is design dependent: bottom-up (ripple) designs put the chain on the low side (7 gates die at level 0), top-down
prefix-equality designs E_0, E_1, ... put every chain gate on the high side and only the XORs a_i xor b_i on the low side. Any invariant must count both. No such invariant proved.

## 2. Brute-force evidence on relaxed sorters (exact SAT; "low" = only outputs min_i, max_i for i >= 1; promise = which top pairs (a_0,b_0) are required, others don't care)

| promise on tops | w=2 | w=3 |
|---|---|---|
| decided {(0,1),(1,0)}  (= CS_{w-1}) | 4 | 8 (s=7 UNSAT) |
| equal {(0,0),(1,1)}  (= SORT(2,w-1)) | 2 | 9 (s=8 UNSAT) = SORT(2,2), sanity ok |
| {(0,0),(0,1)} | 4 | >= 9 (s=8 UNSAT; not finished) |
| {(0,0),(0,1),(1,0)} | 5 | >= 10 (s=9 UNSAT, 618 s; not finished) |
| all four (low outputs of the full sorter) | 7 | >= 10 (not finished at write time, see `r3_full.log`) |
| full sorter SORT(2,w) | 9 (= 7 + 2 top outputs) | [12,17] |

Readings. (1) The promise-decided function is exactly CS: 4m verified again for m = 1, 2. (2) At w=2 the low part of the full sorter costs 7 = SORT(2,1)+CS(1)+1:
glue costs only 1 over 2 + 4 = 6 (the two regions {equal}, {decided} are served by nearly the same gates). So at w = 2 the compare chain does NOT exist as an extra: only the
top-bit flags. A true per-level 7 appears only if the w=3 values of the "all four" row come out >= 14 (if it is 14: L_3 - L_2 = 7); we could not finish this exact value (14 gates, 64 rows, CPU
shared; UNSAT proofs at s >= 11 took minutes to hours). (3) {(0,0),(0,1)} equals "if b_0 = 1 then identity else sort low": the region without the swap: cost >= SORT(2,w-1) already
at w=3 (>= 9), consistent with "the swap is almost free once the sorter exists" (L3: I almost inside T).
Top-dependence count (`dstat.py`, 400 optimal SORT(2,2) circuits): 8 or 9 of the 9 gates depend on a_0 or b_0; non-output top-dependent gates 4-5. SAT with <= K top-dependent
gates (s = 11, K = 8) is SAT; K = 7 not decided (timeouts). Not enough to conjecture a count for the sorter.

## 3. Masking check of every statement (self-critical)
* L2 uses the first reader of a variable inside the SL family; masks `x xor v` are fine because the class of h is compared to the two OUTPUT classes by a cofactor argument that does not use
  the form of q. The first-reader step collapses onto its other input and costs a class (G2); the cofactor test only shows h is not an output. XOR cancellation (a gate depending on x_i
  that is not needed) cannot hurt: we only count classes of S_{i-1}, each needed or not. The only unproved case is class(h_x) = class(h_y) (shared xor) for 4m.
* L3/L5 numbers are structural cones with lowest-index representatives: an upper bound on semantic-needed sets (needed sets of a minimal closed subfamily may be smaller), so "|T|, |I| computed" are
  upper bounds; for the lower bound claim "I almost inside T" this direction is the harmful one only for the opposite conclusion; I flag it as evidence, not as a theorem.
* The 400 SAT circuits are all of the same "family" up to gate relabelling and polarity (many are isomorphic); they carry no adversarial masking at w = 2 (no room: 9 gates).
  The masking facts of ISOLATION/twokey (families capping kill at 2w for n >= 3) were not re-tested.

## 4. Result

**Best rigorous coefficient: 4 per bit (no improvement).** New rigorous items: L1 (CS identification), L2 (CS >= 3m, 4m conditional on the shared-XOR case),
L5 (the identity "4w-1 = CS + 3" and the exact reason iota alone cannot give > 4: CS(m) = 4m).

**Why the chain argument as stated stalls.** Under the two decisive restrictions the residuals (sorter under equal tops, CS under decided tops) overlap in their move gates, so the
interior chain is in T only and the level gates (7 in natural circuits) are in neither: the union argument degenerates to the same "kill per layer" statement.

**Single most promising next lemma (shared-XOR dichotomy, provable by the same first-reader technique):**
> **SX.** Let S contain the sorter outputs of two keys, i >= 1, and let h_a, h_b be the first members (derivation order, in S|prefix-zero) reading a_i and b_i.
> Either class(h_a) != class(h_b), giving 4 dying classes under Z(i) (min_i, max_i, h_a, h_b: a fully rigorous 4 per layer including INNER layers i >= 1, a statement the repo proves only for the top layer),
> or h_a = h_b = H = op(a_i, b_i) (equivalent to xor, as a_i = b_i must make H trivial); then identify b_i := a_i (EQx(i)) and prove that under the identification the three classes {H, a class t reading H whose cofactors under a_i = 0 / b_i = 1 are the CS-product c AND H, one of min_i/max_i}
> die in addition to min_i, max_i, giving >= 5 or 6 per layer in this case.
Case 1 is a clean theorem to verify (needs `first_bad` for inner layers; the layer must be fixable to equal constants, which is valid for every i since equal bits do not change the order);
Case 2 is where the extra 1-2 per layer must come from and is the exact place a 5w - K proof would break or succeed. Test plan: SAT-enumerate all circuits of size <= 10 for SORT(2,2) classified by "first readers of a_1,b_1 coincide / differ" and compute the min kill of Z(1) in each class (cheap; `ana.py` provides the cone/kill machinery); then CS(3) = 12 (SAT s=11 UNSAT) to check the m = 3 claim.

**Extension to n keys (not attempted beyond heuristics).** CS generalises to routing of the (n-1)-key remainder: under iota_{k} (key k top 0, others 1) the residual is the identity/permutation on the low bits of key k
and the (n-1)-key sorter of the others; the same first-reader argument applies at the pair (key k, bit i) giving the per-key 2 + 1 or 2 + 2 count. The shared-XOR dichotomy would apply per adjacent pair, giving the "per adjacent pair" slope;
the masking cap 2w per key (TWOSIDED) is about FIXED key constants, which the identification b := not a (functional) does not use; ISO_PROOF.md items 2 and 4 show the layer part is the missing piece, same as here.

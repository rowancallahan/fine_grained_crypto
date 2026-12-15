# Which key-step strategies survive under kill' (dead classes count)?

Scripts (this dir): `prune.py` (inclusion-minimal subfamily), `sem_pruned.py` (kill'_dce on pruned families), `outdead.py` (d_0, d_1; output `outdead_out.txt`),
`outdead_prefix.py` (d^(t); output `outdead_prefix_out.txt`), `semantic.py` (kill'_dce; assertion relaxed to "sorter up to complement"), numbers of `semantic_out.txt`.
Notation: m keys (JSON field n), N = N(S), kill = ordinary kill, kill'(k,c) = N - M, M = min closed subfamily of S|rho containing the residual outputs
(kill'_dce = lower bound from the first-derivation cone). O_r = the w output bits of rank r.

## 0. Rigorous facts about kill' (new here)
* **(R0)** kill' >= kill (S|rho itself is a valid subfamily).  With sl_key_zero: kill'(k,c) >= 2w for every (k,c).
* **(R1, Lemma OUT, k-independent).** Let d_0(S) = N - (min size of a closed subfamily C of S containing O_1..O_{m-1}), d_1(S) = N - (same for O_0..O_{m-2}).
  Then kill'(k,0) >= d_0 and kill'(k,1) >= d_1 for EVERY key k.  Proof: for a closed C, image(C) is closed and contains the residual outputs, so M <= |image(C)| <= |C|.
  More precisely kill' >= kill + #(image classes of the dead classes S\C not already image of C) (exact bookkeeping of "dead but still distinct").
  Data (`outdead_out.txt`, greedy min closed C, so d is a true lower bound): kill'_dce >= d_c in every row (e.g. two_3_2_42: d=45/38 vs kill'_dce(k2)=47/40;
  two_3_3_1 102/101 vs 105/104; two_4_2_0 56/65 vs 58/67; adv_3_3_0 105/16 vs 108/398).  Offset kill'_dce - d_c = 2..3 ~ w (the readers).
* **(R2) d_c is small exactly on natural nets**: plain_*/opt: d_c = w (2,3,2,3,2) -- the extreme output bits are the only classes that exist only for the extreme output.
  Masked/adversarial: d_0, d_1 = 11..176 (>= 4w always; adv_3_2_0 12 vs 8, adv_3_3_0 16 vs 12, adv_4_2_0 11 vs 8; two_*, gen_*: 38..176).
  Prefix version (`outdead_prefix_out.txt`, d^(t) = dead classes when the first t bits of the extreme output are constant): natural 0,1,2,3 (1 per bit);
  adv_3_3_0 side0 4,35,71,105 (~35 per bit), side1 4,8,11,16; two_3_3_1 both sides ~30/bit; adv_3_2_0 5,17,46.
* **(R3) irredundancy does not remove the masked families.** Pruning to an inclusion-minimal closed subfamily (3 random orders) shrinks N only 2-22 (437->434, 327->325, 318->313, 337->335)
  and leaves the capped key at ordinary 4/4, 4/40, 8/35, 6/47 but kill'_dce 44/37, 46/206, 285/285, 109/236 (`sem_pruned.py`). So "WLOG S has no junk" does NOT cure the obstruction: the masks are needed by S, and are dead only after rho.
* **(R4) The dichotomy that the data supports.** On every stored family, for every (k,c): either ordinary kill >= 17 (natural, 3.5x..9x of 4w-2; d_c = w) or d_c >= 4w+3 while ordinary kill may be only 2w
  (masked). No family has both max(kill, d_c) < 4w. Per-bit (R2 prefix): natural gains >=1 dead and >=8 ordinary per bit; masked designated key gains 2 ordinary and ~30 dead per bit.
  **Not proved**; the exact missing statement is DICH below.

**DICH (needed).** For S irredundant, some (k,c): kill(k,c) + new_dead(k,c) >= 4w - K, where new_dead counts the private cone of the c-extreme output (classes all of whose consumers are
in the cone or are extreme output bits). Mechanism seen in the adversary: extreme output = T = U & V with U,V = T | (q1&q2) fan-out 1, followed by XOR chains of fan-out 1: the private cone is
the whole unmasking gadget (~30 classes per bit). A family with BOTH a tiny private cone (d_c ~ w) and ordinary kill ~2w on some key does not exist in the data, and the local argument
for FC=w (strategy b) shows why it would have to be of the form f_j = U op V with U,V shared and only readers collapsing: then it is the natural-net situation, whose ordinary kill is >= 17.
I could not turn this into a proof: nothing forces comparator-style merges when U,V are shared (the natural nets' 17+ comes from whole comparators collapsing, not from a local lemma).

## 1. Clean-lemma question ("classes depending on key k only through constant-collapsing gates")
* The statement "every class whose gates all read key-k variables / constant classes dies" is the touch / Lemma Z (strategies c, d): it is an ORDINARY kill statement (collapse = const or copy of an input) and kill' adds nothing to it; its mass is <= w per key (T_k <= w by the XOR chain mask).
* "The residual outputs' cone avoids all masks of key k" is FALSE as phrased and not what kills: the masks of key k's variables die as T_k (<= w). The masks that die in the adversarial families
  are masks of the OTHER keys' variables sitting in the private cone of the extreme output (R1/R2), killed not by the constant but by losing their only consumer.
* So the best clean lemma is R1 (+ R0), whose gain over ordinary kill is exactly the private cone of the extreme output; it is independent of k, c (only of the side), hence an adaptive KEY choice cannot raise it, only the side.

## 2. Strategy by strategy
Allowances from the lead: w >= 1000, n >= n0 (any explicit), K ~ 10 sqrt(w) or 1000 n (note: with K = 1000n per key and w <~ 250 n the target a*w - K is negative, the allowance is then vacuous; the question is only meaningful for K <= c*w), amortised key step (average over keys, O(1) keys discarded).

| strategy | failing step (ordinary) | under kill' | proved (a,K) | goes through under allowances? |
|---|---|---|---|---|
| (b) extreme-output handles | closure of the extreme output forces nothing beyond the output bits (FC = w); XOR outputs merge into fan-out-1 masks | the handle's closure is the PRIVATE cone (R1). On masked families it is 11..176 >= 4w; on natural nets exactly w (no gain). Unproved dichotomy DICH decides it | a = 2 (R0); conditional a >= 4 only if DICH | No: bound is k-independent, so amortising over keys / discarding keys changes nothing; large w, K do not help the natural-net case (d = w) because there the kills must come from merges |
| (c) bit-by-bit peel | per bit marginal exactly 2 on the designated key (mask collision lemma false) | per bit marginal = max(ordinary, dead): designated key 2 + ~30 (adv_3_3_0, two_3_3_1), natural 8+1. But the dead mass appears only through d^(t), i.e. the private cone of the t-th extreme bit, and the intermediate prefix targets are the full outputs, so kill' of a prefix is NOT a residual-sorter statement: only the final bit has a clean residual | a = 2 | Amortisation would need "for all but K of the w bits marginal >= 4": same DICH per bit, not testable at w >= 1000 (adversaries built only to w = 3) |
| (d) averaging / exposure | reduces to exposure lemma (cheap key => others expensive); reader charging <= w per key (a <= 3) | exposure lemma HOLDS in data for kill': capped key 40..105 (two_*) / up to 290 (adv) vs other keys 253..578: the cheap key is not cheap under kill'. But as a proof it is R1 again (same k-independent source) | a = 2 (a = 2.5 for readers still needs disjointness from the sl_key_zero classes, unchecked) | Amortised readers: sum_k |T_k \ Z| >= (m w - 8w)/2 => (w/2)(1 - 8/n) per key, n >= n0 makes this w/2 - O(w/n0): gives a = 2.5, nothing more (ceiling 3 of reader charging holds for kill' too since readers are ordinary kills); K, w irrelevant |
| (e) joint (n,w) induction | key and layer kills not additive (double fixing synergy negative) | the telescoping part is valid for kill' (S' is again an SL family containing the smaller sorter, so N(S) >= M + kill') and the double-fixing synergy question disappears when targets are residual sorters; but the per-item sizes are the same 2n, 2w | Phi = 2nw (a = 2 + layer 2n) | No new source of kills |
| (f) GF(2) span | rank loss >= 4w wanted; outputs give only w | rank is a different invariant (R <= N); unmasking junk is exactly linear, so rank already sees through masks: rl on designated key 36..107 >> 4w | a = 2 proved; F1 unproved | Independent of kill'; F1 is the same open lemma; amortisation over keys would be natural for rank (sum of rl) but no counting proof of Sum_k rl >= 4nw found |
| (g) reduce to two keys | charges for a double fixing do not transfer to a single-key fixing (G1 false, -94) | kill' repairs the direction G0? NO: kill'(A,C) >= kill'(A) is false in general; but kill'(A | C fixed) counts classes dead in S|C that remain, again not deaths of S under A alone | none | No |

## 3. Does TS-A (layer-axis, `twosided.md` on lead/two-key) transfer to the key axis?
TS-A: kill_c >= |R u X u P_c| for Z_c = "all n top variables := c", X = the n top output classes (all constant, with the HARD value 1 for c = 1 on thr_n etc.), P_c = inputs forced by Lemma O (AND-type output at its active value forces BOTH inputs constant on Q_c; XOR type forces the later input non-new).
Key axis analogue: rho = (k := c^w) makes constant only the w extreme output bits, and each takes its ABSORBING value (AND = 0 under k := 0, OR = 1 under k := 1): Lemma O forces nothing (strategy b: FC = w), so P_c = empty and TS-A degenerates to |R u X| = 2w = sl_key_zero. Reason: a layer fixing sets n variables of n different keys so all n threshold outputs (also the hard ones thr_n under c = 1) are constant; a key fixing sets w variables of ONE key and only the two extreme ranks are constant.
So TS-A does not give more than 2w; its bound 2n+1 per layer also telescopes only to (2n+1)w = 2nw + w, the same order as the key step already proved. What does transfer (to kill', via kill' >= kill) is its proof method: counting classes forced dead by Lemma O; the key-axis analogue needs forcing from an easy (absorbing) value, which is exactly what is missing and what R1 replaces by "private cone".

## 4. Best provable
* (a, K, w0, n0) = (2, 0, 1, 2) (R0 = sl_key_zero), unchanged by kill'. With amortised reader charging a = 2.5 subject to the unchecked disjointness (strategy d).
* Conditional on DICH: a = 4 with K = O(1) per key, n0 = 3, w0 = 2, data margin >= 1.5x (min over stored families of max_{k,c} kill'_dce / (4w-2) = 3.2).
* Exact obstruction to a >= 4: a family with a one-gate private cone for both extreme outputs (d_c ~ w, true of natural nets) and some key whose ordinary kill is only ~2w. Neither is excluded by a local argument, and no data family has both; the natural nets get >= 17 from whole-comparator merges (a global, not local, phenomenon). Extending the adversary to this regime (masks built so that the extreme output shares its inputs: f_j = U op V, U,V fan-out >= 2) is the cheapest experiment that could refute DICH; kadv's masked AND/unmask gadgets always create fan-out-1 unmasking chains.

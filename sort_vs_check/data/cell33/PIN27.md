# PIN27: can the 27-class configuration (N = 27, W = 4) be pinned down?

Status: PAPER analysis, no Lean edits. Read: Cell33Exact, Cell33Readers, Cell33ThinMaskS, Cell33Eight (ThinMaskedOpen3
hypotheses), CheckerExact (Mask.Masked, Mask.TwoKill), EXACT.md, THINMASK.md section 4, and, after the coordinator
updates, Cell33FourInput.lean, Cell33Residual.lean and data/astra/six/README.md.

## 0. Short answer
* The facts on main plus the 3+3+1 accounting alone do NOT finish the exact case: every floor is met with equality, the
  tight steps (drop_set_tight) only say "the lifts are bijective", and extremal_three_three is a statement about the
  residual alone. Counting needs a finite or semantic input.
* The outside helper's finite input (four-input residual needs 8 classes, `FourInputLowerOpen`) DOES finish W = 4
  (N = 27), and gives 14 + 7(W-2) = 7W for W >= 2. It does NOT finish W >= 5. The one missing general statement is
  `MuxLowerOpen` (section 5): the same four-input fact at every width, with 6 replaced by the previous bound.

## 1. Derivation as far as pure counting goes (answer to (a))
Notation: S has N = 27, w = 2 (4-bit keys). S2 = S|top_i:=0 (24), S3 = S2|t:=0 (21), S4 = S3|t':=0 (20 = residual R).
Tower of seven-peels: 6 (W=1) -> 13 -> 20 -> 27. Every layer of an exact S is a tight 7-peel (widthStep_three_seven
gives 13, 20, 27 from 6; the target 28 is one more).
1. Step 1 (loss 3). Reader floor `readers_drop` gives loss >= |RK(top_i) u {min}|. With NoKill4, `three_readers` says
   |RK| >= 3 forces RK = {min, max, r} (exactly 3, because 4 readers would be a 4-kill): then K1 = RK is a tight kill
   set, and `drop_set_tight` says: med and every other class of S outside RK stays nontrivial and injective in S2.
   If |RK| <= 2, then K1 = RK u {min} (or the loss comes from non-reader merges, no structural K1 is given).
2. Step 2 (loss 3 = |KSet|, tight by lemma_K + zeroLoss): `drop_set_tight` with K2 = KSet = {AND_ab, OR_ab, g}: the
   other 21 classes of S2 survive injectively into S3. (KSet contains all two-variable classes; so S2 has at most one
   non-AND/OR two-variable class and then it is g.)
3. Step 3 (loss 1, tight): `drop_set_tight` with K3 = {g'}, g' = op(t',h) pure reader: S3 minus g' maps injectively and
   nontrivially onto S4; g' goes to h's class or to a constant. For an XOR-type mask `Thru` is vacuous (t' = g' xor h), so
   Masked is just "S3 contains a gate t' xor h".
4. Combining: the 20 classes of R are in bijection with S minus 7 classes K = {min, med, max, plus 4 more}: three top
   outputs (they become constant under all tops zero), the two x_i readers (or one reader and merging classes), g and
   the preimage of g'. Nothing in this is contradictory: it is exactly the 3+3+1 of EXACT.md.
5. extremal_three_three applies to R once it is viewed as a 9-bit family (emb0n, from peel_of_zero: N S' <= 20 and
   >= 20, so = 20). It gives NoKill4 for R, some top of R with loss exactly 3 and "every 7-peel leaves 13". Consistency
   with the step structure: yes, R then has its own 3+3+1 chain (20 - 7 = 13), and R' (13) has the one for 6. So an exact S
   forces an entire tower 27 -> 20 -> 13 -> 6 of tight 7-peels; each level is again in the 3+3+1 configuration. This is
   consistent, no contradiction from counting: R is not ExactMaskP (its size is 8W-4, the bound, not 8W-5), so
   IsolatedMaskOpenP says nothing about it, and the 20-class bound itself is proved by other means.
6. So the tower reduces the 27-class exclusion to the bottom: an exact S exists only if a 13-class 3x2 sorter family
   exists (R'). That is where finite checking enters (section 2).

## 2. The finite input (outside helper) checked at width two (w = 0)
Case split for a hypothetical 13-class 3x2 family S (3 keys, 2 bits; 6 variables):
* Some top fixing loses >= 4: `claimB8_kill` (stated for all w, so w = 0 fine) gives Peel 3 0 8 S: a 3x1 family with
  <= 5 classes, but SortFamBound 3 1 6 (sortFamBound_general, n=3, w=1: 2*3+3-3 = 6). Contradiction. VALID.
* All top fixings lose <= 2: `peel_eight_of_L8 l8Theta` (l8Theta is proved for ALL w, Cell33EightRest.lean:173): same.
  VALID. (Cell33FourInput.extremal_three_two_fourInput packages both: some (i,c) loses >= 3.)
* Otherwise a loss >= 3 top exists; dualise if c = true (N_dual, sl_dual, dualSort_wire as in Cell33FourInput). Then
  `two_data (w := 0)`: gives AND_ab, OR_ab in S2 and a non-symmetric class (index pos _ 1 exists since w+2 = 2);
  `last_two5_first` (arbitrary m) gives g and t; `three_le_card_KSet` gives |KSet| >= 3; `lemma_K` gives
  N(S3) + 3 <= N(S2). So N(S3) <= 13 - 6 = 7. VALID (this is `twoTopZero_loss`, which is proved).
* Remaining: S3 = two tops fixed (variables y, a, b, c); it contains, as members or atoms, the three low output wires
  (the top-bit outputs are atoms: 0, 0, y). With y = 0 they are AND3, MAJ3, OR3 of (a,b,c); with y = 1 they are
  (a AND b, a OR b, c). Truth-table columns on rows a + 2b + 4c + 8y: 0x8880, 0xeee8, 0xf0fe (as in the README).
  I recomputed the table independently: the outputs I encoded (low bit of min, middle, max of keys (a), (b), (c + 2y) with
  tops i, t zero) agree with the README table. Which keys carry the free top does not matter: the SAT instance is
  invariant under permuting inputs, and the dual case is the same function family dualised (N_dual).
* Class counting vs SAT gates. N counts nontrivial classes up to complement; trivial = constants and +-literals.
  Free negation: B2 has all 16 binary ops, so a class is realised by one gate whatever the polarity of its parents
  or of the output (a member and its complement cost one class). Constants and literals as parents give unary
  functions (constant or +-literal), so a first occurrence of a new nontrivial class needs two distinct nonconstant
  parents of distinct classes; hence <= 1 gate per class. So "at most 7 classes" is faithfully encoded as "at most 7 gate
  slots" with padding by constant gates. The outputs must be members or atoms (IsWire), exactly the "target present
  up to complement" of the SAT. The direction needed for Lean is: N(S3) <= 7 implies a 7-gate SAT model;
  that holds. VALID.
* Independent run of my own SAT (data in scratchpad, pysat/cadical, all 16 ops, inputs distinct earlier wires, outputs
  up to complement): 3-bit sorter (three outputs on 3 inputs) k=5 UNSAT, k=6 SAT (matches the 6 = SortFamBound 3 1 6);
  the four-input function: k=8 SAT, k=9 SAT. k=7: UNSAT (section 6).
* Why exactly 7: 13 - 3 - 3 = 7. Why the three outputs must be members: wires. Why not 6+1 (the older 7): the old
  argument only gave N(S3) >= 7 (six for the y=0 sorter plus one for y by drop_one); the SAT says 8 = 6 + 2, i.e. TwoKill.

## 3. (2) from "no 13-class 3x2 family" to the 20-class 3x3 case
Yes. Cell33FourInput.sortFamBound_three_two_of_fourInput : FourInputLowerOpen -> SortFamBound 3 2 14. Then
`widthStep_three_seven` (WidthStep 3 7, general) gives SortFamBound 3 3 21 and SortFamBound 3 4 28. A 20-class 3x3
family is excluded either directly (21 > 20) or through extremal_three_three: its 7-peel is a 3x2 sorter family
(Peel gives T, G with IsSort G, SL T, wires) with N = 13, which does not exist. The N = 27 case at W = 4 contradicts
28: ExactMaskP 2 S is impossible (hs : N S = 8*4 - 5 = 27 < 28). So IsolatedMaskOpenP ExactMaskP holds vacuously for
w = 2.

## 4. (3) Propagation to all W: what the base 14 gives, and what it does not
Bounds: B(2) = 14, B(3) = 21, B(4) = 28 (= 8*4-4), B(5) >= 35 (< 36 = 8*5-4), B(W) >= 7W; 7W < 8W - 4 iff W > 4.
Exact-size analysis at W >= 5: ExactMaskP w S says N = 8W - 5 with only the *old* previous bound 8(W-1) - 4. Using the
new bounds, N >= 7W is far below 8W - 5 for W >= 6 and equal to 8W-5 = 35 at W = 5. At W = 5 the tower is tight all
the way down: 35 -> 28 -> 21 -> 14, so an exact S at W = 5 forces a 14-class 3x2 family, which the new bound allows
(the four-input residual has exactly 8 classes: 14 = 3 + 3 + 8, the 8-gate witness exists). At W = 6, N = 43 =
7W + 1 gives a 3x2 family of 15 classes at the bottom, etc.: in general an exact (or any 8W-5) family has
a (W+9)-class width-two layer after 7-peels, so the bottom only becomes harder to exclude for larger W, not easier.
Hence an induction from the base 14 with slope 7 cannot reach slope 8: the base excludes finitely many W.
Re-doing the "seven-peel is tight" argument with offset (bound 8W - 3 for W >= 3) is the same self-similar
configuration (3+3+1 with offset), so it does not terminate by itself either.

## 5. The ONE missing statement (all widths)
The proof for W = 2 used: after two tops are zero, the residual family has at least (bound for the previous width) + 2
classes. The four-input SAT checks exactly this at w = 0 with bound 6 (8 = 6 + 2). The general statement, with no
masking hypotheses and no exact-size assumption:

```
-- Cell33FourInput.twoTopZero generalised to 3 * (w + 2)
noncomputable def twoTopZeroW {w : ℕ} (S : Finset (BF (3 * (w + 2)))) (i j : Fin 3) :
    Finset (BF (3 * (w + 2))) :=
  (S.image (precomp (upd (pos i 0) false))).image (precomp (upd (pos j 0) false))

/-- OPEN.  Two tops zero cost at least two more than the previous sorter bound. -/
def MuxLowerOpen : Prop :=
  ∀ (w B : ℕ), SortFamBound 3 (w + 1) B →
    ∀ (S : Finset (BF (3 * (w + 2)))) (F : (Fin (3 * (w + 2)) → Bool) → Fin (3 * (w + 2)) → Bool),
      IsSort F → SL S → (∀ p, IsWire S (fun z => F z p)) →
      ∀ i j : Fin 3, i ≠ j → B + 2 ≤ N (twoTopZeroW S i j)
```
Equivalently (contrapositive form for the exact family): in S3 = twoTopZeroW S i j, which contains the mux-sorter
outputs (min/med/max low outputs: sorter of the three keys when y = 0, (AND, OR, single) of the lows when y = 1, with
tops (0, 0, y)), fixing y := 0 loses at least 2 classes (Mask.TwoKill y false S3, or loss >= 2 via mask drop plus
one more death), and S3|y:=0 contains a sorter of (w+1)-bit keys, so it has >= B classes.

Why it finishes: with generalisations (all lemmas used in extremal_three_two_fourInput and twoTopZero_loss are stated for
all w except `two_data (w := 0)`, which is already general in w, and the index `pos _ 1 : Fin (w+2)`; only the type
`BF (3*2)` and `IsSort (n:=3) (w:=2)` are w-specific there):
1. `twoTopZero_loss` general w: loss >= 3 top gives j with N(twoTopZeroW S i j) + 6 <= N S.
2. Case split (claimB8_kill / peel_eight_of_L8 l8Theta / dual) as in `extremal_three_two_fourInput`.
3. Then N S >= 6 + B + 2 = B + 8, i.e. `WidthStep 3 8`-type step: SortFamBound 3 (w+1) B -> SortFamBound 3 (w+2) (B + 8),
   giving `WidthStep3Lin` at once (8W - 4 from W = 2: B(2) = 14 > 12, then 14 + 8 k).
   This bypasses ThinMaskedOpen3P / IsolatedMaskOpenP entirely; IsolatedMaskOpenP ExactMaskP follows (isolatedMaskSmall_iff_exact).
Truth: w = 0, B = 6: 8 (SAT, 8-gate witness) so true. Data: thinmask.out min conclusion kill 9 / 11 (needs 5) and
TwoKill in all instances, consistent. A proof for general w has the same difficulty as isolated mask without the
extra hypotheses (single reader of y, sorter output structure).
If one only wants the exact case: restrict to B = 8(w+1) - 4 and N S = 8(w+2) - 5, then MuxLowerOpen is needed only for
the S3 coming from ExactMaskP (equivalent to IsolatedMaskOpenP ExactMaskP as shown).

What Lean pieces are needed for the base (already done on main, apart from the SAT): FourInputLowerOpen (8 <= N(twoTopZero S i j)
for width two) needs (i) a semantic lemma: for IsSort F with w = 0 and two tops zero the three low outputs
(pos j 1) restrict to the three columns (needs new reasoning about IsSort at 2-bit keys, 16 cases; decide after
unfolding), (ii) a combinatorial lemma "any SL family on four variables containing these three columns has >= 8
nontrivial classes up to complement" (finite; Lean proof by a certificate checked with decide is heavy, `native_decide`
adds an axiom), (iii) the translation from N of an SL family to gates (parents of a new class are two distinct nonconstant
classes; absorb signs), as in the README.

## 6. SAT cross-check of k = 7

Independent encoding (own script, not the helper's): inputs y,a,b,c; k gates, each with two distinct earlier wires (ordered),
a free 4-bit truth table; each target must equal some wire or its complement. Results: sorter of 3 bits: k=5 UNSAT, k=6 SAT
(sanity); the three four-input columns: k=7 UNSAT, k=8 SAT, k=9 SAT. So the 7-vs-8 claim is confirmed independently
(CaDiCaL via pysat; no proof checking on my side, the helper reports a checked RUP trace).

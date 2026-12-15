# Induction catalogue: the gadgets behind the proved steps

Scope: documentation only. Everything below was read off the Lean sources on `lead/k8-column`
(`sort_vs_check/SortVsCheck/`); nothing here is a new proof. Statements marked "data" rest on
Python searches, not Lean.

Conventions. `S` is a straight-line (SL) family of Boolean functions, `N S` its number of
non-trivial classes up to complement, `F` a sorter (`IsSort F`), `IsWire S` = "is an atom or a
member". `SortFamBound n w B` = every SL family containing the outputs of an `n`-key `w`-bit sorter
has `N ≥ B`. A "kill" is `N S - N(S | restriction)`. The checker costs `(n-1)(4w-3)+(n-2)`,
i.e. `4(n-1)` per bit and `4w-2` per key.

Two axes of induction, both reduce to "fix variables, count dead classes, recurse on a smaller
sorter":

* width axis: fix a LAYER BIT (the top bit of all `n` keys), residual family contains a
  `(w-1)`-bit sorter (`Lift.WidthStep n c`);
* key axis: fix a KEY (all `w` bits of one key to `0`), residual family contains an `(n-1)`-key
  sorter (`KeyZero.sortFamBound_succ`; open generalisation `KeyStep*`).

## 0. The one base case and the +1 steps

There is one genuine finite base case for each family of rows; everything else is `+c` per step.

| Axis | Base (proved) | Step (proved) | Result |
|---|---|---|---|
| width, `n = 2` | `SortFamBound 2 2 7` (`sortFamBound_two_two`, `Tiny/Sort22.sort22_N`, exhaustive search by kernel) | `WidthStep 2 4` (`widthStep_two_four`) | `4w-1` |
| width, `n = 3` | `SortFamBound 3 1 6` (`sortFamBound_general`, 3-key one-bit, `OneBitBetter`) | `WidthStep 3 7` (`widthStep_three_seven`) | `7w-1` |
| width, `n ≥ 4` | one bit: `3n-3` (`BlockZero.sl_one_bit_better`) | `WidthStep n (2n)` (`widthStep_layer`) | `2nw+n-3` |
| key, `n ≥ 2` | the `n = 2` row | `sortFamBound_succ`: `+2w` per key | `4w-1 + 2w(n-2)` |

So "base + width step" is really three chains (n = 2, 3, general) and one orthogonal chain along n.
`SortFamBound` is a family bound, hence a circuit bound (`size_of_sortFamBound`).

## 1. Shared infrastructure (used by every step)

| Gadget | Lean name (file) | Says |
|---|---|---|
| class count under restriction | `precomp`, `N`, `norm`, `Triv` (`Threshold.lean`, `TwoKey.lean`) | classes up to complement; restriction = precomposition with an atom-valued map |
| `drop_set` | `drop_set` (`TwoKey.lean:75`) | a set `K` of classes, each becoming trivial under `e` or merging with a class outside `K`, costs `|K|`. Every kill count below is an instance. |
| `N_cmp_le` | `TwoKey.lean` | a restriction never creates classes |
| `first_bad` | `first_bad` (`TwoKey.lean:155`) | for a gate-closed property `P` containing constants, the first non-trivial member without `P` reads a variable `t` (`¬P(t)`) and collapses (trivial, or merges with a `P`-class) under `t := c` for BOTH `c`. |
| image-commutes | `image_upd_comm` (`ManyKey.lean`) | order of fixing two variables is irrelevant |
| SL / wire transport | `sl_cmp`, `isWire_cmp` | restricting a family keeps it an SL family containing the restricted outputs |
| width recursion | `emb0`, `emb0n`, `lowSort`, `IsSort.lowSort` (`TwoKey`, `ManyKey`) | all top bits `:= 0` turns a `w+1`-bit sorter's outputs into a `w`-bit sorter's outputs (shifted) |
| key recursion | `embK`, `dropMin`, `IsSort.dropMin`, `sl_key_zero` (`KeyZero.lean`) | last key `:= 0^w` turns an `(n+1)`-key sorter into an `n`-key sorter (the zero key is the minimum and is output first) |
| duality | `dual`, `sl_dual`, `N_dual`, `isWire_dual`, `N_image_upd_dual`, `IsSort.dualSort`, `peel_dual` (`Cell33L7.lean`) | `f ↦ ¬f∘¬` preserves SL, `N`, trivial classes, sends `t:=c` to `t:=¬c`, and sends a sorter to the order-reversed sorter. Gives `c = 1` from `c = 0`. |

Property of sorting used by the infrastructure: output is a rearrangement of the input keys,
sorted by key value (`IsSort`); recursion uses that a key whose top bit(s) is `0` is smaller than
any key with top bit `1` (prefix-causality / lexicographic structure), and that the all-zero key is
a minimum.

## 2. Gadget catalogue

For each gadget: (what) / name+file / hypotheses / classes gained / generic in n, in variable kind /
stops scaling / property of sorting used.

### G1. Forced top outputs (thresholds): `IsSort.top_and`, `IsSort.top_or`, `IsSort.top`

* Name/file: `IsSort.top`, `IsSort.top_and`, `IsSort.top_or`, `card_zero`, `zero` (`ManyKey.lean:198-330`);
  3-key instances `topA`, `topO`, `topM` (`Cell33ThetaK.lean`).
* Hypotheses: `F` a sorter; some top bits fixed to 0 by `zero R` (the rest free).
* What it gives: the top bit of output key `n-|R|` is the AND of the free top bits; the top bit of the
  last output key is their OR (in between, thresholds). So AND/OR/MAJ of the free top bits are WIRES
  of any family (non-trivial, pairwise distinct when `≥ 3` free tops; `thr_ne32` etc.).
* Classes: these are the "output classes" that die when a free top bit is fixed to the absorbing
  constant: 1 per fixing for AND (resp. OR) at `m ≥ 3`; 2 (AND, OR) once `m = 2`; 3 (A3, M3, O3) for the
  full three tops.
* Generic: all `n`; only for the LAYER axis (top bits of all keys). Not usable on the key axis.
* Stops: only thresholds of the tops are forced; lower output bits are comparisons of keys, and these
  can be hidden behind masks (G6). So gain ≈ number of distinct threshold classes ≤ n per layer.
* Sorting property: top output bits are symmetric monotone threshold functions of the tops
  (symmetry under key permutation + monotonicity + counting of zero-top keys).

### G2. Readers die: `reader_drop`, `reader_drop_indep`, `kill_g` (`Masked`)

* Name/file: `reader_drop`, `reader_drop_indep` (`Cell33L7.lean:38,87`); one-gate form `Mask.kill_g`
  (`CheckerExact.lean`). Paper name: touch lemma (Lemma T, `data/keyfix/ALLFIX.md`; Lemma 1 of
  `data/layermenu/WHY.md`; B3 of `data/cell33/PROOF.md`). There is no Lean declaration `contr_drop`
  or "touch"; that is a data-side name for the same count, realised by `drop_set` + `reader_drop`.
* Hypotheses: a set `D` of classes, each with a member `f` that is trivial under `t := c`, or reads
  `±t` directly, `f = op(b ⊕ t, w)`, with `w` trivial, or its class outside `D`, or in `D` of lower rank
  `lvl`.
* Classes: `|D|`. Every gate that reads the fixed variable collapses onto its other input, so
  distinct readers cost distinct classes.
* Generic: all `m` (arbitrary variable count), any variable kind (layer bit or key bit). Used for
  layer bits in `claimB_readers`; for key bits only in the abstract form (`kill_two`).
* Stops: a fan-out-1 masking chain `P_i = P_{i-1} ⊕ v` gives each variable exactly one reader, so
  `|D| = number of variables touched`, and the same readers are reused by every output (data:
  `keyfix/ALLFIX.md` touch lemma; `keystep/PROOF.md` ledger item 1: `T_k = w` for a chain).
  Rate: 1 per variable.
* Sorting property: only that every input variable must feed some gate. No sorting-specific
  property at all (this is pure circuit structure).

### G3. Contraction onto the other wire: `kill_two`, `step2`, `count_step`

* Names/files: `kill_two` (`KeyZero.lean:57`); `step2` (`ManyKey.lean:75`), `count_step`
  (`Threshold.lean:266`), `stepA`, `stepB`, `lemma_K` (`TwoKey.lean`, `TwoKeyFive.lean`).
* Hypotheses: `kill_two`: a non-trivial `f0 ∈ S` depending on `t` that becomes constant when `t := 0`,
  and a second non-trivial member outside `f0`'s class that depends on `t`; conclusion `+2`.
  `step2`: `|T| ≥ 3` free top bits, `AND_T ∈ S`; conclusion: some `t ∈ T` with `+2` (the AND, plus the
  first gate depending on a free top bit, found by `first_bad` with `P` = "independent of all of `T`").
  `count_step`: one output class `t` becomes trivial, one gate `g` collapses (Threshold, one-bit).
* Classes: exactly 2 per fixed variable; each pair = (a forced output that becomes constant) +
  (the first gate that touches the variable, which contracts onto its other input).
* Generic: all `n`; works for a layer bit (`step2`) AND for a key bit (`kill_two`, the forced
  constant output is "bit `j` of the smallest key", `KeyZero.step_kill`).
* Stops: "2 per variable". The first gate is distinct from the forced output, but a third dead class
  would need a second forced output or a second first-reader. A fan-out-1 mask makes the first reader
  the ONLY dependent gate (`Masked`, G6), so nothing further dies. Hence capped at 2/variable:
  `2n` per layer, `2w` per key.
* Sorting property: key axis: the minimum output key is `≤` every key, hence its bit `j` is `0` once
  the last key has prefix `0^j 0` (`IsSort.bit_zero_of_one`, `zp_iff_rank`: prefix-causality of
  outputs); the second-smallest output bit depends on `t`. Layer axis: the AND/OR forced outputs (G1).

### G4. Multi-bit prefix zeroing and the key step: `kill_zeros`, `kill_all`, `sl_key_zero`, `sortFamBound_succ`

* Name/file: `step_kill`, `kill_zeros`, `kill_all`, `sl_key_zero` (`KeyZero.lean:293,433,484,565`);
  `sortFamBound_succ`, `sortFamBound_iter`, `sortFamBound_of_two` (`:584-602`).
* Hypotheses: `n ≥ 2`; `S` contains the outputs of an `(n+1)`-key sorter. Fix last key's bits
  `c_0, c_1, …` to `0`, MSB first.
* Classes: 2 per bit (G3 applied to `t = c_j`), total `2w`; residual family contains `dropMin F`, an
  `n`-key sorter. So `SortFamBound n w B ⇒ SortFamBound (n+1) w (B+2w)`.
* Generic: all `n ≥ 2`, all `w`. Variable kind: KEY bit (the bits of one key).
* Stops: `2w`, half the checker's `4w-2` per key. `data/keyfix/TWOSIDED.md`: ONE family caps one
  designated key at exactly `2w` under BOTH `k := 0^w` and `k := 1^w` (data: `(3,2)` 4/4, `(3,3)` 6/6,
  `(4,2)` 4/4, built by masked generators, checked by `verify_sl.py`); `data/keyfix/STRATEGIES.md`
  summarises seven strategies, all failing; the decisive conclusion is that no lemma about a FIXED
  key, with either choice of constant, can exceed `2w`; the key must be chosen adaptively. See also
  `data/keystep/PROOF.md` (ledger) and `data/keystep/CENSUS.md` (death sets for `0` and `1` are not
  disjoint; each is `≥ 2w`).
* Sorting property: prefix-causality plus order (zero key is the minimum, outputs sorted), and that
  removal of the minimum output leaves a sorted list of the remaining keys. Symmetry under key
  permutation is used only to say "which key is zeroed" is WLOG (the SL family is symmetric after
  zeroing); the two-sided cap shows the choice of key/constant is exactly what the proof does not use.

### G5. Last two free variables: `last_two`, `base_two`, `step4`, `last_two5`, `claimB_zero_k`

* Names/files: `last_two` (`ManyKey.lean:152`), `step4` (`TwoKey.lean:490`), `base_two`
  (`Cell33L7.lean`), `last_two5`, `claimB_zero_k` (`Cell33Eight.lean`), `lemma_K` / `step5_of_K4` /
  `step5_of_unmasked` (`TwoKeyFive.lean`).
* Hypotheses (`last_two`): two free variables `x ≠ y`, `x∧y ∈ S`, `x∨y ∈ S`, a non-trivial member not
  symmetric in `(x,y)` (`Sym2`), and a member still depending on the second variable after the first
  is fixed.
* Classes: 4 (AND, OR, first non-symmetric gate `g`, plus one when the second variable goes);
  `last_two5` gives 5 provided `|KSet| ≥ 4` or the residual is not masked.
* Generic: any `n` (the other keys are inert), layer bit only. Hypotheses `hex`, `hx`, `hy` are
  witnessed by the SECOND output bit (`IsSort.low_dep`, `IsSort.low_nonsym`, `ManyKey.lean:389,444`),
  so it needs `w ≥ 2`.
* Stops: the fifth class is blocked by the "thin masked" shape (G6): `TwoKeyThinMaskedOpen`
  (`TwoKeyFive.lean:301`) for two keys, `ThinMaskedOpen3` (`Cell33Eight.lean`) for three keys.
  Without the premise "single fixing kills ≥ 3" `ThinMaskedOpen3` is FALSE (blockzero masked sorters
  `sorter_3_3_1/2`, noted in `Cell33Eight.lean`).
* Sorting property: the second output bit is not symmetric in the two tops (tie-break by lower bits
  `a_j` under `(0,1)`, `b_j` under `(1,0)`): a non-symmetric output. Needs a tie: `2^w' > n`-type room
  (`data/cell33/PROOF.md` §10).

### G6. Masking dichotomy: `Mask.masking_dichotomy`, `Masked`, `Masked.drop_one`

* Name/file: `masking_dichotomy`, `Masked`, `Masked.drop_one`, `mask_inv`, `kill_g`, `StrictMasked`
  (`CheckerExact.lean:146-432`); used by `step5_of_unmasked`, `last_two5`, `ThinMaskedOpen*`.
* Hypotheses: SL family, a non-trivial gate depends on `t`.
* Conclusion: either fixing `t := c` kills 2 classes, or the family is `Masked` at `t`: a gate
  `g = op(t, h)` with `h` independent of `t`, every non-trivial dependence on `t` goes THROUGH `g`
  (`Thru`), and `g` is the only dependent class or does not become constant. A masked family still
  loses exactly 1 class (`drop_one`).
* Classes: 2 or (masked) 1.
* Generic: all `m`, all variable kinds. It is the dichotomy that explains every obstruction: a
  sorter can be computed with `x ⊕ v` masks (v a function of other variables) hiding the true
  comparison values; only outputs have to be unmasked.
* Stops: it IS the obstruction: masked families (data/blockzero, generators `mask.py`, `sorter.py`)
  attain `2n` per layer exactly at `(4,3)` (`LayerLoss 4 9` false) and `2w` per key (TWOSIDED).
* Sorting property: none. The masking shape is a property of circuits, not of sorting; the only
  sorting input is that outputs are wires, so unmasking costs ≥ 1 gate per output and nothing else
  has to be unmasked.

### G7. First bad / Fac: `first_bad`, `Fac`, `exists_nonfac`, `FacG`, `first_nonfac`

* Name/file: `first_bad` (G-infra); `Fac`, `exists_nonfac` (`Threshold52.lean:270`),
  `exists_nonfac3` (`Cell33ThetaC.lean:111`), `FacG`, `facG_op`, `xor_reader` (`Cell33ThetaE.lean`),
  `first_nonfac` (`Cell33ThetaD.lean:115`).
* Hypotheses: a property `Fac_G` closed under all binary ops, containing constants and every literal
  except the variable being read; the family contains outputs that are not `Fac_G`.
* Conclusion: the first non-`Fac` member is a reader of the fixed variable and a distinct class from
  the first reader (`s2`, `s3` in `data/cell33/PROOF.md` §2.1). Used to show: a singleton reader is
  XOR-type (S2), no gate reads two top literals (S3).
* Classes: contributes the 3rd/4th distinct reader in Claim B and the structural classification in
  THETA (does not itself add kills, it excludes AND-type readers).
* Generic: needs ≥ 3 tops (`exists_nonfac` is stated for `m+3` variables, thresholds `thr 1`, `thr 2`);
  fails for `n = 2` where AND2 is itself an output (`PROOF.md` §8). Layer-bit only in the form
  written.
* Stops: it classifies readers; XOR-type readers (`s ⊕ v`) satisfy Fac vacuously, so the XOR case
  falls to Lemmas O/U (G8, G9).
* Sorting property: the three top outputs are distinct thresholds `thr 1, thr 2, thr 3`; no 2-variable
  gate `G(x,y)` can reproduce both `thr 1` and `thr 2` (symmetry + threshold structure).

### G8. Forced outputs on both subcubes: Lemma O (`lemmaO`)

* Name/file: `lemmaO` (`Cell33ThetaF.lean:77`), `LemOA`, `LemOB`, `deg_bad`, `wclass`.
* Hypotheses: a member `g_i` of the normalised derivation with `g_i ≡ c` on `Q_c` (all tops `= c`),
  reading no top literal.
* Conclusion: either (AND type) both inputs are earlier members constant on `Q_c`, distinct and not
  outputs, or (XOR type) `g_i = g_u ⊕ k ⊕ W'` with `u` non-new on both sides and `W'` constant
  whenever `g_u` is.
* Classes: supplies the 7th class beyond `X ∪ R` (the first top output's inputs).
* Generic: stated for `|T| = 3` tops. Paper version extends to n ≥ 3 (`PROOF.md` §8, not formalised).
  Layer bit.
* Stops: contributes at most one extra class per output; `EIGHT.md` §3 shows the 8th requires using
  both inputs plus a pigeonhole on three outputs (`L8Theta`, open).
* Sorting property: the top outputs are constant on one of `Q_0`, `Q_1` (A3 is 0 on `Q_0`, O3 is 1 on
  `Q_1`); AND/OR-type gates are the first outputs.

### G9. Unmasking: Lemma U (`lemmaU`)

* Name/file: `lemmaU` (`Cell33ThetaG.lean:80`), `xor_reader`, `rX`, `IsR`.
* Hypotheses: `HSmall` (no single top fixing kills 3), `r` a singleton XOR reader constant on `Q_c`.
* Conclusion: the mask `v_s` (the other input of the reader) is also constant on `Q_c`, and the
  chain descends to a class `j < r`, constant on `Q_c`, not a reader and not in `X`. So each XOR
  reader forces a distinct constant class below it.
* Classes: 3 (one per top) in THETA0; with `X` (3 outputs), 6 static, +1 by Lemma O = 7.
* Generic: three tops; same chain argument should extend to `n` tops giving `2n` static (`PROOF.md` §8).
* Stops: gives static count `2n` (outputs + XOR readers); beyond that an `(2n+1)`-st from Lemma O.
  Ratio `(2n+1)/(4n-4) → 1/2` (`PROOF.md` §12): the mechanism loses ground as `n` grows.
* Sorting property: top outputs depend on all three tops (flip lemmas `flipX`, `B5X`: flipping `s`
  changes `s ⊕ A3` etc.); thresholds are non-constant in each top.

### G10. Claim B peel: `claimB_zero`, `claimB_kill`, `claimB_readers`, `claimB_kill_k`

* Name/file: `claimB_zero`, `claimB_kill` (`Cell33L7.lean`), `claimB_zero_k`, `claimB_kill_k`,
  `claimB8_kill`, `peel_three_of_two` (`Cell33Eight.lean`).
* Hypotheses: fixing a single top bit `pos i 0 := c` kills `≥ k` classes (e.g. `|R_t ∪ {a_c}| ≥ 3`
  by `reader_drop`).
* Conclusion: the full top layer peels with kill `k + 4` (the 4 from `base_two` on the other two
  tops), residual contains a `(w-1)`-bit 3-key sorter (`Peel 3 w (k+4) S`). `c = 1` via `peel_dual`.
* Classes: 3 + 4 = 7 (`k = 3`); `k = 4` would give 8 (`claimB8_kill`).
* Generic: `claimB_kill_k` is for `n = 3`; paper form `3 + 2(n-3) + 4 = 2n+1`.
* Stops: both branches of the case split stop at exactly 7 (`PROOF.md` §11): Claim B at 3 + 4; THETA at
  6 static + 1.
* Sorting property: G1 (thresholds) for the forced output, `last_two` (G5) for the final 4, duality
  (G11) for `c = 1`.

### G11. Duality: `dual`, `peel_dual`, `IsSort.dualSort`

* Name/file: `Cell33L7.lean:84-390`.
* Hypotheses: none beyond SL.
* Gain: halves the case analysis (`c = 1` from `c = 0`). Used in `widthStep_three_seven`
  (`cell33Theta`), `claimB_kill`, `peel_eight_of_L8`.
* Generic: all `n`, all `w`, both axes.
* Stops: does not add classes. It also shows why the key axis is stuck: the dual of "zero key" is
  "all-ones key", and TWOSIDED shows a single family can defeat both simultaneously.
* Sorting property: min ↔ max duality under complement (`¬`-and-reverse is a sorter).

### G12. The assembled theta peel: `Theta.theta_kill`, `theta0`, `theta1`, `cell33Theta`

* Name/file: `Cell33ThetaA`…`Cell33ThetaK`, `Cell33Theta.lean`. Contents by file: A normalised
  derivations and `kill_of_nonnew`; B contexts `Zc`, `ConstOn`, `Rd`, `FirstDep`; C facts on the three
  top outputs; D readers (S1–S4, `HSmall`, `classify`); E singleton readers are XOR-type (S2,
  `FacG`); F Lemma O; G Lemma U; H `theta0`; I `exists_q`; J `theta1`; K `topA/O/M`.
* Hypothesis (`HSmall`): no single top fixed to a constant kills 3 (otherwise G10).
* Conclusion: some `c` with `|I| = 7` non-new indices under `Zc`; with `peel_of_zero`/`peel_dual`
  this is `Cell33Theta`, hence `widthStep_three_seven`.
* Generic: hard-wired to three tops (`TtS w`, `card = 3`, `triple`, `card_seven`). No `n`-generic
  version in Lean.
* Sorting property: top outputs are `{AND3, MAJ3, OR3}`; their pairwise distinctness and
  dependence on each top; first-output structure (`iA`, `iM`, `iO` distinct indices).

### G13. The width step by plain layer peeling: `layer`, `widthStep_layer`, `sl_many_key`

* Name/file: `layer` (`ManyKey.lean:530`), `widthStep_layer` (`Cell33.lean:20`),
  `sl_many_key`, `many_key_lower_bound`.
* Mechanism: fix top bits one key at a time to `0`. While `m ≥ 3` free: G3 `step2` (+2). At `m = 2`:
  G5 `last_two` (+4). Total `2(n-2)+4 = 2n`.
* Generic: all `n ≥ 2`, all `w ≥ 2`; layer bit only. This is the only step proved generic in both
  `n` and `w`.
* Stops: `LayerLoss 4 9` is false (`BlockZero.lean`, masked sorter of 4 keys × 3 bits loses 8 = `2n`
  when the four top bits are zeroed), so no argument counting only classes lost when top bits are
  zeroed beats `2n` at `n = 4` for that constant. Needed: `4(n-1)`.
* Sorting property: G1 (thresholds), second-output non-symmetry (G5), prefix-causality (recursion).

### G14. Two-key width step: `step4`, `twoKeyN_succ`, `widthStep_two_four`

* Name/file: `step4` (`TwoKey.lean:490`), `twoKeyN_succ` (`TwoKeyLift.lean`), `widthStep_two_four`
  (`TwoKeyWidth.lean:33`), `IsSort.eq_sort2` (a two-key sorter IS `sort2`).
* Mechanism: `stepA` (+3 at the first top: AND, OR, first non-symmetric gate) + `stepB` (+1 at the
  second). `n = 2` is the case `m = 2` of G13, so the layer step IS the 4 of G5.
* Classes: 4 per bit pair (matches the checker's `4(n-1) = 4` at `n = 2`).
* Stops: fifth class blocked by `TwoKeyThinMaskedOpen`; with it `5w-3`.
* Sorting property: the outputs are `(min, max)`: AND/OR tops (threshold/monotone) and non-symmetric
  low outputs (selected by comparison).

### G15. Conditional steps

* `widthStep_three_eight_of H1 H2` (`Cell33Eight.lean:356`): peel at 8 for three keys given
  `ThinMaskedOpen3` and `L8Theta`. Case split `peel_eight_of`: kill ≥ 4 at one top (`claimB8_kill`,
  proved) / kill ≥ 3 at one top (`last_two5` + `ThinMaskedOpen3`) / all single kills ≤ 2 (`L8Theta`).
* `last_two5`, `lemma_K`, `three_le_card_KSet`, `step5_of_K4`, `step5_of_unmasked`: proved five-kill
  step, except the thin masked case.
* `widthStep_two_five_of_open` (`TwoKeyFive.lean:356`), `twoKeyN_succ5_of_open`: with
  `TwoKeyThinMaskedOpen`, two keys cost `5` per bit (so `5w-3`).
* KeyStep conditionals (`KeyStep.lean`, `Induction.lean`): `KeyStep w`, `KeyStepStrong c`,
  `KeyStepLin a K w0 n0`; `sortFamBound_of_three_step`, `sortFamBound_of_lin`,
  `strictSeparation_of_keyStepStrong`, `strictSeparation_all_of_strong`,
  `strictSeparation_of_lin_four` (a = 4, K ≤ 2), `sorter_ratio_of_lin_five` (a = 5, K = 8, w0 = 16:
  `17|C| ≤ 16|S|` for `n ≥ 12`, `w ≥ 16`, base is the PROVED `6w` three-key bound).
* Arithmetic (`keyStep_arith`): from row 3 `8w-4` (checker `+1`), `c(w) = 4w-2` keeps margin exactly
  1 for every `n`; `K = 3` loses 1 per key.

## 3. Rate summary: kills per fixed variable

| Gadget | Axis (variable kind) | Variables fixed | Classes | Per variable |
|---|---|---|---|---|
| G3 `step2` | layer bit, `m ≥ 3` free | 1 | 2 | 2 |
| G5 `last_two` | layer bit, last 2 | 2 | 4 (5 conditional) | 2 (2.5) |
| G13 layer | layer, all `n` tops | `n` | `2n` | 2 |
| G12 theta / G10 claimB | layer, `n = 3` | 3 | 7 (8 conditional) | 2.33 (2.67) |
| G14 two keys | layer, `n = 2` | 2 | 4 (5) | 2 (2.5) |
| G4 key zero | key bit | `w` | `2w` | 2 |
| checker (for scale) | | | `4(n-1)` per layer, `4w-2` per key | ≈ 4 |

Everything proved is "about 2 per fixed variable". The checker pays about 4 per input variable.
The proved sorter slope is therefore half the checker's; the separations obtained come from
additive constants (base cases), not from slope.

## 4. Induction structure: proved vs needed

| Step | Statement | Proved value | Needed value | Open Prop / blocker |
|---|---|---|---|---|
| Base `n = 2` | `SortFamBound 2 2 B` | 7 (exact) | 7 | none (`sort22_N`) |
| Base `n = 3`, `w = 1` | `SortFamBound 3 1 B` | 6 | 6 | none |
| Base `n ≥ 3`, `w = 2` | `SortFamBound n 2 B` | `5n-3` (`sortFamBound_general`) | checker `6n-7`; `5n-3` beats it only for `n = 3` | none named; this is why the n axis needs `strictSeparation_of_two_bit` (width step `> 4(n-1)`) or a key step |
| Width step `n = 2` | `WidthStep 2 c` | 4 | 4 (checker slope; margin 2 from base) | none for separation; `TwoKeyThinMaskedOpen` for 5 |
| Width step `n = 3` | `WidthStep 3 c` | 7 (`widthStep_three_seven`) | 8 (`strictSeparation_three_of_step`) | `ThinMaskedOpen3`, `L8Theta` (give 8) |
| Width step `n ≥ 4` | `WidthStep n c` | `2n` (`widthStep_layer`) | `4(n-1)` (`strictSeparation_add`) | no named Prop; `LayerLoss n c` false for `n = 4, c = 9` |
| Key step | `SortFamBound (n+1) w (B + c(w))` | `2w` (`sortFamBound_succ`) | `4w-2` | `KeyStep w`, `KeyStepStrong (4w-2)`, `KeyStepLin 4 K 2 3` with `K ≤ 2`; `a = 5` tolerates any K |
| Combined | `StrictSeparation n w` | `n = 2` all `w`; `(3,3)` (`strictSeparation_three_three`); `w = 1, 2` all `n` | all `n ≥ 3`, `w ≥ 3` | `strictSeparation_open` (`Open.lean`) |

Conditional chains: `strictSeparation_all_of_strong` (KeyStepStrong (4w-2) + `ThinMaskedOpen3` +
`L8Theta`) closes all `n ≥ 3`, `w ≥ 2`; `strictSeparation_three_all_of` (the two row-3 Props) closes
`n = 3` all widths; `KeyZeroSep` closes `(3,8)` from `SortFamBound 2 8 44`.

Obstruction data. Width axis, `n = 3`: `data/cell33/PROOF.md` §11 (both branches stop at exactly 7:
Claim B = 3 + 4, THETA = 6 static + 1), §12 (`(2n+1)/(4n-4) → 1/2`; the mechanism loses ground as `n`
grows; many keys would help only through a per-adjacent-pair count); `data/cell33/EIGHT.md` §3–4
(candidate L8). Masked layers: `data/blockzero` (`mask.py`, `sorter.py`, `fam_4_7_1.json`, `fam_5_9_1.json`,
`sorter_4_3_1.json`): loss `2n` exactly at `(4,3)`. Key axis: `data/keyfix/TWOSIDED.md` (one family
caps one key at `2w` under both fixings), `data/keyfix/STRATEGIES.md` (seven failed strategies; census
numbers: min over families of best key-fixing kill `(2,2)` 7, `(2,3)` 17, `(3,2)` 15, `(3,3)` 36,
`(4,2)` 15, all `> 4w-2`), `data/keystep/PROOF.md` ledger (the 4w-2 argument must use the CHOICE of
key/value; data supports `a ≥ 4`, nothing for `a > 4`).

## 5. What a different function would need

The tools above give a gap only through the following ingredients, each of which sorting supplies in
a bounded amount. A function `f` where these tools scale better would need:

1. More than one forced constant output per fixed variable. Sorting supplies exactly: one threshold
   per fixed top bit (G1) and one min-bit per fixed key bit (G3). For a faster gap one needs a
   function where fixing a variable to a constant makes `r ≫ 1` outputs constant (growing with `n`
   or `w`), without making the output count itself dominate the circuit size. Then G3 would give
   `r + 1` per variable instead of 2.
2. Outputs that cannot be hidden behind masks. Masking (G6) is what caps every sorter step at 2 per
   variable: only outputs need to be true values; every comparison intermediate may be `x ⊕ v`. A
   function whose intermediate quantities are themselves outputs (or are forced to be computed
   unmasked by a degeneracy: e.g. the output depends on an intermediate in a way that XOR with a mask
   changes the output's class) makes the readers (G2) and Lemma U (G9) productive for every
   intermediate, not just for the `n`-ish outputs.
3. A symmetric family of outputs distinct enough that the first-bad / Fac argument (G7) applies at
   `≥ 3` variables with growing `n`: i.e. a family of `n` pairwise distinct monotone symmetric outputs
   so that the layer kill is `n + (#XOR readers)` and the XOR readers are forced to be constant
   (Lemma U). Sorting has this (thresholds), but the count `2n+1` stays below `4(n-1)`.
4. A key axis that is not defeated by two-sidedness: sorting is symmetric under complement (G11), so
   `k := 0^w` and `k := 1^w` have the same cap `2w` for one designated key (TWOSIDED). A function
   with no complement-reversal symmetry, or where "zero key" does not reduce to a smaller instance
   of the same function, would break the self-reduction but also the induction; a function with a
   monotone (not just symmetric) structure where fixing a key forces the *whole row* of comparisons
   with that key (not only min/max) would give `~(n-1)` kills per fixed key bit instead of 2.
5. Quantitatively, for the proved machinery the width-step slope is `c(n)` and the key-step slope is
   `d(w)`, and the checker's is `4(n-1)` and `4w-2`. A faster-growing gap needs `c(n)` or `d(w)` to
   exceed that by an amount growing in `n` or `w` (for example `c(n) = n · log n`, or `c`
   proportional to the comparison count `n(n-1)/2`). Sorting has the structure for `c(n) = Θ(n)`
   only if the per-adjacent-pair count (`PROOF.md` §12) is realised; the present tools stop at
   `2n+1`.

Caveat: items 1–5 are analysis of why the tools stop, not a theorem. In particular nothing in Lean or
data shows that a function with property 1 or 2 exists with the checker still cheap; they identify
which sorting property each gadget consumes and where it runs out.

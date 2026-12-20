# STATUS: XOR-masked last top (k2 lead)

Target: the XOR sub-case of `MuxLowerOpen` (`SortVsCheck/AstraMuxStep.lean`). `MuxLowerOpen` gives `WidthStep 3 8`.

## 2026-12-15 — reduction (Lean, proved) and evidence (SAT)

### Lean: `SortVsCheck/AstraMuxXor.lean`
Proved, `#print axioms` = [propext, Classical.choice, Quot.sound]:
- `muxResidual_base`: with t := 0 also fixed, the residual has `N ≥ B`.
- `muxResidualLower_of_split : MuxAndOpen w → MuxXorOpen w → MuxResidualLower w 2`.
- `muxLowerOpen_of_split`, `widthStep_three_eight_of_split`.

Open, stated sharply as `MuxMaskOpen P w`. Let T = twoTopZeroW S i j, t = top_k and U = T|t:=0. The Prop says these three conditions together are impossible:
- T is masked at t := 0, with mask op of type P;
- N T = N U + 1, i.e. exactly one class is lost;
- N U = B, i.e. U is optimal.

`MuxXorOpen` takes P = XorType, mask g = t ⊕ h. `MuxAndOpen` takes P = AndType; another lead owns it.

Why this is the whole XOR case: for an XOR mask the `Thru` clause of `Masked` is vacuous, and so is its last disjunct. So `MaskedOp XorType` means only that T has a gate t ⊕ h, with h a t-free wire. The content is therefore entirely in "drop exactly 1 and U optimal".

### Evidence at w = 0 (Four8 residual, inputs t,a,b,c)
Data from `data/core/xor_read_sat.py`, which reuses the chain_sat.py encoding. Constraints are WLOG: normal and nondegenerate gates, every gate read, canonical order.

| constraint on how t is read | min N (unconstrained: 8 = B + 2) |
|---|---|
| every t-reader XOR | 9 (8 UNSAT, 7.9 s) |
| first t-reader (canonical order) XOR | 9 (8 UNSAT, 12 s) |
| some XOR t-reader whose other operand does not depend on t (order-free; = the XorType mask) | 9 (8 UNSAT, 23 s) |

`xor_enum.py some 9` enumerated all 2563 nine-gate XOR families. The excess N T − B is always 3, split as:

| N(T|t:=0) − B | drop under t := 0 | families |
|---|---|---|
| 0 | 3 | 85 |
| 1 | 2 | 2361 |
| 2 | 1 | 102 |

So at w = 0 an XOR mask costs one class more than the optimum. A drop-1 XOR family has U two classes above optimal, not merely one. `MuxXorOpen 0` also follows from `four8`.

Conjecture suggested by the data (MuxXor3): an XOR-masked residual has N T ≥ B + 3 at every w. Verified only at w = 0.

### Known circuits (`data/core/lasttop_scan.py`, residual after two tops := 0)
- sort_3_2, sort_3_3, sort_3_4 (27, 51 and 72 gates): the last top is read only by AND-type gates, with drop 2–6.
- H4_iso_xor (w = 2, so the residual is the w = 0 size): XOR read, drop 1, N T = 9, N U = 8 = B + 2. This is consistent with the SAT result.
- H3 lift (w = 3): XOR read, drop 1, N U = 632, far from optimal.

No known family has XOR read and drop 1 with U anywhere near optimal.

### w = 1: no exact test possible
- B = OPT SORT(3,2) is unknown; it lies in [14, 27]. So `MuxXorOpen 1` cannot be checked by search.
- Astra's 5-input reduction Five cannot test it either. There q = y∧B and r = ¬y∧B both die under y := 0, so the drop is always ≥ 2. This is an artifact of fixing A = C = 0: in the full residual those outputs are MAJ and OR3 after t := 0, both alive.

### Ideas tried (paper), none closes the case
1. **Substitution normal form.** If g = t ⊕ h is the only reader of t, put s = g. Then T = D∘(s := t ⊕ h) ∪ {g}, with N T = N D + 1, and D computes O^{s⊕h}. Under this map:
   - U = D∘(s := h);
   - drop 1 means "s := h kills no class of D";
   - T|t:=1 = D∘(s := ¬h).
   This correspondence is exact, but it only restates the problem.
2. **Hybrid route.** N D ≥ N(D|s:=0) + 1, and D|s:=0 computes the hybrid O^{h}: SORT3 where h = 0, (sort2, c) where h = 1. The hybrid can be cheap, for example when h is a literal, so nothing transfers to B. Dead.
3. **Monotonicity lever.** The low MSB outputs are m0 = AND3(a1, b1, c1∨t) and m1 = MAJ(a1, b1, c1∨t), monotone in t through c1 ∨ t only. But m2 = c1 ∨ (¬t ∧ (a1∨b1)) and the lower output bits are not monotone in t. An XOR reader is allowed because every function factors as K(t ⊕ h, z0) with K arbitrary, so monotonicity of a few outputs gives no counting handle yet.
4. **Opposite fixing t := 1.** The w + 1 key-2 low outputs become literals, and g dies too, so this kills ≥ w + 2 classes. But it leaves only a 2-key sort (O2, `data/astra/TIGHT.md`).
5. **Substitution t := f with f ≤ [c ≥ max(a,b)].** The family still computes SORT3 and can kill g. But f costs comparators to compute, so the bound B does not transfer.

Next: test MuxXor3 at w = 1 against upper constructions (does any XOR-masked residual reach N(U) + 1 with U a good width-2 sorter?). Then look for a Lean proof of the substitution normal form (idea 1) as infrastructure.

Build: `lake build` → "Build completed successfully (5657 jobs)". Sorries unchanged (Statements.lean ×3, Open.lean ×1).

## 2026-12-15 (later) — four-slice setting (FOURSLICES.md)
- Lean: `AstraMuxXorEq.lean` proves `MuxXorOpen w ↔ XorTightImpossible w` (k8's name in CoreAnd.lean): `xorTight_of_muxXor`, `muxXor_of_xorTight`.
- Running: `five_xor.py G y|B` at G = 13, 14, 15. This is w = 1 Five with an XOR reader of y (or B) whose partner depends on neither control. Unconstrained Five lies in [13, 15]: ≤ 12 UNSAT, and Astra has a 15-gate construction.

## TAG (2026-12-15) — a sorter does order + move + check, with zero or two extra gates (Lean, proved)

File: `SortVsCheck/TagReduction.lean`, namespace `SortVsCheck.Tag`. `#print axioms` gives [propext, Classical.choice, Quot.sound] for every theorem below. Full `lake build` succeeds (5671 jobs); sorries are unchanged.

Reduction. Take a 3-key sorter of width w + 2 and fix the two lowest bits of key i to the tag `binTag 2 i` (00, 01, 10). This is `tagIn`. The tagged values are `4 v_i + i` (`val_key_tagIn`), so all keys are distinct and the circuit sorts stably. `restrict_circuit` (Monotone.lean) removes the fixed inputs at no gate cost, since every output stays nonconstant for w ≥ 1 (`tag_nonconst`).

- **`TagSorts w C`** is the joint job: C sorts the tagged keys of its 3w-bit input. `tag_restrict` (w ≥ 1) says every sorter of width w + 2 yields a `TagSorts w` circuit of size ≤ the sorter's size.
- **(1) Order, `order_of_tag` and `sorter_ge_order`.** The six tag wires (`tagSel`: both tag bits of each output key) determine `Order3`. So there is a 6-wire `DeterminesOrder` circuit of size ≤ SORT(3, w+2). The order wires are canonical: the tag outputs. This fixes the index-set dependence in JOBS.md section 4.
- **(2) Check, `check_of_tag` and `sorter_ge_check`.** Add two gates computing ¬t₀ʰⁱ ∧ ¬t₀ˡᵒ ∧ t₁ˡᵒ: the min key has tag 00 and the median key has low tag bit 1. This is exactly "the permutation is the identity", which equals sortedness: ties keep the input order because of the tags. So CHECK(3, w) ≤ SORT(3, w+2) + 2.
- **(3) Move and joint job, `move_of_tag` and `sorter_ge_joint`.** The same restricted circuit also sorts the w-bit keys on its upper wires (`upSel`). So SORT(3, w+2) ≥ the cost of one circuit that does order (the six tag wires) and move (the upper wires) at width w.
- **Consequences.**
  - `sorter_lower_of_checker_lower`: any checker lower bound L(w) gives SORT(3, w+2) ≥ L(w) − 2.
  - `sorter_ge_check_today`: with the proved L = 3w − 1 this gives SORT(3, w+2) ≥ 3w − 3. That is numerically far weaker than the proved 7w − 1. The point is structural: "sorter ≥ checker" now reduces to checker lower bounds at a cost of 2 bits of width and 2 gates. And the joint order + move job has a precise definition (`TagSorts`), with canonical order wires.
- **Not done: general n** with ⌈log₂ n⌉ tag bits. The same argument should work, but the n = 3 proof enumerates the 6 permutations (`perm3`), so it does not generalize as written.

## five_xor results (w = 1 Five with an XOR control reader)
- All six runs timed out at 7000 s each with no decision: G = 13, 14 and 15, for both y and B. There was no SAT and no UNSAT, so there is no evidence either way at w = 1.
- (Unconstrained Five lies in [13, 15].)
- Running at G = 16 would only matter if 13–15 were refuted, and those are already beyond reach (O8).

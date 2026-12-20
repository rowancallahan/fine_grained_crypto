module

public import SortVsCheck.TagReduction
public import SortVsCheck.BlockZero
public import SortVsCheck.CheckerLower

/-!
# The TAG reduction for `n` keys: a sorter of width `w + b` does order, move and check at width `w`

Let `b` be the tag width with `2 ^ (b - 1) < n ≤ 2 ^ b` (`b = ⌈log₂ n⌉`; hypotheses `hb1 : n ≤ 2 ^ b`,
`hb2 : 2 ^ b < 2 * n`). Append the binary tag `i` of key `i` (`i < n`) as the `b` lowest bits: the
tagged keys `2 ^ b * v_i + i` are pairwise distinct, so a sorter of width `w + b` sorts them stably.
With no extra gates (`restrict_circuit`):

* `tag_restrict`: a sorter of width `w + b` (`w ≥ 1`) gives a circuit `C'` of no larger size with
  `TagSorts n w b C'` (it sorts the tagged keys of its `n * w` inputs);
* `order_of_tag`: the `n * b` tag wires of `C'` carry the stable sorting permutation
  (`binTag b (π r) t` on wire `(r, t)`), `order_determined`: equal tag wires, equal permutation;
* `move_of_tag`: the `n * w` upper wires sort the `w`-bit keys;
* `check_of_tag`: sorted input `⟺` stable permutation is the identity `⟺` output rank `r` has tag
  `r`. It suffices to read `(n - 2) * b + 1` tag literals (all `b` bits of ranks `0 … n - 3`, the
  low bit of rank `n - 2`; rank `n - 1` is then forced), an AND of `(n - 2) * b + 1` literals, i.e.
  `(n - 2) * b` extra gates in `B₂` (for `n = 3, b = 2` this is the 2 gates of `Tag.dec3`).

Consequences: `sorter_ge_check_n` (`CHECK(n,w) ≤ SORT(n,w+b) + (n-2) b`),
`sorter_lower_of_checker_lower_n`, and with the proved checker bound `n * w - 1`
(`CheckerLower.checker_size_ge`) `sorter_lower_via_checker_n`; `tag_bound_not_better` records that
this never beats `BlockZero.sorter_bound`.
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits

namespace TagN
open JobCosts

/-- Tagged input: key `i` is `x_i` followed by the `b` bits of `i`. -/
def tagIn (n w b : ℕ) (x : Fin (n * w) → Bool) : Fin (n * (w + b)) → Bool :=
  ofKeys fun i : Fin n => (Fin.append (key x i) (binTag b i) : Fin (w + b) → Bool)

theorem key_tagIn (n w b : ℕ) (x : Fin (n * w) → Bool) (i : Fin n) :
    key (tagIn n w b x) i = Fin.append (key x i) (binTag b i) := by
  simp [tagIn]

/-- The value of a tagged key. -/
def V {n w : ℕ} (b : ℕ) (x : Fin (n * w) → Bool) (i : Fin n) : ℕ := val (key x i) * 2 ^ b + i

theorem val_key_tagIn {n w b : ℕ} (hb : n ≤ 2 ^ b) (x : Fin (n * w) → Bool) (i : Fin n) :
    val (key (tagIn n w b x) i) = V b x i := by
  rw [key_tagIn, val_append, val_binTag, V, Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt hb)]

/-- Every coordinate of the tagged input is a constant or an input bit. -/
theorem tagIn_atom (n w b : ℕ) (p : Fin (n * (w + b))) : Atom (fun x => tagIn n w b x p) := by
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  simp only [tagIn, ofKeys_pos]
  induction j using Fin.addCases with
  | left j =>
    simp only [Fin.append_left]
    exact Or.inr ⟨pos i j, rfl⟩
  | right c =>
    simp only [Fin.append_right]
    exact Or.inl ⟨_, rfl⟩

/-! ### Stable order -/

/-- `π` lists the tagged keys of `x` in increasing order. -/
def StableOrd {n w : ℕ} (b : ℕ) (x : Fin (n * w) → Bool) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, i ≤ j → V b x (π i) ≤ V b x (π j)

theorem V_inj {n w b : ℕ} (hb : n ≤ 2 ^ b) {x : Fin (n * w) → Bool} {i j : Fin n}
    (h : V b x i = V b x j) : i = j := by
  have e : ∀ (a : ℕ) (k : Fin n), (a * 2 ^ b + k) % 2 ^ b = k := by
    intro a k
    rw [Nat.add_comm, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le k.isLt hb)
  have := congrArg (fun z => z % 2 ^ b) h
  simp only [V, e] at this
  exact Fin.ext this

theorem le_of_V {a a' i j b : ℕ} (hi : i < 2 ^ b) (hj : j < 2 ^ b)
    (h : a * 2 ^ b + i ≤ a' * 2 ^ b + j) : a ≤ a' := by
  by_contra hc
  have h1 : (a' + 1) * 2 ^ b ≤ a * 2 ^ b := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at h1
  omega

/-- A sorted rearrangement of the tagged input lists the tagged keys in stable order. -/
theorem tag_order {n w b : ℕ} (hb : n ≤ 2 ^ b) {x : Fin (n * w) → Bool}
    {y : Fin (n * (w + b)) → Bool}
    (hR : Rearrangement (tagIn n w b x) y) (hS : SortedKeys y) :
    ∃ π : Equiv.Perm (Fin n), (∀ r, key y r = key (tagIn n w b x) (π r)) ∧ StableOrd b x π := by
  obtain ⟨π, hπ⟩ := hR
  refine ⟨π, hπ, fun i j hij => ?_⟩
  have := hS i j hij
  rwa [hπ, hπ, val_key_tagIn hb, val_key_tagIn hb] at this

/-- The number of tagged keys below the one at rank `r` is `r`. -/
theorem stable_rank {n w b : ℕ} (hb : n ≤ 2 ^ b) {x : Fin (n * w) → Bool}
    {π : Equiv.Perm (Fin n)} (h : StableOrd b x π) (r : Fin n) :
    (Finset.univ.filter fun i => V b x i < V b x (π r)).card = r.val := by
  have e : (Finset.univ.filter fun i => V b x i < V b x (π r)) = (Finset.Iio r).image π := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_Iio]
    constructor
    · intro hi
      refine ⟨π.symm i, ?_, π.apply_symm_apply i⟩
      by_contra hc
      push Not at hc
      have := h r (π.symm i) hc
      rw [π.apply_symm_apply] at this
      omega
    · rintro ⟨j, hj, rfl⟩
      have h1 := h j r hj.le
      have h2 : V b x (π j) ≠ V b x (π r) := fun he => (ne_of_lt hj) (π.injective (V_inj hb he))
      omega
  rw [e, Finset.card_image_of_injective _ π.injective, Fin.card_Iio]

theorem card_lt_of_V_lt {n w b : ℕ} {x : Fin (n * w) → Bool} {a a' : Fin n}
    (h : V b x a < V b x a') :
    (Finset.univ.filter fun i => V b x i < V b x a).card <
      (Finset.univ.filter fun i => V b x i < V b x a').card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨a, by simp [h], by simp⟩
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega

/-- The rank pins down the permutation. -/
theorem perm_eq_of_rank {n w b : ℕ} (hb : n ≤ 2 ^ b) {x : Fin (n * w) → Bool}
    {π : Equiv.Perm (Fin n)} (h : StableOrd b x π) (r s : Fin n)
    (hs : (Finset.univ.filter fun i => V b x i < V b x s).card = r.val) : π r = s := by
  have hr := stable_rank hb h r
  by_contra hne
  rcases lt_trichotomy (V b x (π r)) (V b x s) with hl | he | hg
  · have := card_lt_of_V_lt hl; omega
  · exact hne (V_inj hb he)
  · have := card_lt_of_V_lt hg; omega

/-- The stable order is unique. -/
theorem stable_unique {n w b : ℕ} (hb : n ≤ 2 ^ b) {x : Fin (n * w) → Bool}
    {π π' : Equiv.Perm (Fin n)} (h : StableOrd b x π) (h' : StableOrd b x π') : π = π' :=
  Equiv.ext fun r => perm_eq_of_rank hb h r (π' r) (stable_rank hb h' r)

/-- **The joint job (order + move) at width `w`.** `C` sorts the tagged keys of its input. -/
def TagSorts (n w b : ℕ) (C : Circuit (fullSignature 2 Bool) (n * w) (n * (w + b))) : Prop :=
  ∀ x, Rearrangement (tagIn n w b x) (C.eval B2 x) ∧ SortedKeys (C.eval B2 x)

theorem tag_bit {n w b : ℕ} {x : Fin (n * w) → Bool} {y : Fin (n * (w + b)) → Bool}
    {π : Equiv.Perm (Fin n)} (hπ : ∀ r, key y r = key (tagIn n w b x) (π r)) (r : Fin n)
    (t : Fin b) : y (pos r (Fin.natAdd w t)) = binTag b (π r) t := by
  have := congrFun (hπ r) (Fin.natAdd w t)
  rw [key_tagIn, Fin.append_right] at this
  exact this

theorem up_bit {n w b : ℕ} {x : Fin (n * w) → Bool} {y : Fin (n * (w + b)) → Bool}
    {π : Equiv.Perm (Fin n)} (hπ : ∀ r, key y r = key (tagIn n w b x) (π r)) (r : Fin n)
    (c : Fin w) : y (pos r (Fin.castAdd b c)) = key x (π r) c := by
  have := congrFun (hπ r) (Fin.castAdd b c)
  rw [key_tagIn, Fin.append_left] at this
  exact this

/-- The `n * b` tag wires. -/
def tagSel (n w b : ℕ) : Fin (n * b) → Fin (n * (w + b)) := fun p =>
  pos (finProdFinEquiv.symm p).1 (Fin.natAdd w (finProdFinEquiv.symm p).2)

/-- The `n * w` upper wires. -/
def upSel (n w b : ℕ) : Fin (n * w) → Fin (n * (w + b)) := fun p =>
  pos (finProdFinEquiv.symm p).1 (Fin.castAdd b (finProdFinEquiv.symm p).2)

theorem tagSel_pos (n w b : ℕ) (r : Fin n) (t : Fin b) :
    tagSel n w b (pos r t) = pos r (Fin.natAdd w t) := by
  simp [tagSel, pos_eq]

theorem upSel_pos (n w b : ℕ) (r : Fin n) (c : Fin w) :
    upSel n w b (pos r c) = pos r (Fin.castAdd b c) := by
  simp [upSel, pos_eq]

theorem binTag_inj {n b : ℕ} (hb : n ≤ 2 ^ b) {a a' : Fin n} (h : binTag b a = binTag b a') :
    a = a' := by
  have e := congrArg val h
  rw [val_binTag, val_binTag, Nat.mod_eq_of_lt (lt_of_lt_of_le a.isLt hb),
    Nat.mod_eq_of_lt (lt_of_lt_of_le a'.isLt hb)] at e
  exact Fin.ext e

/-- **(1) Order.** The `n * b` tag wires of a `TagSorts` circuit carry the stable permutation:
wire `(r, t)` is bit `t` of the tag `π r` of the key of rank `r`. -/
theorem order_of_tag {n w b : ℕ} (hb : n ≤ 2 ^ b)
    {C : Circuit (fullSignature 2 Bool) (n * w) (n * (w + b))} (hC : TagSorts n w b C)
    (x : Fin (n * w) → Bool) :
    ∃ π : Equiv.Perm (Fin n), StableOrd b x π ∧ ∀ r t,
      (C.comapOutputs (tagSel n w b)).eval B2 x (pos r t) = binTag b (π r) t := by
  obtain ⟨π, hπ, hs⟩ := tag_order hb (hC x).1 (hC x).2
  refine ⟨π, hs, fun r t => ?_⟩
  simp only [Circuit.eval_comapOutputs, Function.comp_apply, tagSel_pos]
  exact tag_bit hπ r t

/-- Equal tag wires force the same stable permutation. -/
theorem order_determined {n w b : ℕ} (hb : n ≤ 2 ^ b)
    {C : Circuit (fullSignature 2 Bool) (n * w) (n * (w + b))} (hC : TagSorts n w b C)
    {x x' : Fin (n * w) → Bool}
    (h : (C.comapOutputs (tagSel n w b)).eval B2 x = (C.comapOutputs (tagSel n w b)).eval B2 x') :
    ∃ π : Equiv.Perm (Fin n), StableOrd b x π ∧ StableOrd b x' π := by
  obtain ⟨π, hs, hv⟩ := order_of_tag hb hC x
  obtain ⟨π', hs', hv'⟩ := order_of_tag hb hC x'
  have e : π = π' := by
    refine Equiv.ext fun r => binTag_inj hb (funext fun t => ?_)
    rw [← hv r t, ← hv' r t, h]
  subst e
  exact ⟨π, hs, hs'⟩

/-- **(3) Move.** The `n * w` upper wires of a `TagSorts` circuit sort the `w`-bit keys. -/
theorem move_of_tag {n w b : ℕ} (hb : n ≤ 2 ^ b)
    {C : Circuit (fullSignature 2 Bool) (n * w) (n * (w + b))} (hC : TagSorts n w b C) :
    Sorts B2 (C.comapOutputs (upSel n w b)) := by
  intro x
  obtain ⟨π, hπ, hs⟩ := tag_order hb (hC x).1 (hC x).2
  have hk : ∀ r, key ((C.comapOutputs (upSel n w b)).eval B2 x) r = key x (π r) := by
    intro r; funext c
    simp only [key, Circuit.eval_comapOutputs, Function.comp_apply, upSel_pos]
    exact up_bit hπ r c
  refine ⟨⟨π, hk⟩, fun r s hrs => ?_⟩
  rw [hk, hk]
  exact le_of_V (lt_of_lt_of_le (π r).isLt hb) (lt_of_lt_of_le (π s).isLt hb) (hs r s hrs)

/-! ### (2) The checker: an AND of `(n - 2) * b + 1` tag literals -/

/-- A chain of `k + 1` gates computing `⋀_{j < k+2} [x (lit j) = c j]`. -/
def chainProg {m : ℕ} (lit : ℕ → Fin m) (c : ℕ → Bool) :
    (k : ℕ) → Program (fullSignature 2 Bool) m (k + 1)
  | 0 => Program.empty.gate
      (Tag.g2 (fun a b => (a == c 0) && (b == c 1)) (.input (lit 0)) (.input (lit 1)))
  | k + 1 => (chainProg lit c k).gate
      (Tag.g2 (fun a b => a && (b == c (k + 2))) (.gate (Fin.last k)) (.input (lit (k + 2))))

theorem chain_eval {m : ℕ} (lit : ℕ → Fin m) (c : ℕ → Bool) (x : Fin m → Bool) :
    ∀ k, (chainProg lit c k).eval B2 x (Fin.last k) =
      decide (∀ j, j < k + 2 → x (lit j) = c j)
  | 0 => by
    have e : (∀ j, j ≤ 1 → x (lit j) = c j) ↔ x (lit 0) = c 0 ∧ x (lit 1) = c 1 :=
      ⟨fun h => ⟨h 0 (by omega), h 1 (by omega)⟩, fun h j hj => by
        interval_cases j
        · exact h.1
        · exact h.2⟩
    rw [chainProg, Program.eval_gate_last]
    refine Bool.eq_iff_iff.2 ?_
    simp [Line.eval, Tag.g2, B2, fullInterpretation, Wire.elim, Function.comp_def, e]
  | k + 1 => by
    have e : (∀ j, j < k + 1 + 2 → x (lit j) = c j) ↔
        (∀ j, j < k + 2 → x (lit j) = c j) ∧ x (lit (k + 2)) = c (k + 2) :=
      ⟨fun h => ⟨fun j hj => h j (by omega), h _ (by omega)⟩, fun h j hj => by
        by_cases hjk : j < k + 2
        · exact h.1 j hjk
        · have : j = k + 2 := by omega
          subst this; exact h.2⟩
    have ih := chain_eval lit c x k
    rw [chainProg, Program.eval_gate_last]
    refine Bool.eq_iff_iff.2 ?_
    simp [Line.eval, Tag.g2, B2, fullInterpretation, Wire.elim, Function.comp_def, e, ih]

/-- The literal chain as a circuit. -/
def chainCirc {m : ℕ} (lit : ℕ → Fin m) (c : ℕ → Bool) (k : ℕ) :
    Circuit (fullSignature 2 Bool) m 1 :=
  ⟨chainProg lit c k, fun _ => .gate (Fin.last k)⟩

theorem chainCirc_size {m : ℕ} (lit : ℕ → Fin m) (c : ℕ → Bool) (k : ℕ) :
    (chainCirc lit c k).size = k + 1 := rfl

theorem chainCirc_eval {m : ℕ} (lit : ℕ → Fin m) (c : ℕ → Bool) (k : ℕ) (y : Fin m → Bool) :
    (chainCirc lit c k).eval B2 y 0 = decide (∀ j, j < k + 2 → y (lit j) = c j) := by
  rw [← chain_eval lit c y k]
  rfl

/-- Rank (as a natural number) read by literal `j`. -/
def rk (n b j : ℕ) : ℕ := if j < (n - 2) * b then j / b else n - 2

/-- Tag bit index read by literal `j`. -/
def bt (n b j : ℕ) : ℕ := if j < (n - 2) * b then j % b else b - 1

/-- The expected value of literal `j`: bit `bt` of the tag `rk`. -/
def cbit (n b j : ℕ) : Bool := (rk n b j).testBit (b - 1 - bt n b j)

/-- The tag wire read by literal `j`. -/
def litWire (n w b : ℕ) (hn : 0 < n) (hb : 0 < b) (j : ℕ) : Fin (n * (w + b)) :=
  pos ⟨min (rk n b j) (n - 1), by omega⟩ (Fin.natAdd w ⟨min (bt n b j) (b - 1), by omega⟩)

theorem rk_lt {n b j : ℕ} (hn : 3 ≤ n) (hb : 0 < b) (hj : j < (n - 2) * b + 1) : rk n b j < n := by
  unfold rk
  split_ifs with h
  · have : j / b < n - 2 := (Nat.div_lt_iff_lt_mul hb).2 h
    omega
  · omega

theorem bt_lt {n b j : ℕ} (hb : 0 < b) : bt n b j < b := by
  unfold bt
  split_ifs
  · exact Nat.mod_lt _ hb
  · omega

theorem litWire_eq {n w b : ℕ} (hn : 0 < n) (hb : 0 < b) {j : ℕ} (hr : rk n b j < n)
    (ht : bt n b j < b) :
    litWire n w b hn hb j = pos ⟨rk n b j, hr⟩ (Fin.natAdd w ⟨bt n b j, ht⟩) := by
  unfold litWire
  have h1 : min (rk n b j) (n - 1) = rk n b j := Nat.min_eq_left (by omega)
  have h2 : min (bt n b j) (b - 1) = bt n b j := Nat.min_eq_left (by omega)
  simp only [h1, h2]

theorem cbit_eq {n b j : ℕ} (hr : rk n b j < n) (ht : bt n b j < b) :
    cbit n b j = binTag b (⟨rk n b j, hr⟩ : Fin n) ⟨bt n b j, ht⟩ := rfl

/-- `π` is the identity as soon as its tags agree on the `(n - 2) * b + 1` literals. -/
theorem perm_one_of_bits {n b : ℕ} (hn : 3 ≤ n) (hb : n ≤ 2 ^ b) (π : Equiv.Perm (Fin n))
    (h1 : ∀ (r : Fin n) (t : Fin b), r.val < n - 2 → binTag b (π r) t = binTag b r t)
    (h2 : ∀ r : Fin n, r.val = n - 2 → (π r).val.testBit 0 = r.val.testBit 0) : π = 1 := by
  have hid : ∀ r : Fin n, r.val < n - 2 → π r = r := fun r hr =>
    binTag_inj hb (funext fun t => h1 r t hr)
  -- no rank `≥ n - 2` maps below `n - 2`
  have hge : ∀ r : Fin n, n - 2 ≤ r.val → n - 2 ≤ (π r).val := by
    intro r hr
    by_contra hlt
    push Not at hlt
    have hπ : π ⟨(π r).val, (π r).isLt⟩ = ⟨(π r).val, (π r).isLt⟩ := hid _ hlt
    have : r = ⟨(π r).val, (π r).isLt⟩ := π.injective hπ.symm
    have := congrArg Fin.val this
    simp only at this
    omega
  have hA : ∀ r : Fin n, r.val = n - 2 → π r = r := by
    intro r hr
    have hg := hge r (by omega)
    have hl := (π r).isLt
    have hbit := h2 r hr
    have hc : (π r).val = n - 2 ∨ (π r).val = n - 1 := by omega
    rcases hc with hc | hc
    · exact Fin.ext (by omega)
    · exfalso
      rw [hc, hr, Nat.testBit_zero, Nat.testBit_zero] at hbit
      simp at hbit
      omega
  have hB : ∀ r : Fin n, r.val = n - 1 → π r = r := by
    intro r hr
    have hg := hge r (by omega)
    have hl := (π r).isLt
    have hne : (π r).val ≠ n - 2 := by
      intro he
      have h' : π ⟨n - 2, by omega⟩ = ⟨n - 2, by omega⟩ := hA _ rfl
      have : π r = π ⟨n - 2, by omega⟩ := Fin.ext (by rw [h']; exact he)
      have := congrArg Fin.val (π.injective this)
      simp only at this
      omega
    exact Fin.ext (by omega)
  refine Equiv.ext fun r => ?_
  show π r = r
  by_cases hr : r.val < n - 2
  · exact hid r hr
  · by_cases hr2 : r.val = n - 2
    · exact hA r hr2
    · exact hB r (by have := r.isLt; omega)

/-- The literal wires carry the tags of the stable permutation. -/
theorem litWire_val {n w b : ℕ} (hn : 3 ≤ n) (hb0 : 0 < b)
    {x : Fin (n * w) → Bool} {y : Fin (n * (w + b)) → Bool} {π : Equiv.Perm (Fin n)}
    (hπ : ∀ r, key y r = key (tagIn n w b x) (π r)) {j : ℕ} (hj : j < (n - 2) * b + 1) :
    y (litWire n w b (by omega) hb0 j) =
      binTag b (π ⟨rk n b j, rk_lt hn hb0 hj⟩) ⟨bt n b j, bt_lt hb0⟩ := by
  rw [litWire_eq (by omega) hb0 (rk_lt hn hb0 hj) (bt_lt hb0)]
  exact tag_bit hπ _ _

/-- The checker built from a `TagSorts` circuit. -/
def checkOfTag {n w b : ℕ} (hn : 3 ≤ n) (hb0 : 0 < b)
    (C : Circuit (fullSignature 2 Bool) (n * w) (n * (w + b))) :
    Circuit (fullSignature 2 Bool) (n * w) 1 :=
  (chainCirc (litWire n w b (by omega) hb0) (cbit n b) ((n - 2) * b - 1)).comp C

theorem checkOfTag_size {n w b : ℕ} (hn : 3 ≤ n) (hb0 : 0 < b)
    (C : Circuit (fullSignature 2 Bool) (n * w) (n * (w + b))) :
    (checkOfTag hn hb0 C).size = C.size + ((n - 2) * b - 1 + 1) := rfl

theorem sorted_iff_one {n w b : ℕ} (hb : n ≤ 2 ^ b) {x : Fin (n * w) → Bool}
    {π : Equiv.Perm (Fin n)} (hs : StableOrd b x π) : SortedKeys x ↔ π = 1 := by
  constructor
  · intro h
    refine stable_unique hb hs (fun i j hij => ?_)
    simp only [Equiv.Perm.coe_one, id]
    have := h i j hij
    simp only [V]
    have h2 : (i : ℕ) ≤ j := hij
    have := Nat.mul_le_mul_right (2 ^ b) this
    omega
  · rintro rfl i j hij
    have := hs i j hij
    simp only [Equiv.Perm.coe_one, id, V] at this
    exact le_of_V (lt_of_lt_of_le i.isLt hb) (lt_of_lt_of_le j.isLt hb) this

/-- **(2) Check.** A `TagSorts` circuit plus `(n - 2) * b` gates checks sortedness at width `w`. -/
theorem check_of_tag {n w b : ℕ} (hn : 3 ≤ n) (hb0 : 0 < b) (hb : n ≤ 2 ^ b)
    {C : Circuit (fullSignature 2 Bool) (n * w) (n * (w + b))} (hC : TagSorts n w b C) :
    ChecksSorted B2 (checkOfTag hn hb0 C) := by
  intro x
  obtain ⟨π, hπ, hs⟩ := tag_order hb (hC x).1 (hC x).2
  have hL : 1 ≤ (n - 2) * b := Nat.mul_pos (by omega) hb0
  have e : (checkOfTag hn hb0 C).eval B2 x 0 = decide (∀ j, j < (n - 2) * b + 1 →
      (C.eval B2 x) (litWire n w b (by omega) hb0 j) = cbit n b j) := by
    unfold checkOfTag
    rw [Circuit.eval_comp, chainCirc_eval]
    have : (n - 2) * b - 1 + 2 = (n - 2) * b + 1 := by omega
    rw [this]
  rw [e, decide_eq_true_iff, sorted_iff_one hb hs]
  constructor
  · intro h
    apply perm_one_of_bits hn hb π
    · intro r t hr
      have hlt : r.val * b + t.val < (n - 2) * b := by
        have : (r.val + 1) * b ≤ (n - 2) * b := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at this
        have := t.isLt
        omega
      have hj : r.val * b + t.val < (n - 2) * b + 1 := by omega
      have h' := h _ hj
      have hrk : rk n b (r.val * b + t.val) = r.val := by
        simp only [rk, hlt, ite_true]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb0, Nat.div_eq_of_lt t.isLt, zero_add]
      have hbt : bt n b (r.val * b + t.val) = t.val := by
        simp only [bt, hlt, ite_true]
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t.isLt]
      rw [litWire_val hn hb0 hπ hj, cbit_eq (rk_lt hn hb0 hj) (bt_lt hb0)] at h'
      have e1 : (⟨rk n b (r.val * b + t.val), rk_lt hn hb0 hj⟩ : Fin n) = r := Fin.ext hrk
      have e2 : (⟨bt n b (r.val * b + t.val), bt_lt hb0⟩ : Fin b) = t := Fin.ext hbt
      rw [e1, e2] at h'
      exact h'
    · intro r hr
      have hj : (n - 2) * b < (n - 2) * b + 1 := by omega
      have h' := h _ hj
      have hrk : rk n b ((n - 2) * b) = n - 2 := by simp [rk]
      have hbt : bt n b ((n - 2) * b) = b - 1 := by simp [bt]
      rw [litWire_val hn hb0 hπ hj, cbit_eq (rk_lt hn hb0 hj) (bt_lt hb0)] at h'
      have e1 : (⟨rk n b ((n - 2) * b), rk_lt hn hb0 hj⟩ : Fin n) = r := Fin.ext (by show rk n b _ = r.val; rw [hrk, hr])
      rw [e1] at h'
      simp only [binTag, Fin.val_mk, hbt, Nat.sub_self] at h'
      exact h'
  · intro h j hj
    subst h
    rw [litWire_val hn hb0 hπ hj, cbit_eq (rk_lt hn hb0 hj) (bt_lt hb0)]
    rfl

/-! ### The restriction -/

theorem V_ofKeys {n w b : ℕ} (P : Fin n → Bool) (i : Fin n) :
    V b (ofKeys fun i (_ : Fin w) => P i) i = (if P i then (2 ^ w - 1) * 2 ^ b else 0) + i := by
  have := val_const_true w
  simp only [V, key_ofKeys]
  cases h : P i
  · simp [val_const_false]
  · have h2 : val (fun _ : Fin w => true) = 2 ^ w - 1 := by omega
    simp [h2]

/-- Every key can be put at every rank, by an input with two key values. -/
theorem place {n w b : ℕ} (hw : 1 ≤ w) (hb1 : n ≤ 2 ^ b) (r s : Fin n) :
    ∃ x : Fin (n * w) → Bool, ∀ π : Equiv.Perm (Fin n), StableOrd b x π → π r = s := by
  have hK : n ≤ (2 ^ w - 1) * 2 ^ b := by
    have h2 : 2 ≤ 2 ^ w := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    calc n ≤ 2 ^ b := hb1
      _ = 1 * 2 ^ b := (Nat.one_mul _).symm
      _ ≤ (2 ^ w - 1) * 2 ^ b := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨K, hKdef⟩ : ∃ K, K = (2 ^ w - 1) * 2 ^ b := ⟨_, rfl⟩
  rw [← hKdef] at hK
  have hV : ∀ (P : Fin n → Bool) (i : Fin n), V b (ofKeys fun i (_ : Fin w) => P i) i =
      (if P i = true then K else 0) + i := fun P i => by rw [V_ofKeys, hKdef]
  by_cases hrs : r ≤ s
  · refine ⟨ofKeys fun i (_ : Fin w) => decide (¬ (i.val < r.val ∨ i.val = s.val)), fun π hπ => ?_⟩
    refine perm_eq_of_rank hb1 hπ r s ?_
    have e : (Finset.univ.filter fun i => V b (ofKeys fun i (_ : Fin w) =>
        decide (¬ (i.val < r.val ∨ i.val = s.val)) : Fin (n * w) → Bool) i <
        V b (ofKeys fun i (_ : Fin w) => decide (¬ (i.val < r.val ∨ i.val = s.val)) :
          Fin (n * w) → Bool) s) = Finset.Iio r := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, hV,
        decide_eq_true_eq, Fin.lt_def, or_true, not_true_eq_false, ↓reduceIte]
      have := i.isLt
      have := s.isLt
      have hrs' : r.val ≤ s.val := hrs
      split_ifs <;> omega
    rw [e, Fin.card_Iio]
  · push Not at hrs
    refine ⟨ofKeys fun i (_ : Fin w) => decide (¬ (s.val < i.val ∧ i.val ≤ r.val)), fun π hπ => ?_⟩
    refine perm_eq_of_rank hb1 hπ r s ?_
    have e : (Finset.univ.filter fun i => V b (ofKeys fun i (_ : Fin w) =>
        decide (¬ (s.val < i.val ∧ i.val ≤ r.val)) : Fin (n * w) → Bool) i <
        V b (ofKeys fun i (_ : Fin w) => decide (¬ (s.val < i.val ∧ i.val ≤ r.val)) :
          Fin (n * w) → Bool) s) = (Finset.Iic r).erase s := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_Iic,
        hV, decide_eq_true_eq, Fin.le_def, lt_self_iff_false, false_and, not_false_eq_true,
        ↓reduceIte]
      have := i.isLt
      have := s.isLt
      have hrs' : s.val < r.val := hrs
      split_ifs <;> omega
    rw [e, Finset.card_erase_of_mem (Finset.mem_Iic.2 hrs.le), Fin.card_Iic]
    omega

theorem tag_nonconst {n w b : ℕ} (hw : 1 ≤ w) (hb1 : n ≤ 2 ^ b) (hb2 : 2 ^ b < 2 * n)
    {C : Circuit (fullSignature 2 Bool) (n * (w + b)) (n * (w + b))} (hC : Sorts B2 C)
    (j : Fin (n * (w + b))) (c : Bool) : ∃ y, C.eval B2 (tagIn n w b y) j ≠ c := by
  have ord := fun y => tag_order hb1 (hC (tagIn n w b y)).1 (hC (tagIn n w b y)).2
  obtain ⟨r, q, rfl⟩ := pos_surjective j
  induction q using Fin.addCases with
  | left q =>
    refine ⟨fun _ => !c, ?_⟩
    obtain ⟨π, hπ, -⟩ := ord (fun _ => !c)
    rw [up_bit hπ]
    cases c <;> simp [key]
  | right t =>
    have hb0 : 0 < b := Fin.pos t
    have hn : 0 < n := Fin.pos r
    obtain ⟨s, hs⟩ : ∃ s : Fin n, binTag b s t ≠ c := by
      cases c
      · have h1 : 2 ^ (b - 1 - t.val) ≤ 2 ^ (b - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : 2 ^ b = 2 * 2 ^ (b - 1) := by
          rw [← Nat.pow_succ']; congr 1; omega
        have h3 : 2 ^ (b - 1 - t.val) < n := by omega
        refine ⟨⟨2 ^ (b - 1 - t.val), h3⟩, ?_⟩
        simp [binTag, Nat.testBit_two_pow_self]
      · exact ⟨⟨0, hn⟩, by simp [binTag]⟩
    obtain ⟨x, hx⟩ := place (b := b) hw hb1 r s
    refine ⟨x, ?_⟩
    obtain ⟨π, hπ, hst⟩ := ord x
    rw [tag_bit hπ, hx π hst]
    exact hs

/-- **The TAG reduction.** Every sorter of width `w + b` (`w ≥ 1`, `2 ^ (b-1) < n ≤ 2 ^ b`)
restricts, with no extra gates, to a circuit doing the joint job (order + move) at width `w`. -/
theorem tag_restrict {n w b : ℕ} (hw : 1 ≤ w) (hb1 : n ≤ 2 ^ b) (hb2 : 2 ^ b < 2 * n)
    (C : Circuit (fullSignature 2 Bool) (n * (w + b)) (n * (w + b))) (hC : Sorts B2 C) :
    ∃ C' : Circuit (fullSignature 2 Bool) (n * w) (n * (w + b)), C'.size ≤ C.size ∧
      TagSorts n w b C' := by
  obtain ⟨C', hs, hev⟩ := restrict_circuit (tagIn n w b) (tagIn_atom n w b) C id
    (fun j c => tag_nonconst hw hb1 hb2 hC j c)
  refine ⟨C', hs, fun x => ?_⟩
  have e : C'.eval B2 x = C.eval B2 (tagIn n w b x) := funext fun j => hev x j
  rw [e]; exact hC _

/-- **(1)** `SORT(n, w+b)` gives an `n * b`-wire circuit carrying the stable sorting permutation of
the `w`-bit keys, of no larger size. -/
theorem sorter_ge_order_n {n w b : ℕ} (hw : 1 ≤ w) (hb1 : n ≤ 2 ^ b) (hb2 : 2 ^ b < 2 * n)
    (C : Circuit (fullSignature 2 Bool) (n * (w + b)) (n * (w + b))) (hC : Sorts B2 C) :
    ∃ D : Circuit (fullSignature 2 Bool) (n * w) (n * b), D.size ≤ C.size ∧
      ∀ x, ∃ π : Equiv.Perm (Fin n), StableOrd b x π ∧ ∀ r t, D.eval B2 x (pos r t) = binTag b (π r) t := by
  obtain ⟨C', hs, hT⟩ := tag_restrict hw hb1 hb2 C hC
  exact ⟨C'.comapOutputs (tagSel n w b), hs, order_of_tag hb1 hT⟩

/-- **(2)** `CHECK(n, w) ≤ SORT(n, w+b) + (n-2) * b` for `n ≥ 3`. -/
theorem sorter_ge_check_n {n w b : ℕ} (hn : 3 ≤ n) (hw : 1 ≤ w) (hb1 : n ≤ 2 ^ b)
    (hb2 : 2 ^ b < 2 * n)
    (C : Circuit (fullSignature 2 Bool) (n * (w + b)) (n * (w + b))) (hC : Sorts B2 C) :
    ∃ K : Circuit (fullSignature 2 Bool) (n * w) 1, ChecksSorted B2 K ∧
      K.size ≤ C.size + (n - 2) * b := by
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h; simp at hb1; omega
    · exact h
  obtain ⟨C', hs, hT⟩ := tag_restrict hw hb1 hb2 C hC
  have hL : 1 ≤ (n - 2) * b := Nat.mul_pos (by omega) hb0
  refine ⟨checkOfTag hn hb0 C', check_of_tag hn hb0 hb1 hT, ?_⟩
  rw [checkOfTag_size]
  omega

/-- **(3)** The restricted circuit does both jobs at once. -/
theorem sorter_ge_joint_n {n w b : ℕ} (hw : 1 ≤ w) (hb1 : n ≤ 2 ^ b) (hb2 : 2 ^ b < 2 * n)
    (C : Circuit (fullSignature 2 Bool) (n * (w + b)) (n * (w + b))) (hC : Sorts B2 C) :
    ∃ C' : Circuit (fullSignature 2 Bool) (n * w) (n * (w + b)), C'.size ≤ C.size ∧
      (∀ x, ∃ π : Equiv.Perm (Fin n), StableOrd b x π ∧ ∀ r t,
        (C'.comapOutputs (tagSel n w b)).eval B2 x (pos r t) = binTag b (π r) t) ∧
      Sorts B2 (C'.comapOutputs (upSel n w b)) := by
  obtain ⟨C', hs, hT⟩ := tag_restrict hw hb1 hb2 C hC
  exact ⟨C', hs, order_of_tag hb1 hT, move_of_tag hb1 hT⟩

/-- Any checker lower bound transfers to sorters `b` bits wider, minus `(n-2) * b`. -/
theorem sorter_lower_of_checker_lower_n {n w b L : ℕ} (hn : 3 ≤ n) (hw : 1 ≤ w)
    (hb1 : n ≤ 2 ^ b) (hb2 : 2 ^ b < 2 * n)
    (hL : ∀ K : Circuit (fullSignature 2 Bool) (n * w) 1, ChecksSorted B2 K → L ≤ K.size)
    (C : Circuit (fullSignature 2 Bool) (n * (w + b)) (n * (w + b))) (hC : Sorts B2 C) :
    L ≤ C.size + (n - 2) * b := by
  obtain ⟨K, hK, hs⟩ := sorter_ge_check_n hn hw hb1 hb2 C hC
  exact (hL K hK).trans hs

/-- With the best proved checker bound `n * w - 1` (`checker_size_ge`). -/
theorem sorter_lower_via_checker_n {n w b : ℕ} (hn : 3 ≤ n) (hw : 1 ≤ w)
    (hb1 : n ≤ 2 ^ b) (hb2 : 2 ^ b < 2 * n)
    (C : Circuit (fullSignature 2 Bool) (n * (w + b)) (n * (w + b))) (hC : Sorts B2 C) :
    n * w - 1 ≤ C.size + (n - 2) * b :=
  sorter_lower_of_checker_lower_n hn hw hb1 hb2
    (fun K hK => checker_size_ge (by omega) K hK) C hC

/-- The transferred bound is never above the proved sorter bound `2 n W + n - 3` at the same
width `W = w + b`; the sorter bound itself is `BlockZero.sorter_bound`. -/
theorem tag_bound_not_better {n w b : ℕ} (hn : 3 ≤ n) :
    n * w - 1 - (n - 2) * b ≤ 2 * n * (w + b) + n - 3 := by
  have : n * w ≤ 2 * n * (w + b) := by nlinarith [Nat.zero_le (n * b)]
  omega

/-- Both bounds side by side for a sorter at width `W = w + b`: the sorter bound holds directly. -/
theorem sorter_bound_same_width {n w b : ℕ} (hn : 3 ≤ n) (hw : 1 ≤ w)
    (C : Circuit (fullSignature 2 Bool) (n * (w + b)) (n * (w + b))) (hC : Sorts B2 C) :
    2 * n * (w + b) + n - 3 ≤ C.size :=
  BlockZero.sorter_bound n (w + b) hn (by omega) C hC

end TagN
end SortVsCheck

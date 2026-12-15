module

public import SortVsCheck.TwoKeyCore

/-!
# Two keys: contraction deaths (SL1, SL2, SL3) and the first non-affine member

Notes section 12. In a derivation order `L`, a member `g = op(u, v)` is *contractible* for a
substitution `e` if one input has constant image or the two input images agree up to
complement. Then `image g` is constant or equals the image of an earlier wire, so `g` dies unless
it is the first occurrence of its image class. Readers of a fixed variable are special cases
(the literal input has constant image), as are the members reading `AND`/`OR` (SL1) or any
member of constant image (SL2); SL3 covers inputs with images in `{const, ±U}`.

* `contr_drop`: `N (S|e) + |CK ∪ E| ≤ N S` (the contraction version of `readers_drop`).
* `top_sl3_plus_one`: one contractible first occurrence outside `R ∪ {AND, OR}` is one more kill.
* `first_nonaffine_gate`: the first member non-affine in `(x, y)` is a non-affine gate on two
  affine wires.
* `TwoKeyAM0Open`: the remaining open core (conditions (i)-(iv) of section 12); the conditional
  width step is `widthStep_two_five_of_am0`.
-/

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits

open scoped Classical

/-! ### Contractible gates -/

/-- `f = op (u, v)` with `u, v` atoms or in the earlier prefix `P`, and, for the substitution
`e`, one input has constant image or the two input images agree up to complement. -/
def ContrCond {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool)) (P : List (BF m)) (f : BF m) :
    Prop :=
  ∃ (op : Bool → Bool → Bool) (u v : BF m), (Atom u ∨ u ∈ P) ∧ (Atom v ∨ v ∈ P) ∧
    f = (fun z => op (u z) (v z)) ∧
    ((∃ b, precomp e u = fun _ => b) ∨ (∃ b, precomp e v = fun _ => b) ∨
      norm (precomp e u) = norm (precomp e v))

/-- `k` is a contraction class of `L`: its first occurrence is a non-trivial contractible
gate. -/
def ContrClass {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool)) (L : List (BF m)) (k : BF m) :
    Prop :=
  ∃ (i : ℕ) (f : BF m), L[i]? = some f ∧ norm f = k ∧ ¬Triv f ∧
    ContrCond e (L.take i) f ∧ ∀ g ∈ L.take i, norm g ≠ k

/-- The contraction classes of `L`. -/
noncomputable def CK {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool)) (L : List (BF m)) :
    Finset (BF m) :=
  (L.toFinset.image norm).filter (ContrClass e L)

/-- The image of a contractible gate is constant or that of one of its inputs. -/
theorem contr_image {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool)) (P : List (BF m))
    {f : BF m} (h : ContrCond e P f) :
    (∃ b, precomp e f = fun _ => b) ∨
      ∃ x, (Atom x ∨ x ∈ P) ∧ norm (precomp e f) = norm (precomp e x) := by
  obtain ⟨op, u, v, hu, hv, rfl, hc⟩ := h
  rcases hc with ⟨b, hb⟩ | ⟨b, hb⟩ | hn
  · have ef : precomp e (fun z => op (u z) (v z)) = fun y => (fun a => op b a) (precomp e v y) :=
      funext fun y => congrArg (fun a => op a (v (e y))) (congrFun hb y)
    rcases comp_bool (fun a => op b a) (precomp e v) with h | h
    · left; rw [ef]; exact h
    · right; exact ⟨v, hv, by rw [ef]; exact h⟩
  · have ef : precomp e (fun z => op (u z) (v z)) = fun y => (fun a => op a b) (precomp e u y) :=
      funext fun y => congrArg (fun a => op (u (e y)) a) (congrFun hb y)
    rcases comp_bool (fun a => op a b) (precomp e u) with h | h
    · left; rw [ef]; exact h
    · right; exact ⟨u, hu, by rw [ef]; exact h⟩
  · rcases norm_eq_cases hn with h | h
    · have ef : precomp e (fun z => op (u z) (v z)) =
          fun y => (fun a => op a a) (precomp e u y) :=
        funext fun y => by
          show op (u (e y)) (v (e y)) = op (u (e y)) (u (e y))
          have := congrFun h y
          simp only [precomp] at this
          rw [this]
      rcases comp_bool (fun a => op a a) (precomp e u) with h' | h'
      · left; rw [ef]; exact h'
      · right; exact ⟨u, hu, by rw [ef]; exact h'⟩
    · have ef : precomp e (fun z => op (u z) (v z)) =
          fun y => (fun a => op a (!a)) (precomp e u y) :=
        funext fun y => by
          show op (u (e y)) (v (e y)) = op (u (e y)) (!u (e y))
          have := congrFun h y
          simp only [precomp] at this
          rw [this]; simp
      rcases comp_bool (fun a => op a (!a)) (precomp e u) with h' | h'
      · left; rw [ef]; exact h'
      · right; exact ⟨u, hu, by rw [ef]; exact h'⟩

/-- Every contractible gate dies: its image is trivial or equals the image of a member outside
the dropped set. -/
theorem contr_claim {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool))
    (he : ∀ p, Atom (fun y => e y p)) (L : List (BF m)) (E : Finset (BF m))
    (hE2 : ∀ f ∈ L.toFinset, norm f ∈ E → Triv (precomp e f)) :
    ∀ i f0, L[i]? = some f0 → ContrCond e (L.take i) f0 →
      Triv (precomp e f0) ∨ ∃ h ∈ L.toFinset, ¬Triv h ∧ norm h ∉ CK e L ∪ E ∧
        norm (precomp e h) = norm (precomp e f0) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro f0 _ hrd
  rcases contr_image e _ hrd with hn | ⟨w, hw, hnorm⟩
  · exact Or.inl (Or.inl hn)
  rcases hw with hwa | hwm
  · exact Or.inl ((triv_congr hnorm).2 (triv_cmp e he (atom_triv hwa)))
  obtain ⟨j, hji, hj⟩ := exists_getElem?_of_mem_take hwm
  have hwS : w ∈ L.toFinset := List.mem_toFinset.2 (List.mem_of_getElem? hj)
  by_cases hwT : Triv w
  · exact Or.inl ((triv_congr hnorm).2 (triv_cmp e he hwT))
  by_cases hE : norm w ∈ E
  · exact Or.inl ((triv_congr hnorm).2 (hE2 w hwS hE))
  by_cases hR : norm w ∈ CK e L
  · simp only [CK, Finset.mem_filter] at hR
    obtain ⟨_, i1, f1, hi1, hn1, hT1, hrc, hfirst⟩ := hR
    have hle : i1 ≤ j := by
      by_contra hlt
      exact hfirst w (mem_of_getElem?_take (by omega) hj) rfl
    rcases ih i1 (by omega) f1 hi1 hrc with h | ⟨h, hh, hhT, hhK, heq⟩
    · exact Or.inl ((triv_congr hnorm).2 ((triv_congr (cmp_congr e hn1)).1 h))
    · exact Or.inr ⟨h, hh, hhT, hhK, heq.trans ((cmp_congr e hn1).trans hnorm.symm)⟩
  · exact Or.inr ⟨w, hwS, hwT, by simp [Finset.mem_union, hR, hE], hnorm.symm⟩

/-- **Contraction bound.** One class dies per contraction class, plus the classes in `E`. -/
theorem contr_drop {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool))
    (he : ∀ p, Atom (fun y => e y p)) (L : List (BF m)) (E : Finset (BF m))
    (hE1 : ∀ k ∈ E, ∃ f ∈ L.toFinset, ¬Triv f ∧ norm f = k)
    (hE2 : ∀ f ∈ L.toFinset, norm f ∈ E → Triv (precomp e f)) :
    N (L.toFinset.image (precomp e)) + (CK e L ∪ E).card ≤ N L.toFinset := by
  refine drop_set e he (S := L.toFinset) (CK e L ∪ E) ?_ ?_
  · intro k hk
    rcases Finset.mem_union.1 hk with hk | hk
    · simp only [CK, Finset.mem_filter] at hk
      obtain ⟨_, i, f, hi, hn, hTr, _, _⟩ := hk
      exact ⟨f, List.mem_toFinset.2 (List.mem_of_getElem? hi), hTr, hn⟩
    · exact hE1 k hk
  · intro f hf hfK
    rcases Finset.mem_union.1 hfK with hk | hk
    · simp only [CK, Finset.mem_filter] at hk
      obtain ⟨_, i, f0, hi, hn, _, hrc, _⟩ := hk
      rcases contr_claim e he L E hE2 i f0 hi hrc with h | ⟨h, hh, hhT, hhK, heq⟩
      · exact Or.inl ((triv_congr (cmp_congr e hn)).1 h)
      · exact Or.inr ⟨h, hh, hhT, hhK, heq.trans (cmp_congr e hn)⟩
    · exact Or.inl (hE2 f hf hk)

/-- Reader classes are contraction classes. -/
theorem rk_subset_ck {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool)) (T : Fin m → Prop)
    (hT : ∀ t, T t → ∃ b, ∀ y, e y t = b) (L : List (BF m)) : RK T L ⊆ CK e L := by
  intro k hk
  simp only [RK, CK, Finset.mem_filter] at hk ⊢
  obtain ⟨hmem, i, f, hi, hn, hTr, ⟨t, op, b, w, htT, hf, hw⟩, hfirst⟩ := hk
  refine ⟨hmem, i, f, hi, hn, hTr, ⟨fun a c => op (xor b a) c, fun z => z t, w,
    Or.inl (Or.inr ⟨t, rfl⟩), hw, hf, ?_⟩, hfirst⟩
  obtain ⟨b0, hb0⟩ := hT t htT
  exact Or.inl ⟨b0, funext hb0⟩

/-! ### SL1, SL2, SL3 -/

/-- **SL2.** A gate reading a wire of constant image is contractible. -/
theorem contrCond_of_const_left {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool)) {P : List (BF m)}
    (op : Bool → Bool → Bool) {u v : BF m} (hu : Atom u ∨ u ∈ P) (hv : Atom v ∨ v ∈ P)
    (hc : ∃ b, precomp e u = fun _ => b) : ContrCond e P (fun z => op (u z) (v z)) :=
  ⟨op, u, v, hu, hv, rfl, Or.inl hc⟩

theorem contrCond_of_const_right {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool)) {P : List (BF m)}
    (op : Bool → Bool → Bool) {u v : BF m} (hu : Atom u ∨ u ∈ P) (hv : Atom v ∨ v ∈ P)
    (hc : ∃ b, precomp e v = fun _ => b) : ContrCond e P (fun z => op (u z) (v z)) :=
  ⟨op, u, v, hu, hv, rfl, Or.inr (Or.inl hc)⟩

/-- **SL3.** If the images of both inputs lie in `{const} ∪ {±U}`, the gate is contractible. -/
theorem contrCond_of_sl3 {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool)) {P : List (BF m)}
    (op : Bool → Bool → Bool) {u v : BF m} (hu : Atom u ∨ u ∈ P) (hv : Atom v ∨ v ∈ P)
    (U : BF m)
    (h1 : (∃ b, precomp e u = fun _ => b) ∨ norm (precomp e u) = norm (precomp e U))
    (h2 : (∃ b, precomp e v = fun _ => b) ∨ norm (precomp e v) = norm (precomp e U)) :
    ContrCond e P (fun z => op (u z) (v z)) := by
  rcases h1 with h1 | h1
  · exact contrCond_of_const_left e op hu hv h1
  rcases h2 with h2 | h2
  · exact contrCond_of_const_right e op hu hv h2
  exact ⟨op, u, v, hu, hv, rfl, Or.inr (Or.inr (h1.trans h2.symm))⟩

/-- **SL3'.** Two inputs that are each constant or `±w` after the substitution (for instance two
readers sharing their non-literal input `w`). -/
theorem contrCond_of_shared {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool)) {P : List (BF m)}
    (op : Bool → Bool → Bool) {u v : BF m} (hu : Atom u ∨ u ∈ P) (hv : Atom v ∨ v ∈ P)
    (w : BF m)
    (h1 : (∃ b, precomp e u = fun _ => b) ∨ norm (precomp e u) = norm (precomp e w))
    (h2 : (∃ b, precomp e v = fun _ => b) ∨ norm (precomp e v) = norm (precomp e w)) :
    ContrCond e P (fun z => op (u z) (v z)) :=
  contrCond_of_sl3 e op hu hv w h1 h2

/-! ### The top layer -/

/-- Contraction classes of the peeling substitution, together with `AND` and `OR`. -/
noncomputable def TopKillsC (w : ℕ) (L : List (BF (2 * (w + 2)))) : Finset (BF (2 * (w + 2))) :=
  CK (emb0 (w + 1)) L ∪
    {norm (fun z : Fin (2 * (w + 2)) → Bool => z (pos 0 0) && z (pos 1 0)),
     norm (fun z : Fin (2 * (w + 2)) → Bool => z (pos 0 0) || z (pos 1 0))}

theorem topKills_subset (w : ℕ) (L : List (BF (2 * (w + 2)))) : TopKills w L ⊆ TopKillsC w L :=
  Finset.union_subset_union_left (rk_subset_ck _ _
    (fun t ht => ⟨false, fun y => by rcases ht with rfl | rfl <;> simp⟩) L)

/-- **Contraction bound for the top layer** (`≥ |R ∪ {AND, OR}|` plus every contraction death). -/
theorem top_contr_bound {w : ℕ} {L : List (BF (2 * (w + 2)))}
    (hW : ∀ p, IsWire L.toFinset (fun z => sort2 (w + 2) z p)) :
    N (L.toFinset.image (precomp (emb0 (w + 1)))) + (TopKillsC w L).card ≤ N L.toFinset := by
  have hxy : (pos 0 0 : Fin (2 * (w + 2))) ≠ pos 1 0 := by simp [pos_eq_iff]
  obtain ⟨hm, hM, _⟩ := top_data hW
  have ha : Triv (precomp (emb0 (w + 1))
      (fun z : Fin (2 * (w + 2)) → Bool => z (pos 0 0) && z (pos 1 0))) :=
    Or.inl ⟨false, funext fun z => by simp [precomp]⟩
  have ho : Triv (precomp (emb0 (w + 1))
      (fun z : Fin (2 * (w + 2)) → Bool => z (pos 0 0) || z (pos 1 0))) :=
    Or.inl ⟨false, funext fun z => by simp [precomp]⟩
  refine contr_drop (emb0 (w + 1)) (emb0_atom (w + 1)) L _ ?_ ?_
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact ⟨_, hm, and_not_triv' hxy, rfl⟩
    · exact ⟨_, hM, or_not_triv' hxy, rfl⟩
  · intro f _ hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with e | e
    · exact (triv_congr (cmp_congr _ e)).2 ha
    · exact (triv_congr (cmp_congr _ e)).2 ho

/-- **One extra contraction death is one more kill** (the "+1 if one exists" version of SL1-SL3). -/
theorem top_sl3_plus_one {w : ℕ} {L : List (BF (2 * (w + 2)))}
    (hW : ∀ p, IsWire L.toFinset (fun z => sort2 (w + 2) z p))
    {i : ℕ} {f : BF (2 * (w + 2))} (hi : L[i]? = some f) (hT : ¬Triv f)
    (hc : ContrCond (emb0 (w + 1)) (L.take i) f) (hfirst : ∀ g ∈ L.take i, norm g ≠ norm f)
    (hnot : norm f ∉ TopKills w L) :
    N (L.toFinset.image (precomp (emb0 (w + 1)))) + (TopKills w L).card + 1 ≤
      N L.toFinset := by
  have hb := top_contr_bound hW
  have hsub : insert (norm f) (TopKills w L) ⊆ TopKillsC w L := by
    intro k hk
    rcases Finset.mem_insert.1 hk with rfl | hk
    · refine Finset.mem_union_left _ ?_
      simp only [CK, Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨f, List.mem_toFinset.2 (List.mem_of_getElem? hi), rfl⟩, i, f, hi, rfl, hT, hc,
        hfirst⟩
    · exact topKills_subset w L hk
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot] at this
  omega

/-- If five classes die by contraction, the top layer loses five. -/
theorem step5_of_contr5 {w : ℕ} {S : Finset (BF (2 * (w + 2)))} {L : List (BF (2 * (w + 2)))}
    (hL : L.toFinset = S) (hW : ∀ p, IsWire S (fun z => sort2 (w + 2) z p))
    (h5 : 5 ≤ (TopKillsC w L).card) : N (S.image (precomp (emb0 (w + 1)))) + 5 ≤ N S := by
  subst hL
  have := top_contr_bound hW
  omega

/-! ### Affine members in `(x, y)` -/

/-- Set the variables `x, y` to `a, b`. -/
def cof {m : ℕ} (x y : Fin m) (a b : Bool) (z : Fin m → Bool) : Fin m → Bool :=
  upd x a (upd y b z)

/-- `f` is affine in `(x, y)`: the XOR of its four cofactors vanishes (`Δ f = 0`). -/
def Aff {m : ℕ} (x y : Fin m) (f : BF m) : Prop :=
  ∀ z, xor (xor (f (cof x y false false z)) (f (cof x y false true z)))
    (xor (f (cof x y true false z)) (f (cof x y true true z))) = false

/-- A binary operation that is affine: `op a b = α ⊕ βa ⊕ γb`. -/
def AffOp (op : Bool → Bool → Bool) : Prop :=
  ∃ α β γ : Bool, ∀ a b, op a b = xor α (xor (β && a) (γ && b))

theorem cof_x {m : ℕ} (x y : Fin m) (a b : Bool) (z : Fin m → Bool) : cof x y a b z x = a := by
  simp [cof, upd]

theorem cof_y {m : ℕ} {x y : Fin m} (hxy : x ≠ y) (a b : Bool) (z : Fin m → Bool) :
    cof x y a b z y = b := by
  simp [cof, upd, Function.update_of_ne hxy.symm]

theorem cof_o {m : ℕ} {x y i : Fin m} (hx : i ≠ x) (hy : i ≠ y) (a b : Bool)
    (z : Fin m → Bool) : cof x y a b z i = z i := by
  simp [cof, upd, Function.update_of_ne hx, Function.update_of_ne hy]

theorem aff_triv {m : ℕ} {x y : Fin m} (hxy : x ≠ y) {f : BF m} (hT : Triv f) : Aff x y f := by
  rcases hT with ⟨c, rfl⟩ | ⟨i, b, rfl⟩
  · intro z; simp
  · intro z
    by_cases hx : i = x
    · subst hx; simp only [cof_x]; cases b <;> simp
    · by_cases hy : i = y
      · subst hy; simp only [cof_y hxy]; cases b <;> simp
      · simp only [cof_o hx hy]; cases b <;> simp

theorem not4 (a b c d : Bool) :
    xor (xor a b) (xor c d) = false → xor (xor (!a) (!b)) (xor (!c) (!d)) = false := by
  revert a b c d; decide

theorem aff_not {m : ℕ} {x y : Fin m} {f : BF m} (h : Aff x y f) : Aff x y (fun z => !f z) :=
  fun z => not4 _ _ _ _ (h z)

theorem aff_norm {m : ℕ} {x y : Fin m} {f : BF m} (h : Aff x y f) : Aff x y (norm f) := by
  rcases norm_cases f with e | e <;> rw [e]
  · exact h
  · exact aff_not h

theorem aff_of_norm {m : ℕ} {x y : Fin m} {f : BF m} (h : Aff x y (norm f)) : Aff x y f := by
  rcases norm_cases f with e | e <;> rw [e] at h
  · exact h
  · have := aff_not h
    simpa using this

theorem bool_aff (α β γ a0 a1 a2 a3 b0 b1 b2 b3 : Bool) :
    xor (xor a0 a1) (xor a2 a3) = false → xor (xor b0 b1) (xor b2 b3) = false →
    xor (xor (xor α (xor (β && a0) (γ && b0))) (xor α (xor (β && a1) (γ && b1))))
      (xor (xor α (xor (β && a2) (γ && b2))) (xor α (xor (β && a3) (γ && b3)))) = false := by
  revert α β γ a0 a1 a2 a3 b0 b1 b2 b3; decide +kernel

/-- Affine operations on affine members give affine members. -/
theorem aff_op {m : ℕ} {x y : Fin m} {op : Bool → Bool → Bool} (hop : AffOp op) {u v : BF m}
    (hu : Aff x y u) (hv : Aff x y v) : Aff x y (fun z => op (u z) (v z)) := by
  obtain ⟨α, β, γ, h⟩ := hop
  intro z
  simp only [h]
  exact bool_aff α β γ _ _ _ _ _ _ _ _ (hu z) (hv z)

/-- **First non-affine member.** In a derivation order containing a member non-affine in
`(x, y)`, the first such member is a gate `op(u, v)` on two affine wires with `op` not affine
(AND-type); all earlier members are affine. -/
theorem first_nonaffine_gate {m : ℕ} {x y : Fin m} (hxy : x ≠ y) {L : List (BF m)}
    (hL : SLOrder L) (hex : ∃ f ∈ L, ¬Aff x y f) :
    ∃ (i : ℕ) (f : BF m) (op : Bool → Bool → Bool) (u v : BF m),
      L[i]? = some f ∧ ¬Aff x y f ∧ (∀ j g, j < i → L[j]? = some g → Aff x y g) ∧
      (Atom u ∨ u ∈ L.take i) ∧ (Atom v ∨ v ∈ L.take i) ∧ Aff x y u ∧ Aff x y v ∧
      f = (fun z => op (u z) (v z)) ∧ ¬AffOp op := by
  have hex' : ∃ i : ℕ, ∃ f, L[i]? = some f ∧ ¬Aff x y f := by
    obtain ⟨f, hf, hn⟩ := hex
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hf
    exact ⟨i, f, hi, hn⟩
  classical
  let i := Nat.find hex'
  obtain ⟨f, hf, hnf⟩ := Nat.find_spec hex'
  have hbefore : ∀ j g, j < i → L[j]? = some g → Aff x y g := by
    intro j g hj hg
    by_contra hna
    exact Nat.find_min hex' hj ⟨g, hg, hna⟩
  obtain ⟨op, u, v, hu, hv, rfl⟩ := hL i f hf
  have wire_aff : ∀ w, (Atom w ∨ w ∈ L.take i) → Aff x y w := by
    intro w hw
    rcases hw with hw | hw
    · exact aff_triv hxy (atom_triv hw)
    · obtain ⟨j, hj, hjw⟩ := exists_getElem?_of_mem_take hw
      exact hbefore j w hj hjw
  refine ⟨i, _, op, u, v, hf, hnf, hbefore, hu, hv, wire_aff u hu, wire_aff v hv, rfl, ?_⟩
  intro hop
  exact hnf (aff_op hop (wire_aff u hu) (wire_aff v hv))

/-- A non-affine operation has `Δ = 1`: it is AND-type. -/
theorem delta_of_not_affOp {op : Bool → Bool → Bool} (h : ¬AffOp op) :
    xor (xor (op false false) (op false true)) (xor (op true false) (op true true)) = true := by
  by_contra hc
  apply h
  refine ⟨op false false, xor (op false false) (op true false),
    xor (op false false) (op false true), ?_⟩
  intro a b
  cases a <;> cases b <;>
  · revert hc
    generalize op false false = p
    generalize op false true = q
    generalize op true false = r
    generalize op true true = s
    revert p q r s; decide

/-! ### The sorter is not affine, and the unrelated-images consequence -/

theorem val_key_lt_second {w : ℕ} {z : Fin (2 * (w + 2)) → Bool}
    (htop : z (pos 0 0) = z (pos 1 0)) (h0 : z (pos 0 1) = true) (h1 : z (pos 1 1) = false) :
    val (key z 1) < val (key z 0) := by
  rw [val_cons (key z 1), val_cons (key z 0)]
  rw [val_cons (fun j : Fin (w+1) => key z 1 j.succ), val_cons (fun j : Fin (w+1) => key z 0 j.succ)]
  have hlt := val_lt (fun j : Fin w => key z 1 j.succ.succ)
  have e0 : key z 0 0 = key z 1 0 := htop
  have e1 : key z 0 (Fin.succ 0) = true := by simpa [key] using h0
  have e2 : key z 1 (Fin.succ 0) = false := by simpa [key] using h1
  rw [e0, e1, e2]
  simp only [Bool.toNat_true, Bool.toNat_false]
  have : 0 < 2 ^ w := by positivity
  omega

/-- The low output of the sorter has `Δ ≠ 0`: it is not affine in the top bits. -/
theorem lowOut_notAff (w : ℕ) : ¬Aff (pos 0 0 : Fin (2 * (w + 2))) (pos 1 0) (lowOut w) := by
  intro h
  have h4 := h (fun p => decide (p = pos 0 1))
  simp only [lowOut] at h4
  have e00 : sort2 (w + 2) (cof (pos 0 0) (pos 1 0) false false (fun p => decide (p = pos 0 1)))
      (pos 0 1) = false :=
    low_zero1 (by intro j; simp [cof, upd, Function.update_apply, pos_eq_iff])
      (by simp [cof, upd, Function.update_apply, pos_eq_iff])
  have e01 : sort2 (w + 2) (cof (pos 0 0) (pos 1 0) false true (fun p => decide (p = pos 0 1)))
      (pos 0 1) = true := by
    rw [low_lt (by simp [cof, upd, Function.update_apply, pos_eq_iff])
      (by simp [cof, upd, Function.update_apply, pos_eq_iff])]
    simp [cof, upd, Function.update_apply, pos_eq_iff]
  have e10 : sort2 (w + 2) (cof (pos 0 0) (pos 1 0) true false (fun p => decide (p = pos 0 1)))
      (pos 0 1) = false := by
    rw [low_gt (by simp [cof, upd, Function.update_apply, pos_eq_iff])
      (by simp [cof, upd, Function.update_apply, pos_eq_iff])]
    simp [cof, upd, Function.update_apply, pos_eq_iff]
  have e11 : sort2 (w + 2) (cof (pos 0 0) (pos 1 0) true true (fun p => decide (p = pos 0 1)))
      (pos 0 1) = false := by
    rw [sort2_of_gt (val_key_lt_second
      (by simp [cof, upd, Function.update_apply, pos_eq_iff])
      (by simp [cof, upd, Function.update_apply, pos_eq_iff])
      (by simp [cof, upd, Function.update_apply, pos_eq_iff]))]
    simp [cof, upd, Function.update_apply, pos_eq_iff, Equiv.swap_apply_def]
  rw [e00, e01, e10, e11] at h4
  simp at h4

/-- **Condition (iv).** In the top layer, a first non-affine member exists; it is a gate on two
affine wires, AND-type, and unless its class is already among the dying classes
(`TopKillsC`) the images of its two inputs are non-constant and unrelated. -/
theorem first_nonaffine_unrelated {w : ℕ} {L : List (BF (2 * (w + 2)))} (hL : SLOrder L)
    (hW : ∀ p, IsWire L.toFinset (fun z => sort2 (w + 2) z p)) :
    ∃ (i : ℕ) (f : BF (2 * (w + 2))) (op : Bool → Bool → Bool) (u v : BF (2 * (w + 2))),
      L[i]? = some f ∧ ¬Aff (pos 0 0) (pos 1 0) f ∧ f = (fun z => op (u z) (v z)) ∧
      (Atom u ∨ u ∈ L.take i) ∧ (Atom v ∨ v ∈ L.take i) ∧ ¬AffOp op ∧
      (norm f ∈ TopKillsC w L ∨
        ((¬∃ b, precomp (emb0 (w + 1)) u = fun _ => b) ∧
         (¬∃ b, precomp (emb0 (w + 1)) v = fun _ => b) ∧
         norm (precomp (emb0 (w + 1)) u) ≠ norm (precomp (emb0 (w + 1)) v))) := by
  have hxy : (pos 0 0 : Fin (2 * (w + 2))) ≠ pos 1 0 := by simp [pos_eq_iff]
  obtain ⟨_, _, hoS⟩ := top_data hW
  obtain ⟨i, f, op, u, v, hi, hnf, hbefore, hu, hv, _, _, hf, hop⟩ :=
    first_nonaffine_gate hxy hL ⟨lowOut w, List.mem_toFinset.1 hoS, lowOut_notAff w⟩
  refine ⟨i, f, op, u, v, hi, hnf, hf, hu, hv, hop, ?_⟩
  by_cases hk : norm f ∈ TopKillsC w L
  · exact Or.inl hk
  right
  have hT : ¬Triv f := fun h => hnf (aff_triv hxy h)
  have hfirst : ∀ g ∈ L.take i, norm g ≠ norm f := by
    intro g hg hgn
    obtain ⟨j, hj, hjg⟩ := exists_getElem?_of_mem_take hg
    exact hnf (aff_of_norm (hgn ▸ aff_norm (hbefore j g hj hjg)))
  have hnc : ¬((∃ b, precomp (emb0 (w + 1)) u = fun _ => b) ∨
      (∃ b, precomp (emb0 (w + 1)) v = fun _ => b) ∨
      norm (precomp (emb0 (w + 1)) u) = norm (precomp (emb0 (w + 1)) v)) := by
    intro hc
    apply hk
    refine Finset.mem_union_left _ ?_
    simp only [CK, Finset.mem_filter, Finset.mem_image]
    exact ⟨⟨f, List.mem_toFinset.2 (List.mem_of_getElem? hi), rfl⟩, i, f, hi, rfl, hT,
      ⟨op, u, v, hu, hv, hf, hc⟩, hfirst⟩
  simp only [not_or] at hnc
  exact ⟨hnc.1, hnc.2.1, hnc.2.2⟩

/-! ### The remaining open core -/

/-- **OPEN (AM-0 core).** The thin masked statement in the case where the top layer has at most
four classes that die by contraction (readers, `AND`, `OR`, and all SL1-SL3 deaths):
`|TopKillsC| ≤ 4`.

By the definition of `TopKillsC` this packages conditions (i)-(iii) of section 12: no member
outside the dropped classes reads `AND`/`OR` (SL1) or a constant-image member (SL2), and every
other gate has non-constant, pairwise unrelated input images (SL3). Condition (iv) is
`first_nonaffine_unrelated`: the first non-affine member is an AND-type gate on affine wires
whose inputs have unrelated non-constant images (or it is a dying class). What is open: the
fifth kill in this configuration (it must come from a merge not of contraction type, or from the
sorter semantics beyond `Δ ≠ 0`). -/
def TwoKeyAM0Open : Prop :=
  ∀ (w : ℕ) (S : Finset (BF (2 * (w + 2)))) (L : List (BF (2 * (w + 2)))), SL S →
    (∀ p, IsWire S (fun z => sort2 (w + 2) z p)) → L.toFinset = S → SLOrder L →
    ∀ (g : BF (2 * (w + 2))) (t t' : Fin (2 * (w + 2))), g ∈ S → ¬Triv g →
      ¬Sym2 (pos 0 0) (pos 1 0) g →
      ((t = pos 0 0 ∧ t' = pos 1 0) ∨ (t = pos 1 0 ∧ t' = pos 0 0)) →
      (∀ c, Triv (precomp (upd t c) g) ∨ ∃ h ∈ S, ¬Triv h ∧ Sym2 (pos 0 0) (pos 1 0) h ∧
        norm (precomp (upd t c) h) = norm (precomp (upd t c) g)) →
      (KSet S (pos 0 0) (pos 1 0) g).card = 3 →
      Mask.Masked t' false (S.image (precomp (upd t false))) →
      (TopKillsC w L).card ≤ 4 →
      N (S.image (precomp (emb0 (w + 1)))) + 5 ≤ N S

/-- `TwoKeyAM0Open` implies `TwoKeyCoreOpen`. -/
theorem twoKeyCoreOpen_of_am0 (H : TwoKeyAM0Open) : TwoKeyCoreOpen := by
  intro w S L hS hW hL hLo g t t' hg hgT hgP hrel hgc hK hMk _
  by_cases h5 : 5 ≤ (TopKillsC w L).card
  · exact step5_of_contr5 hL hW h5
  · exact H w S L hS hW hL hLo g t t' hg hgT hgP hrel hgc hK hMk (by omega)

/-- **CONDITIONAL on `TwoKeyAM0Open`.** The width step for two keys costs five. -/
theorem widthStep_two_five_of_am0 (H : TwoKeyAM0Open) : WidthStep 2 5 :=
  widthStep_two_five_of_core (twoKeyCoreOpen_of_am0 H)

/-- **CONDITIONAL on `TwoKeyAM0Open`.** Two keys of `w ≥ 2` bits: `5 * w - 3` classes. -/
theorem sortFamBound_two_5w_of_am0 (H : TwoKeyAM0Open) {w : ℕ} (hw : 2 ≤ w) :
    SortFamBound 2 w (5 * w - 3) :=
  sortFamBound_two_5w_of_core (twoKeyCoreOpen_of_am0 H) hw

end SortVsCheck

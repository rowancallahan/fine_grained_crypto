module

public import SortVsCheck.Nand.Checker
public import SortVsCheck.TwoKeyFive

/-!
# SIDE STATEMENT: NAND basis. Two keys: `5w − 1` gates, strict separation for every `w ≥ 1`

Count, in a NAND straight-line family, the members that are not atoms (constants or positive
literals): `NF`. Negations are NOT identified (in NAND an inverter is a gate).

Peeling the top bit pair `x = a₀, y = b₀ := 0` kills five members (`nf_step`):
* the outputs `x ∧ y` and `x ∨ y` (they become `0`);
* two distinct inputs of those two output gates (they become `1`): an input `r` of the AND gate
  satisfies `r ∧ s = ¬(x ∧ y)`, an input of the OR gate `p ∧ q = ¬(x ∨ y)`;
* the first member that is not symmetric in `(x, y)`: it reads `x` or `y` directly, so it
  becomes `1`. A function that is constant on the points with `x ≠ y` is symmetric, which
  separates it from the inputs above.
With the base `4` (outputs and two inputs) this gives `NF ≥ 5w − 1` (`nand_sorter_two_5w`),
against the NAND checker's `5w − 3` (`exists_checker_nand`): `strictSeparationNand_two`.
-/

@[expose] public section

namespace SortVsCheck.Nand.TwoKey
open Cslib.Circuits SortVsCheck

open scoped Classical

/-! ### NAND straight-line families -/

/-- NAND straight-line families: built by adding `¬(u ∧ v)` for two wires `u`, `v`. -/
inductive NSL {m : ℕ} : Finset (BF m) → Prop
  | empty : NSL ∅
  | step {S : Finset (BF m)} (u v : BF m) : NSL S → IsWire S u → IsWire S v →
      NSL (insert (fun z => !(u z && v z)) S)

/-- Members that are not atoms (no identification of complements). -/
noncomputable def NF {m : ℕ} (S : Finset (BF m)) : ℕ := (S.filter fun f => ¬Atom f).card

theorem NF_le_card {m : ℕ} (S : Finset (BF m)) : NF S ≤ S.card := Finset.card_filter_le _ _

theorem isWire_insert {m : ℕ} {S : Finset (BF m)} {u : BF m} (a : BF m) (h : IsWire S u) :
    IsWire (insert a S) u :=
  h.imp_right (Finset.mem_insert_of_mem)

theorem nsl_gateSet {n g : ℕ} (p : Program nandSig n g) : NSL (gateSet p nandI) := by
  induction p with
  | empty => simpa [gateSet] using (NSL.empty (m := n))
  | @gate g p line ih =>
    rw [gateSet_gate]
    have e : (p.gate line).gateFunction nandI (Fin.last g) =
        fun x => !(p.wireFunction nandI (line.wires 0) x &&
          p.wireFunction nandI (line.wires 1) x) := by
      rw [Program.gateFunction_gate_last]
      rfl
    rw [e]
    exact NSL.step _ _ ih (isWire_wireFunction p nandI _) (isWire_wireFunction p nandI _)

theorem nsl_cmp {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool)) (he : ∀ p, Atom (fun y => e y p))
    {S : Finset (BF m)} (h : NSL S) : NSL (S.image (precomp e)) := by
  induction h with
  | empty => simpa using (NSL.empty (m := n))
  | step u v _ hu hv ih =>
    rw [Finset.image_insert]
    exact NSL.step (precomp e u) (precomp e v) ih (isWire_cmp e he hu) (isWire_cmp e he hv)

theorem nsl_mem {m : ℕ} {S : Finset (BF m)} (h : NSL S) {f : BF m} (hf : f ∈ S) :
    ∃ u v, IsWire S u ∧ IsWire S v ∧ f = fun z => !(u z && v z) := by
  induction h with
  | empty => simp at hf
  | step u v _ hu hv ih =>
    rcases Finset.mem_insert.1 hf with rfl | hf
    · exact ⟨u, v, isWire_insert _ hu, isWire_insert _ hv, rfl⟩
    · obtain ⟨a, b, ha, hb, rfl⟩ := ih hf
      exact ⟨a, b, isWire_insert _ ha, isWire_insert _ hb, rfl⟩

theorem atom_precomp {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool))
    (he : ∀ p, Atom (fun y => e y p)) {f : BF m} (h : Atom f) : Atom (precomp e f) := by
  rcases h with ⟨b, rfl⟩ | ⟨i, rfl⟩
  · exact Or.inl ⟨b, rfl⟩
  · exact he i

/-- **Counting.** Members of `D ⊆ S` that are not atoms but become atoms under `e` are lost. -/
theorem NF_image_add {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool))
    (he : ∀ p, Atom (fun y => e y p)) {S D : Finset (BF m)} (hDS : D ⊆ S)
    (hD : ∀ d ∈ D, ¬Atom d ∧ Atom (precomp e d)) :
    NF (S.image (precomp e)) + D.card ≤ NF S := by
  have hsub : (S.image (precomp e)).filter (fun f => ¬Atom f) ⊆
      ((S.filter fun f => ¬Atom f) \ D).image (precomp e) := by
    intro f' hf'
    obtain ⟨hmem, hna⟩ := Finset.mem_filter.1 hf'
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hmem
    refine Finset.mem_image.2 ⟨f, ?_, rfl⟩
    refine Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨hf, fun ha => hna (atom_precomp e he ha)⟩, ?_⟩
    exact fun hfD => hna (hD f hfD).2
  have hDf : D ⊆ S.filter fun f => ¬Atom f :=
    fun d hd => Finset.mem_filter.2 ⟨hDS hd, (hD d hd).1⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_sdiff_of_subset hDf] at h1
  unfold NF
  have := Finset.card_le_card hDf
  omega

/-! ### Symmetry facts -/

theorem swap_eq_self {m : ℕ} {x y : Fin m} {z : Fin m → Bool} (h : z x = z y) :
    (fun p => z (Equiv.swap x y p)) = z := by
  funext p
  by_cases hx : p = x
  · subst hx; simp [h]
  · by_cases hy : p = y
    · subst hy; simp [h]
    · simp [Equiv.swap_apply_of_ne_of_ne hx hy]

/-- A function constant (value `b`) on all points with `x ≠ y` is symmetric in `(x, y)`. -/
theorem sym_of_off {m : ℕ} {x y : Fin m} (hxy : x ≠ y) {g : BF m} (b : Bool)
    (h : ∀ z : Fin m → Bool, z x ≠ z y → g z = b) : Sym2 x y g := by
  intro z
  by_cases hz : z x = z y
  · rw [swap_eq_self hz]
  · have h' : (fun p => z (Equiv.swap x y p)) x ≠ (fun p => z (Equiv.swap x y p)) y := by
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]; exact fun e => hz e.symm
    rw [h _ h', h _ hz]

/-- The point with `x := a`, `y := b`, all other variables `false`. -/
def pt {m : ℕ} (x y : Fin m) (a b : Bool) : Fin m → Bool :=
  fun i => if i = x then a else if i = y then b else false

theorem pt_x {m : ℕ} (x y : Fin m) (a b : Bool) : pt x y a b x = a := by simp [pt]

theorem pt_y {m : ℕ} {x y : Fin m} (hxy : x ≠ y) (a b : Bool) : pt x y a b y = b := by
  simp [pt, hxy.symm]

/-! ### The kill lemma for the inputs of the two top output gates -/

section Inputs

variable {m : ℕ} {x y : Fin m} (hxy : x ≠ y) {r s p q : BF m}
  (hA : ∀ z, (!(r z && s z)) = (z x && z y)) (hO : ∀ z, (!(p z && q z)) = (z x || z y))
include hxy hA hO

theorem rs_off (z : Fin m → Bool) (hz : z x ≠ z y) : r z = true ∧ s z = true := by
  have h := hA z
  have e : (z x && z y) = false := by
    clear hA hO; cases hx : z x <;> cases hy : z y <;> simp_all
  rw [e] at h
  clear hA hO
  cases hr : r z <;> cases hs : s z <;> simp_all

theorem pq_off (z : Fin m → Bool) (hz : z x ≠ z y) : (p z && q z) = false := by
  have h := hO z
  have e : (z x || z y) = true := by
    clear hA hO; cases hx : z x <;> cases hy : z y <;> simp_all
  rw [e] at h
  clear hA hO
  cases hp : p z <;> cases hq : q z <;> simp_all

theorem all_zero (z : Fin m → Bool) (hx : z x = false) (hy : z y = false) :
    r z = true ∧ s z = true ∧ p z = true ∧ q z = true := by
  have h1 := hA z; have h2 := hO z
  rw [hx, hy] at h1 h2
  clear hA hO
  cases hr : r z <;> cases hs : s z <;> cases hp : p z <;> cases hq : q z <;> simp_all

/-- One of `r, s` is not constant. -/
theorem rs_nonconst : ∃ u, (u = r ∨ u = s) ∧ ¬∃ b, u = fun _ => b := by
  by_contra hc
  push_neg at hc
  obtain ⟨b1, hb1⟩ := hc r (Or.inl rfl)
  obtain ⟨b2, hb2⟩ := hc s (Or.inr rfl)
  have h0 := hA (pt x y false false)
  have h1 := hA (pt x y true true)
  rw [hb1, hb2] at h0 h1
  simp [pt_x, pt_y hxy] at h0 h1
  simp [h0.1, h0.2] at h1

/-- Two distinct non-constant inputs, both different from any non-symmetric `g`. -/
theorem two_inputs (g : BF m) (hg : ¬Sym2 x y g ∨ g = fun _ => true) :
    ∃ u₁ u₂, (u₁ = r ∨ u₁ = s) ∧ (u₂ = p ∨ u₂ = q ∨ u₂ = s) ∧ u₁ ≠ u₂ ∧ u₁ ≠ g ∧ u₂ ≠ g ∧
      (¬∃ b, u₁ = fun _ => b) ∧ (¬∃ b, u₂ = fun _ => b) := by
  obtain ⟨u₁, hu₁, hnc⟩ := rs_nonconst hxy hA hO
  have hon : ∀ z : Fin m → Bool, z x ≠ z y → u₁ z = true := by
    intro z hz; rcases hu₁ with rfl | rfl
    · exact (rs_off hxy hA hO z hz).1
    · exact (rs_off hxy hA hO z hz).2
  have hsym₁ : Sym2 x y u₁ := sym_of_off hxy true hon
  have hg₁ : u₁ ≠ g := by
    rintro rfl
    rcases hg with hg | hg
    · exact hg hsym₁
    · exact hnc ⟨true, hg⟩
  have hz10 : pt x y true false x ≠ pt x y true false y := by simp [pt_x, pt_y hxy]
  -- the good candidates among `p, q`
  by_cases hp : p ≠ g ∧ (¬∃ b, p = fun _ => b) ∧ p ≠ u₁
  · exact ⟨u₁, p, hu₁, Or.inl rfl, hp.2.2.symm, hg₁, hp.1, hnc, hp.2.1⟩
  by_cases hq : q ≠ g ∧ (¬∃ b, q = fun _ => b) ∧ q ≠ u₁
  · exact ⟨u₁, q, hu₁, Or.inr (Or.inl rfl), hq.2.2.symm, hg₁, hq.1, hnc, hq.2.1⟩
  exfalso
  -- each of `p, q` is `g`, constant, or `u₁`; constants are `true`
  have const_true : ∀ u, (u = p ∨ u = q) → (∃ b, u = fun _ => b) → u = fun _ => true := by
    rintro u hu ⟨b, rfl⟩
    have := all_zero hxy hA hO (pt x y false false) (pt_x x y false false) (pt_y hxy false false)
    rcases hu with rfl | rfl
    · rw [show b = true by simpa using this.2.2.1]
    · rw [show b = true by simpa using this.2.2.2]
  have cases_p : p = g ∨ ∀ z : Fin m → Bool, z x ≠ z y → p z = true := by
    push_neg at hp
    by_cases hpg : p = g
    · exact Or.inl hpg
    right
    by_cases hpc : ∃ b, p = fun _ => b
    · intro z _; rw [const_true p (Or.inl rfl) hpc]
    · intro z hz; rw [hp hpg (fun b hb => hpc ⟨b, hb⟩)]; exact hon z hz
  have cases_q : q = g ∨ ∀ z : Fin m → Bool, z x ≠ z y → q z = true := by
    push_neg at hq
    by_cases hqg : q = g
    · exact Or.inl hqg
    right
    by_cases hqc : ∃ b, q = fun _ => b
    · intro z _; rw [const_true q (Or.inr rfl) hqc]
    · intro z hz; rw [hq hqg (fun b hb => hqc ⟨b, hb⟩)]; exact hon z hz
  have hgsym : ¬Sym2 x y g := by
    rcases hg with hg | rfl
    · exact hg
    · -- `g` constant true: then `p, q` are each `true` off the diagonal
      intro _
      have hp' : p (pt x y true false) = true := by
        rcases cases_p with h | h
        · rw [h]
        · exact h _ hz10
      have hq' : q (pt x y true false) = true := by
        rcases cases_q with h | h
        · rw [h]
        · exact h _ hz10
      have := pq_off hxy hA hO _ hz10
      rw [hp', hq'] at this; simp at this
  apply hgsym
  rcases cases_p with hpg | hpo <;> rcases cases_q with hqg | hqo
  · -- p = q = g: g = ¬(x ∨ y) is false off the diagonal
    refine sym_of_off hxy false fun z hz => ?_
    have := pq_off hxy hA hO z hz
    rw [hpg, hqg] at this; simpa using this
  · refine sym_of_off hxy false fun z hz => ?_
    have := pq_off hxy hA hO z hz
    rw [hpg, hqo z hz] at this; simpa using this
  · refine sym_of_off hxy false fun z hz => ?_
    have := pq_off hxy hA hO z hz
    rw [hqg, hpo z hz] at this; simpa using this
  · exfalso
    have := pq_off hxy hA hO _ hz10
    rw [hpo _ hz10, hqo _ hz10] at this; simp at this

end Inputs

/-! ### First non-symmetric member -/

theorem nsl_first_nonsym {m : ℕ} {S : Finset (BF m)} (h : NSL S) {x y : Fin m}
    (hns : ∃ f ∈ S, ¬Sym2 x y f) :
    ∃ g ∈ S, ¬Sym2 x y g ∧ ∃ (t : Fin m) (v : BF m), (t = x ∨ t = y) ∧ g = fun z => !(z t && v z) := by
  induction h with
  | empty => simp at hns
  | @step S u v hS hu hv ih =>
    by_cases hold : ∃ f ∈ S, ¬Sym2 x y f
    · obtain ⟨g, hg, h1, h2⟩ := ih hold
      exact ⟨g, Finset.mem_insert_of_mem hg, h1, h2⟩
    · push_neg at hold
      obtain ⟨f, hf, hfn⟩ := hns
      rcases Finset.mem_insert.1 hf with rfl | hf
      · have wsym : ∀ a, IsWire S a → Sym2 x y a ∨ ∃ t, (t = x ∨ t = y) ∧ a = fun z => z t := by
          intro a ha
          rcases ha with (⟨b, rfl⟩ | ⟨i, rfl⟩) | ha
          · exact Or.inl fun _ => rfl
          · by_cases hi : i = x ∨ i = y
            · exact Or.inr ⟨i, hi, rfl⟩
            · push_neg at hi
              exact Or.inl fun z => by simp [Equiv.swap_apply_of_ne_of_ne hi.1 hi.2]
          · exact Or.inl (hold a ha)
        rcases wsym u hu with hsu | ⟨t, ht, rfl⟩
        · rcases wsym v hv with hsv | ⟨t, ht, rfl⟩
          · exact absurd (sym2_op (fun a b => !(a && b)) u v hsu hsv) hfn
          · refine ⟨_, Finset.mem_insert_self _ _, hfn, t, u, ht, ?_⟩
            funext z; simp [Bool.and_comm]
        · exact ⟨_, Finset.mem_insert_self _ _, hfn, t, v, ht, rfl⟩
      · exact absurd (hold f hf) hfn

/-! ### The top pair: outputs, inputs, the first non-symmetric member -/

section Top

variable {w : ℕ}

local notation "X" => (pos 0 0 : Fin (2 * (w + 1)))
local notation "Y" => (pos 1 0 : Fin (2 * (w + 1)))

theorem xy_ne : (X : Fin (2 * (w + 1))) ≠ Y := by simp [pos_eq_iff]

/-- A wire that is `true` on the all-`false` point and not constant is a member, not an atom. -/
theorem mem_of_wire {S : Finset (BF (2 * (w + 1)))} {u : BF (2 * (w + 1))} (hu : IsWire S u)
    (h0 : u (fun _ => false) = true) (hnc : ¬∃ b, u = fun _ => b) : u ∈ S ∧ ¬Atom u := by
  have hna : ¬Atom u := by
    rintro (h | ⟨i, rfl⟩)
    · exact hnc h
    · simp at h0
  exact ⟨hu.resolve_left hna, hna⟩

theorem andOut_notAtom :
    ¬Atom (fun z : Fin (2 * (w + 1)) → Bool => z X && z Y) := by
  rintro (⟨b, hb⟩ | ⟨i, hi⟩)
  · have h0 := congrFun hb (fun _ => false); have h1 := congrFun hb (fun _ => true)
    simp at h0 h1; simp [h0] at h1
  · by_cases hix : i = X
    · subst hix
      have := congrFun hi (fun p => decide (p = X)); simp [xy_ne.symm] at this
    · have := congrFun hi (fun p => decide (p = i)); simp [Ne.symm hix] at this

theorem orOut_notAtom :
    ¬Atom (fun z : Fin (2 * (w + 1)) → Bool => z X || z Y) := by
  rintro (⟨b, hb⟩ | ⟨i, hi⟩)
  · have h0 := congrFun hb (fun _ => false); have h1 := congrFun hb (fun _ => true)
    simp at h0 h1; simp [h0] at h1
  · by_cases hix : i = X
    · subst hix
      have := congrFun hi (fun p => !decide (p = X)); simp [xy_ne.symm] at this
    · have := congrFun hi (fun p => !decide (p = i)); simp [Ne.symm hix] at this

/-- The data of the top pair in a NAND family containing the two-key outputs. -/
theorem top_gates {S : Finset (BF (2 * (w + 1)))} (hS : NSL S)
    (hW : ∀ p, IsWire S (fun z => sort2 (w + 1) z p)) :
    (fun z => z X && z Y) ∈ S ∧ (fun z => z X || z Y) ∈ S ∧
    ∃ r s p q, IsWire S r ∧ IsWire S s ∧ IsWire S p ∧ IsWire S q ∧
      (∀ z, (!(r z && s z)) = (z X && z Y)) ∧ (∀ z, (!(p z && q z)) = (z X || z Y)) := by
  have hA : IsWire S (fun z : Fin (2 * (w + 1)) → Bool => z X && z Y) := by
    have e : (fun z : Fin (2 * (w + 1)) → Bool => z X && z Y) =
        fun z => sort2 (w + 1) z (pos 0 0) := by funext z; rw [sort2_top0]
    rw [e]; exact hW _
  have hO : IsWire S (fun z : Fin (2 * (w + 1)) → Bool => z X || z Y) := by
    have e : (fun z : Fin (2 * (w + 1)) → Bool => z X || z Y) =
        fun z => sort2 (w + 1) z (pos 1 0) := by funext z; rw [sort2_top1]
    rw [e]; exact hW _
  have hAm := hA.resolve_left andOut_notAtom
  have hOm := hO.resolve_left orOut_notAtom
  obtain ⟨r, s, hr, hs, er⟩ := nsl_mem hS hAm
  obtain ⟨p, q, hp, hq, ep⟩ := nsl_mem hS hOm
  exact ⟨hAm, hOm, r, s, p, q, hr, hs, hp, hq, fun z => (congrFun er z).symm,
    fun z => (congrFun ep z).symm⟩

/-- **Base.** A NAND family containing the two-key outputs has at least four non-atoms. -/
theorem nf_base {S : Finset (BF (2 * (w + 1)))} (hS : NSL S)
    (hW : ∀ p, IsWire S (fun z => sort2 (w + 1) z p)) : 4 ≤ NF S := by
  obtain ⟨hA, hO, r, s, p, q, hr, hs, hp, hq, er, ep⟩ := top_gates hS hW
  obtain ⟨u₁, u₂, hu₁, hu₂, h12, -, -, hc₁, hc₂⟩ :=
    two_inputs xy_ne er ep (fun _ => true) (Or.inr rfl)
  have hz := all_zero xy_ne er ep (fun _ => false) rfl rfl
  have w₁ : IsWire S u₁ := by rcases hu₁ with rfl | rfl <;> assumption
  have w₂ : IsWire S u₂ := by rcases hu₂ with rfl | rfl | rfl <;> assumption
  have v₁ : u₁ (fun _ => false) = true := by rcases hu₁ with rfl | rfl <;> simp [hz]
  have v₂ : u₂ (fun _ => false) = true := by rcases hu₂ with rfl | rfl | rfl <;> simp [hz]
  obtain ⟨m₁, a₁⟩ := mem_of_wire w₁ v₁ hc₁
  obtain ⟨m₂, a₂⟩ := mem_of_wire w₂ v₂ hc₂
  let D : Finset (BF (2 * (w + 1))) :=
    {fun z => z X && z Y, fun z => z X || z Y, u₁, u₂}
  have hDS : D ⊆ S.filter fun f => ¬Atom f := by
    intro d hd
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.2 ⟨hA, andOut_notAtom⟩
    · exact Finset.mem_filter.2 ⟨hO, orOut_notAtom⟩
    · exact Finset.mem_filter.2 ⟨m₁, a₁⟩
    · exact Finset.mem_filter.2 ⟨m₂, a₂⟩
  have hne1 : (fun z : Fin (2 * (w + 1)) → Bool => z X && z Y) ≠ fun z => z X || z Y := by
    intro h; have := congrFun h (fun p => decide (p = X)); simp [xy_ne.symm] at this
  have hneA : ∀ u : BF (2 * (w + 1)), u (fun _ => false) = true →
      (fun z : Fin (2 * (w + 1)) → Bool => z X && z Y) ≠ u ∧
      (fun z : Fin (2 * (w + 1)) → Bool => z X || z Y) ≠ u := by
    intro u hu
    exact ⟨fun h => by rw [← h] at hu; simp at hu, fun h => by rw [← h] at hu; simp at hu⟩
  have hcard : D.card = 4 := by
    simp only [D]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using h12
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(hneA u₁ v₁).2, (hneA u₂ v₂).2⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne1, (hneA u₁ v₁).1, (hneA u₂ v₂).1⟩
  unfold NF
  rw [← hcard]
  exact Finset.card_le_card hDS

end Top

/-- **Step.** Peeling the top bit pair of a NAND family containing the two-key outputs on
`w + 2` bits kills at least five non-atoms. -/
theorem nf_step {w : ℕ} {S : Finset (BF (2 * (w + 2)))} (hS : NSL S)
    (hW : ∀ p, IsWire S (fun z => sort2 (w + 2) z p)) :
    NF (S.image (precomp (emb0 (w + 1)))) + 5 ≤ NF S := by
  have hxy : (pos 0 0 : Fin (2 * (w + 2))) ≠ pos 1 0 := by simp [pos_eq_iff]
  obtain ⟨hA, hO, r, s, p, q, hr, hs, hp, hq, er, ep⟩ := top_gates (w := w + 1) hS hW
  -- the first non-symmetric member
  have hlow : lowOut w ∈ S := (hW (pos 0 1)).resolve_left fun h => lowOut_notTriv w (atom_triv h)
  obtain ⟨g, hgS, hgns, t, v, ht, rfl⟩ := nsl_first_nonsym hS ⟨lowOut w, hlow, lowOut_notSym w⟩
  obtain ⟨u₁, u₂, hu₁, hu₂, h12, hg₁, hg₂, hc₁, hc₂⟩ := two_inputs hxy er ep _ (Or.inl hgns)
  have hz := all_zero hxy er ep (fun _ => false) rfl rfl
  have w₁ : IsWire S u₁ := by rcases hu₁ with rfl | rfl <;> assumption
  have w₂ : IsWire S u₂ := by rcases hu₂ with rfl | rfl | rfl <;> assumption
  have v₁ : u₁ (fun _ => false) = true := by rcases hu₁ with rfl | rfl <;> simp [hz]
  have v₂ : u₂ (fun _ => false) = true := by rcases hu₂ with rfl | rfl | rfl <;> simp [hz]
  obtain ⟨m₁, a₁⟩ := mem_of_wire (w := w + 1) w₁ v₁ hc₁
  obtain ⟨m₂, a₂⟩ := mem_of_wire (w := w + 1) w₂ v₂ hc₂
  set g : BF (2 * (w + 2)) := fun z => !(z t && v z) with hgdef
  have vg : g (fun _ => false) = true := by simp [g]
  have hgnc : ¬∃ b, g = fun _ => b := by
    rintro ⟨b, hb⟩; exact hgns (by rw [hb]; exact fun _ => rfl)
  have ag : ¬Atom g := by
    rintro (h | ⟨i, hi⟩)
    · exact hgnc h
    · have := congrFun hi (fun _ => false); simp [g] at this
  -- images under the peel
  have img_true : ∀ u : BF (2 * (w + 2)), (∀ z, z (pos 0 0) = false → z (pos 1 0) = false →
      u z = true) → Atom (precomp (emb0 (w + 1)) u) := by
    intro u hu
    exact Or.inl ⟨true, funext fun z => hu _ (emb0_zero _ _ _) (emb0_zero _ _ _)⟩
  have zr := fun z hx hy => (all_zero hxy er ep z hx hy)
  have i₁ : Atom (precomp (emb0 (w + 1)) u₁) := img_true u₁ fun z hx hy => by
    rcases hu₁ with rfl | rfl
    · exact (zr z hx hy).1
    · exact (zr z hx hy).2.1
  have i₂ : Atom (precomp (emb0 (w + 1)) u₂) := img_true u₂ fun z hx hy => by
    rcases hu₂ with rfl | rfl | rfl
    · exact (zr z hx hy).2.2.1
    · exact (zr z hx hy).2.2.2
    · exact (zr z hx hy).2.1
  have ig : Atom (precomp (emb0 (w + 1)) g) := img_true g fun z hx hy => by
    rcases ht with rfl | rfl <;> simp [g, hx, hy]
  have iA : Atom (precomp (emb0 (w + 1)) (fun z : Fin (2 * (w + 2)) → Bool =>
      z (pos 0 0) && z (pos 1 0))) :=
    Or.inl ⟨false, funext fun z => by simp [precomp]⟩
  have iO : Atom (precomp (emb0 (w + 1)) (fun z : Fin (2 * (w + 2)) → Bool =>
      z (pos 0 0) || z (pos 1 0))) :=
    Or.inl ⟨false, funext fun z => by simp [precomp]⟩
  let D : Finset (BF (2 * (w + 2))) :=
    {fun z => z (pos 0 0) && z (pos 1 0), fun z => z (pos 0 0) || z (pos 1 0), g, u₁, u₂}
  have hne1 : (fun z : Fin (2 * (w + 2)) → Bool => z (pos 0 0) && z (pos 1 0)) ≠
      fun z => z (pos 0 0) || z (pos 1 0) := by
    intro h; have := congrFun h (fun p => decide (p = pos 0 0)); simp [hxy.symm] at this
  have hneA : ∀ u : BF (2 * (w + 2)), u (fun _ => false) = true →
      (fun z : Fin (2 * (w + 2)) → Bool => z (pos 0 0) && z (pos 1 0)) ≠ u ∧
      (fun z : Fin (2 * (w + 2)) → Bool => z (pos 0 0) || z (pos 1 0)) ≠ u := by
    intro u hu
    exact ⟨fun h => by rw [← h] at hu; simp at hu, fun h => by rw [← h] at hu; simp at hu⟩
  have hcard : D.card = 5 := by
    simp only [D]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using h12
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun e => hg₁ e.symm, fun e => hg₂ e.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(hneA g vg).2, (hneA u₁ v₁).2, (hneA u₂ v₂).2⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne1, (hneA g vg).1, (hneA u₁ v₁).1, (hneA u₂ v₂).1⟩
  have hDS : D ⊆ S := by
    intro d hd
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact hA
    · exact hO
    · exact hgS
    · exact m₁
    · exact m₂
  have hD : ∀ d ∈ D, ¬Atom d ∧ Atom (precomp (emb0 (w + 1)) d) := by
    intro d hd
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact ⟨andOut_notAtom (w := w + 1), iA⟩
    · exact ⟨orOut_notAtom (w := w + 1), iO⟩
    · exact ⟨ag, ig⟩
    · exact ⟨a₁, i₁⟩
    · exact ⟨a₂, i₂⟩
  have := NF_image_add (emb0 (w + 1)) (emb0_atom (w + 1)) hDS hD
  rw [hcard] at this
  exact this

/-! ### Induction and the circuit bound -/

/-- Every NAND family containing the two-key outputs on `w` bits has at least `B` non-atoms. -/
def TwoKeyNF (w B : ℕ) : Prop :=
  ∀ S : Finset (BF (2 * w)), NSL S → (∀ p, IsWire S (fun z => sort2 w z p)) → B ≤ NF S

theorem twoKeyNF_succ {w B : ℕ} (h : TwoKeyNF (w + 1) B) : TwoKeyNF (w + 2) (B + 5) := by
  intro S hS hW
  have h5 := nf_step hS hW
  have ih := h (S.image (precomp (emb0 (w + 1)))) (nsl_cmp _ (emb0_atom (w + 1)) hS) (by
    intro p
    obtain ⟨i, j, rfl⟩ := pos_surjective p
    have e : (fun z => sort2 (w + 1) z (pos i j)) =
        precomp (emb0 (w + 1)) (fun z => sort2 (w + 2) z (pos i j.succ)) := by
      funext z; exact (sort2_emb0 (w + 1) z i j).symm
    rw [e]
    exact isWire_cmp _ (emb0_atom (w + 1)) (hW _))
  omega

theorem twoKeyNF_all : ∀ w : ℕ, TwoKeyNF (w + 1) (5 * w + 4)
  | 0 => fun _ hS hW => nf_base (w := 0) hS hW
  | w + 1 => by
    have := twoKeyNF_succ (twoKeyNF_all w)
    rwa [show 5 * w + 4 + 5 = 5 * (w + 1) + 4 by ring] at this

/-- **NAND sorters of two `w`-bit keys need `5w − 1` gates** (`w ≥ 1`). -/
theorem nand_sorter_two_5w {w : ℕ} (hw : 1 ≤ w)
    (C : Circuit nandSig (2 * w) (2 * w)) (hC : Sorts nandI C) : 5 * w - 1 ≤ C.size := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  have hb := twoKeyNF_all v (gateSet C.program nandI) (nsl_gateSet C.program) (by
    intro p
    have e : (fun z => sort2 (v + 1) z p) = C.program.wireFunction nandI (C.outputs p) := by
      funext z
      rw [← hC.eval_eq_sort2 z]
      rfl
    rw [e]
    exact isWire_wireFunction _ _ _)
  have hc : (gateSet C.program nandI).card ≤ C.size := by
    simpa [gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C.size)))
      (f := fun j => C.program.gateFunction nandI j))
  have := (NF_le_card _).trans hc
  omega

/-- **NAND, two keys: every sorter has at least 2 more gates than the checker**, all `w ≥ 1`. -/
theorem margin_nand_two {w : ℕ} (hw : 1 ≤ w) :
    ∃ K : Circuit nandSig (2 * w) 1, ChecksSorted nandI K ∧
      ∀ S : Circuit nandSig (2 * w) (2 * w), Sorts nandI S → K.size + 2 ≤ S.size := by
  obtain ⟨K, hK, hs⟩ := exists_checker_nand (n := 2) (w := w) le_rfl hw
  refine ⟨K, hK, fun S hS => ?_⟩
  have := nand_sorter_two_5w hw S hS
  simp at hs
  omega

/-- **StrictSeparationNand 2 w for every `w ≥ 1`.** -/
theorem strictSeparationNand_two {w : ℕ} (hw : 1 ≤ w) : StrictSeparationNand 2 w := by
  obtain ⟨K, hK, h⟩ := margin_nand_two hw
  exact ⟨K, hK, fun S hS => by have := h S hS; omega⟩

end SortVsCheck.Nand.TwoKey

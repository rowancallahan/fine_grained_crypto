module

public import SortVsCheck.Nand.Fam

/-!
# SIDE STATEMENT: NAND basis. The width step in function-count form

`NandWidthStep n c`: one more bit per key costs every NAND-closed sorter family of `n` keys at
least `c` more FUNCTIONS (`M`, negated projections counted, `f` and `¬f` separate).

Proved here:
* `nandNsl_cmp`: NAND-closed families are preserved by substituting atoms for the inputs;
* `M_image_add_le`: a set `T` of non-atoms that become atoms under the substitution costs `|T|`
  functions;
* `nandWidthStep_succ`: `NandWidthStep n (n + 1)` for `n ≥ 2` (the `n` top-bit outputs and one
  input of the lowest output gate die when all top bits are fixed to `0`).  This is far below the checker's `5 * (n - 1)` per bit;
* `nandFamBound_add`: iteration of the step;
* `strictSeparationNand_of_widthStep`: CONDITIONAL on the open `NandWidthStep n c` with
  `5 * (n - 1) < c`: `StrictSeparationNand n w` for `n ≥ 3`, `w ≥ 4 * n - 5`.

The B2 step `widthStep_layer` (`2 * n` classes) does not lift to functions: a class that merges
into the COMPLEMENT of another class loses a class but no function, and a dying class may become
a negated literal, which is still a function.  So no `c > n` is proved here.
-/

@[expose] public section

namespace SortVsCheck.Nand
open Cslib.Circuits SortVsCheck

open scoped Classical

/-- One more bit per key costs `c` more functions (family-level, for every base bound `B`). -/
def NandWidthStep (n c : ℕ) : Prop :=
  ∀ w B : ℕ, 1 ≤ w → NandFamBound n w B → NandFamBound n (w + 1) (B + c)

/-! ### Substitution -/

theorem nandNsl_cmp {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool))
    (he : ∀ p, Atom (fun y => e y p)) {S : Finset (BF m)} (h : NSL S) :
    NSL (S.image (precomp e)) := by
  induction h with
  | empty => rw [Finset.image_empty]; exact NSL.empty
  | step u v _ hu hv ih =>
    rw [Finset.image_insert]
    have e1 : precomp e (nd u v) = nd (precomp e u) (precomp e v) := rfl
    rw [e1]
    exact NSL.step _ _ ih (isWire_cmp e he hu) (isWire_cmp e he hv)

theorem nandIsWire_insert {m : ℕ} {S : Finset (BF m)} {u : BF m} (a : BF m) (h : IsWire S u) :
    IsWire (insert a S) u :=
  h.imp_right Finset.mem_insert_of_mem

/-- A member of a NAND-closed family is the NAND of two wires. -/
theorem nandNsl_mem {m : ℕ} {S : Finset (BF m)} (h : NSL S) {f : BF m} (hf : f ∈ S) :
    ∃ u v, IsWire S u ∧ IsWire S v ∧ f = nd u v := by
  induction h with
  | empty => simp at hf
  | step u v _ hu hv ih =>
    rcases Finset.mem_insert.1 hf with rfl | hf
    · exact ⟨u, v, nandIsWire_insert _ hu, nandIsWire_insert _ hv, rfl⟩
    · obtain ⟨a, b, ha, hb, rfl⟩ := ih hf
      exact ⟨a, b, nandIsWire_insert _ ha, nandIsWire_insert _ hb, rfl⟩

/-- Non-atoms that become atoms under the substitution cost one function each. -/
theorem M_image_add_le {m k : ℕ} (e : (Fin k → Bool) → (Fin m → Bool))
    (he : ∀ p, Atom (fun y => e y p)) (S T : Finset (BF m)) (hT : T ⊆ S)
    (hna : ∀ f ∈ T, ¬ Atom f) (hat : ∀ f ∈ T, Atom (precomp e f)) :
    M (S.image (precomp e)) + T.card ≤ M S := by
  unfold M
  have hsub : (S.image (precomp e)).filter (fun g => ¬ Atom g) ⊆
      ((S \ T).filter (fun f => ¬ Atom f)).image (precomp e) := by
    intro g hg
    simp only [Finset.mem_filter, Finset.mem_image] at hg
    obtain ⟨⟨f, hf, rfl⟩, hga⟩ := hg
    refine Finset.mem_image.2 ⟨f, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨⟨hf, fun hfT => hga (hat f hfT)⟩, fun hfa => hga (atom_comp e he hfa)⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
  have h2 : ((S \ T).filter (fun f => ¬ Atom f)).card + T.card ≤
      (S.filter fun f => ¬ Atom f).card := by
    rw [← Finset.card_union_of_disjoint]
    · apply Finset.card_le_card
      intro f hf
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff] at hf ⊢
      rcases hf with ⟨⟨hS, _⟩, hA⟩ | hT'
      · exact ⟨hS, hA⟩
      · exact ⟨hT hT', hna f hT'⟩
    · rw [Finset.disjoint_left]
      intro f hf hfT
      simp only [Finset.mem_filter, Finset.mem_sdiff] at hf
      exact hf.1.2 hfT
  omega

/-! ### The top-bit outputs of a sorter -/

/-- The input whose top bit is `0` exactly on `A` and whose other bits are `0`. -/
def zA {n w : ℕ} (A : Finset (Fin n)) : Fin (n * (w + 1)) → Bool :=
  ofKeys fun i j => if j = 0 then decide (i ∉ A) else false

theorem topO {n w : ℕ} {F : (Fin (n * (w + 1)) → Bool) → Fin (n * (w + 1)) → Bool}
    (hF : IsSort F) (A : Finset (Fin n)) (i : Fin n) :
    F (zA A) (pos i 0) = false ↔ (i : ℕ) < A.card := by
  rw [hF.top]
  have : (Finset.univ.filter fun t : Fin n => zA (w := w) A (pos t 0) = false) = A := by
    ext t; simp [zA]
  rw [this]

theorem topO_true {n w : ℕ} {F : (Fin (n * (w + 1)) → Bool) → Fin (n * (w + 1)) → Bool}
    (hF : IsSort F) (A : Finset (Fin n)) (i : Fin n) :
    F (zA A) (pos i 0) = true ↔ A.card ≤ (i : ℕ) := by
  have := topO hF A i
  cases hh : F (zA A) (pos i 0) <;> simp_all

theorem topO_nonatom {n w : ℕ} {F : (Fin (n * (w + 1)) → Bool) → Fin (n * (w + 1)) → Bool}
    (hn : 2 ≤ n) (hF : IsSort F) (i : Fin n) : ¬ Atom (fun z => F z (pos i 0)) := by
  rintro (⟨b, hb⟩ | ⟨p, hp⟩)
  · have h0 : F (zA (w := w) ∅) (pos i 0) = b := congrFun hb _
    have h1 : F (zA (w := w) Finset.univ) (pos i 0) = b := congrFun hb _
    have a0 := (topO_true hF ∅ i).2 (by simp)
    have a1 := (topO hF Finset.univ i).2 (by simp)
    rw [a0] at h0; rw [a1] at h1
    rw [← h0] at h1; exact absurd h1 (by simp)
  · obtain ⟨s, j, rfl⟩ := pos_surjective p
    have a0 := (topO_true hF ∅ i).2 (by simp)
    have h0 : F (zA (w := w) ∅) (pos i 0) = zA (w := w) ∅ (pos s j) := congrFun hp _
    rw [a0] at h0
    have hj : j = 0 := by
      by_contra hj
      simp [zA, hj] at h0
    subst hj
    haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    obtain ⟨t, ht⟩ := exists_ne s
    have hs : F (zA (w := w) {s}) (pos i 0) = zA (w := w) {s} (pos s 0) := congrFun hp _
    have ht' : F (zA (w := w) {t}) (pos i 0) = zA (w := w) {t} (pos s 0) := congrFun hp _
    have b1 : F (zA (w := w) {s}) (pos i 0) = false := by
      rw [hs]; simp [zA]
    have b2 : F (zA (w := w) {t}) (pos i 0) = true := by
      rw [ht']; simp [zA, ht.symm]
    have c1 := (topO hF {s} i).1 b1
    have c2 := (topO_true hF {t} i).1 b2
    simp at c1 c2
    omega

theorem topO_inj {n w : ℕ} {F : (Fin (n * (w + 1)) → Bool) → Fin (n * (w + 1)) → Bool}
    (hF : IsSort F) : Function.Injective fun i : Fin n => fun z => F z (pos i 0) := by
  have key : ∀ i i' : Fin n, i < i' →
      (fun z => F z (pos i 0)) ≠ (fun z => F z (pos i' 0)) := by
    intro i i' hlt heq
    obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
      (n := (i' : ℕ)) (by simp)
    have h : F (zA (w := w) A) (pos i 0) = F (zA (w := w) A) (pos i' 0) := congrFun heq _
    have a := (topO hF A i).2 (by rw [hA]; exact hlt)
    have b := (topO_true hF A i').2 (by rw [hA])
    rw [a, b] at h
    exact absurd h (by simp)
  intro i i' h
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · exact absurd h (key i i' hlt)
  · exact heq
  · exact absurd h.symm (key i' i hgt)

theorem topO_dies {n w : ℕ} {F : (Fin (n * (w + 1)) → Bool) → Fin (n * (w + 1)) → Bool}
    (hF : IsSort F) (i : Fin n) :
    Atom (precomp (emb0n n w) (fun z => F z (pos i 0))) := by
  refine Or.inl ⟨false, ?_⟩
  funext z
  have := (hF.top (emb0n n w z) i).2 (by
    have : (Finset.univ.filter fun t : Fin n => emb0n n w z (pos t 0) = false) = Finset.univ := by
      ext t; simp
    rw [this]; simp)
  exact this

/-- The gate of the lowest top-bit output has an input that is a member, not an atom, and is
`true` whenever all top bits are `0`. -/
theorem top_gate_input {n w : ℕ} {F : (Fin (n * (w + 1)) → Bool) → Fin (n * (w + 1)) → Bool}
    (hn : 2 ≤ n) (hF : IsSort F) {S : Finset (BF (n * (w + 1)))} (hS : NSL S)
    (hW : ∀ p, IsWire S (fun z => F z p)) :
    ∃ u ∈ S, ¬ Atom u ∧ u (zA (w := w) Finset.univ) = true ∧
      Atom (precomp (emb0n n w) u) := by
  have i0 : 0 < n := by omega
  let i : Fin n := ⟨0, i0⟩
  have hO : (fun z => F z (pos i 0)) ∈ S :=
    (hW (pos i 0)).resolve_left (topO_nonatom hn hF i)
  obtain ⟨u, v, hu, hv, he⟩ := nandNsl_mem hS hO
  have hz : ∀ z : Fin (n * (w + 1)) → Bool, F z (pos i 0) = false →
      u z = true ∧ v z = true := by
    intro z hz
    have h1 : F z (pos i 0) = nd u v z := congrFun he z
    rw [hz] at h1
    unfold nd at h1
    cases hu' : u z <;> cases hv' : v z <;> simp [hu', hv'] at h1 ⊢
  have hU : F (zA (w := w) Finset.univ) (pos i 0) = false :=
    (topO hF _ i).2 (by simp [i]; omega)
  have hE : ∀ z : Fin (n * w) → Bool, F (emb0n n w z) (pos i 0) = false := by
    intro z
    refine (hF.top (emb0n n w z) i).2 ?_
    have : (Finset.univ.filter fun t : Fin n => emb0n n w z (pos t 0) = false) = Finset.univ := by
      ext t; simp
    rw [this]; simp [i]; omega
  have zu := hz _ hU
  have hzU : ∀ p, zA (n := n) (w := w) Finset.univ p = false := by
    intro p
    obtain ⟨a, b, rfl⟩ := pos_surjective p
    simp [zA]
  have atom_true : ∀ x : BF (n * (w + 1)), Atom x → x (zA (w := w) Finset.univ) = true →
      x = fun _ => true := by
    rintro x (⟨b, rfl⟩ | ⟨p, rfl⟩) hx
    · simp at hx; subst hx; rfl
    · simp [hzU] at hx
  have hd : ∀ z : Fin (n * w) → Bool, u (emb0n n w z) = true ∧ v (emb0n n w z) = true :=
    fun z => hz _ (hE z)
  have hOn := topO_nonatom hn hF i
  by_cases hua : Atom u
  · have hu1 := atom_true u hua zu.1
    by_cases hva : Atom v
    · have hv1 := atom_true v hva zu.2
      rw [hu1, hv1] at he
      exact absurd (Or.inl ⟨false, by rw [he]; funext z; simp [nd]⟩) hOn
    · exact ⟨v, hv.resolve_left hva, hva, zu.2,
        Or.inl ⟨true, funext fun z => (hd z).2⟩⟩
  · exact ⟨u, hu.resolve_left hua, hua, zu.1, Or.inl ⟨true, funext fun z => (hd z).1⟩⟩

/-- **Proved NAND width step: `n + 1`.**  Fixing all top bits to `0` kills the `n` top-bit
outputs and one input of the lowest output gate. -/
theorem nandWidthStep_succ {n : ℕ} (hn : 2 ≤ n) : NandWidthStep n (n + 1) := by
  intro w B hw hB S F hF hS hW
  let T : Finset (BF (n * (w + 1))) := Finset.univ.image fun i : Fin n => fun z => F z (pos i 0)
  have hTc : T.card = n := by
    rw [Finset.card_image_of_injective _ (topO_inj hF)]; simp
  have hTS : T ⊆ S := by
    intro f hf
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hf
    rcases hW (pos i 0) with h | h
    · exact absurd h (topO_nonatom hn hF i)
    · exact h
  obtain ⟨u, huS, hua, huU, huD⟩ := top_gate_input hn hF hS hW
  have huT : u ∉ T := by
    intro hu
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hu
    have h1 : F (zA (w := w) Finset.univ) (pos i 0) = false := (topO hF _ i).2 (by simp)
    have h2 : (fun z => F z (pos i 0)) (zA (w := w) Finset.univ) = true := huU
    simp only at h2
    rw [h1] at h2
    exact absurd h2 (by simp)
  have hd := M_image_add_le (emb0n n w) (emb0n_atom n w) S (insert u T)
    (Finset.insert_subset huS hTS)
    (by
      intro f hf
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact hua
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hf
        exact topO_nonatom hn hF i)
    (by
      intro f hf
      rcases Finset.mem_insert.1 hf with rfl | hf
      · exact huD
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hf
        exact topO_dies hF i)
  rw [Finset.card_insert_of_notMem huT, hTc] at hd
  have ih := hB (S.image (precomp (emb0n n w))) (lowSort F) hF.lowSort
    (nandNsl_cmp _ (emb0n_atom n w) hS) (by
      intro p
      obtain ⟨i, j, rfl⟩ := pos_surjective p
      rw [lowSort_pos]
      exact isWire_cmp _ (emb0n_atom n w) (hW _))
  omega

/-! ### Iteration and the conditional separation -/

theorem nandFamBound_add {n c : ℕ} (h : NandWidthStep n c) {w B : ℕ} (hw : 1 ≤ w)
    (hB : NandFamBound n w B) : ∀ k : ℕ, NandFamBound n (w + k) (B + k * c)
  | 0 => by simpa using hB
  | k + 1 => by
    have := h (w + k) (B + k * c) (by omega) (nandFamBound_add h hw hB k)
    rwa [show B + k * c + c = B + (k + 1) * c by ring] at this

/-- **CONDITIONAL on the open `NandWidthStep n c` with `c > 5 * (n - 1)`** (the NAND checker's
cost per bit): NAND sorting is strictly larger than NAND checking for `n ≥ 3` and
`w ≥ 4 * n - 5`.  Base: the proved B2 bound `2 * n * 2 + n - 3` at two bits, transferred. -/
theorem strictSeparationNand_of_widthStep {n c : ℕ} (hn : 3 ≤ n) (h : NandWidthStep n c)
    (hc : 5 * (n - 1) < c) {w : ℕ} (hw : 4 * n - 5 ≤ w) : StrictSeparationNand n w := by
  obtain ⟨K, hK, hs⟩ := exists_checker_nand (n := n) (w := w) (by omega) (by omega)
  refine ⟨K, hK, fun S hS => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, w = 2 + k := ⟨w - 2, by omega⟩
  have hb := size_of_nandFamBound
    (nandFamBound_add h (by omega)
      (nandFamBound_of_sortFamBound (sortFamBound_general hn 2 (by omega))) k) S hS
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d, c = 5 * m + 1 + d := ⟨c - (5 * m + 1), by simp at hc; omega⟩
  simp only [Nat.add_sub_cancel] at hs hc ⊢
  have e1 : m * (5 * (2 + k) - 3) = 5 * (k * m) + 7 * m := by
    rw [show 5 * (2 + k) - 3 = 5 * k + 7 by omega]; ring
  have e2 : k * (5 * m + 1 + d) = 5 * (k * m) + k + k * d := by ring
  have e3 : 2 * (m + 1) * 2 = 4 * m + 4 := by ring
  rw [e1] at hs
  rw [e2, e3] at hb
  have e4 : m + 1 - 2 = m - 1 := by omega
  rw [e4] at hs
  omega

end SortVsCheck.Nand

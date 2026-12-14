module

public import SortVsCheck.Trivial
public import SortVsCheck.Threshold
public import SortVsCheck.Threshold52

/-!
# Multi-bit keys: sorting needs `n * w + 2 * n - 4` gates

Restrict the `w - 1` high bits of every key to `0`. Under the restriction the `n` low output
bits compute all thresholds of the `n` low input bits, so at least `3n - 4` gates still compute
non-trivial functions. The `n * (w - 1)` high output bits are pairwise distinct gates whose
restricted function is the constant `0`, so they are not among those. Hence
`n * (w - 1) + (3n - 4) = n * w + 2n - 4` gates.
-/

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits

open scoped Classical

/-! ### Straight-line families under a substitution of atoms -/

theorem atom_comp {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool))
    (he : ∀ p, Atom (fun y => e y p)) {u : BF m} (h : Atom u) : Atom (fun y => u (e y)) := by
  rcases h with ⟨b, rfl⟩ | ⟨i, rfl⟩
  · exact Or.inl ⟨b, rfl⟩
  · exact he i

theorem isWire_comp {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool))
    (he : ∀ p, Atom (fun y => e y p)) {S : Finset (BF m)} {u : BF m} (h : IsWire S u) :
    IsWire (S.image fun f => fun y => f (e y)) (fun y => u (e y)) := by
  rcases h with h | h
  · exact Or.inl (atom_comp e he h)
  · exact Or.inr (Finset.mem_image.2 ⟨u, h, rfl⟩)

theorem sl_comp {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool))
    (he : ∀ p, Atom (fun y => e y p)) {S : Finset (BF m)} (h : SL S) :
    SL (S.image fun f => fun y => f (e y)) := by
  induction h with
  | empty => rw [Finset.image_empty]; exact SL.empty
  | step op u v _ hu hv ih =>
    rw [Finset.image_insert]
    exact SL.step op (fun y => u (e y)) (fun y => v (e y)) ih (isWire_comp e he hu)
      (isWire_comp e he hv)

/-! ### The restriction: high bits zero -/

/-- The key `0 … 0 b`. -/
def lowKey (w : ℕ) (b : Bool) : Fin (w + 1) → Bool := fun j => decide (j = Fin.last w) && b

/-- The input whose `t`-th key is `0 … 0 (y t)`. -/
def emb (n w : ℕ) (y : Fin n → Bool) : Fin (n * (w + 1)) → Bool :=
  ofKeys fun t => lowKey w (y t)

theorem val_lowKey (w : ℕ) (b : Bool) : val (lowKey w b) = b.toNat := by
  simp [val, lowKey, Fin.castSucc_ne_last, val_const_false]

theorem emb_atom (n w : ℕ) (p : Fin (n * (w + 1))) : Atom (fun y => emb n w y p) := by
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  by_cases hj : j = Fin.last w
  · exact Or.inr ⟨i, by funext y; simp [emb, lowKey, hj]⟩
  · exact Or.inl ⟨false, by funext y; simp [emb, lowKey, hj]⟩

theorem card_false_eq {n : ℕ} (y : Fin n → Bool) :
    (Finset.univ.filter fun t : Fin n => y t = false).card + weight y = n := by
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun t => y t = true)
  simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at hsum
  unfold weight
  omega

/-- The output of a sorter on a restricted input. -/
theorem Sorts.eval_emb {σ : Signature} {I : Interpretation σ Bool} {n w : ℕ}
    {C : Circuit σ (n * (w + 1)) (n * (w + 1))} (h : Sorts I C) (y : Fin n → Bool) (i : Fin n)
    (j : Fin (w + 1)) :
    C.eval I (emb n w y) (pos i j) =
      (decide (j = Fin.last w) && decide (n ≤ i + weight y)) := by
  have hr := rank_lemma (h (emb n w y)).1 (h (emb n w y)).2 1 i
  obtain ⟨π, hπ⟩ := (h (emb n w y)).1
  have hk : key (C.eval I (emb n w y)) i = lowKey w (y (π i)) := by
    rw [hπ]; simp [emb]
  have hc := card_false_eq y
  have hv : ∀ b : Bool, b.toNat < 1 ↔ b = false := by intro b; cases b <;> simp
  rw [hk] at hr
  simp only [emb, key_ofKeys, val_lowKey, hv] at hr
  have he : C.eval I (emb n w y) (pos i j) = lowKey w (y (π i)) j := congrFun hk j
  rw [he]
  unfold lowKey
  by_cases hj : j = Fin.last w
  · simp only [hj, decide_true, Bool.true_and]
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    constructor
    · intro ht
      have : ¬ ((i : ℕ) < (Finset.univ.filter fun t : Fin n => y t = false).card) :=
        fun hlt => by have := hr.2 hlt; simp [ht] at this
      omega
    · intro hle
      by_contra ht
      have := hr.1 (by simpa using ht)
      omega
  · simp [hj]

/-! ### The bound -/

universe v

/-- **Sorting `w`-bit keys needs `n * w + 2 * n - 4` gates** over any fan-in-2 basis. -/
theorem sorting_lower_bound_multibit_of_fanIn {σ : Signature.{v}} (I : Interpretation σ Bool)
    (n w : ℕ) (hn : 2 ≤ n) (hw : 1 ≤ w) (C : Circuit σ (n * w) (n * w))
    (hC : C.FanInAtMost 2) (h : Sorts I C) : n * w + 2 * n - 4 ≤ C.size := by
  obtain ⟨w, rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  -- restricted function of each gate
  let φ : Fin C.size → BF n := fun g => fun y => C.program.gateFunction I g (emb n w y)
  let S' : Finset (BF n) := (gateSet C.program I).image fun f => fun y => f (emb n w y)
  have hSL : SL S' := sl_comp (emb n w) (emb_atom n w) (sl_gateSet C.program I hC)
  -- thresholds are wires of the restricted family
  have hthr : ∀ k, 1 ≤ k → k ≤ n → IsWire S' (thr n k) := by
    intro k hk1 hkn
    have e : thr n k = fun y => C.program.wireFunction I
        (C.outputs (pos ⟨n - k, by omega⟩ (Fin.last w))) (emb n w y) := by
      funext y
      have := h.eval_emb y ⟨n - k, by omega⟩ (Fin.last w)
      change _ = C.eval I (emb n w y) (pos ⟨n - k, by omega⟩ (Fin.last w))
      rw [this]
      simp only [thr, decide_true, Bool.true_and]
      have := weight_le y
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      omega
    rw [e]
    exact isWire_comp (emb n w) (emb_atom n w) (isWire_wireFunction _ _ _)
  have hN := sl_bound3 n S' hSL hthr
  -- gates whose restricted function is non-trivial
  let A : Finset (Fin C.size) := Finset.univ.filter fun g => ¬Triv (φ g)
  have hA : N S' ≤ A.card := by
    have sub : ((S'.image norm).filter fun f => ¬Triv f) ⊆ A.image fun g => norm (φ g) := by
      intro f hf
      simp only [S', gateSet, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
        true_and] at hf
      obtain ⟨⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, rfl⟩, hT⟩ := hf
      refine Finset.mem_image.2 ⟨g, ?_, rfl⟩
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun hφ => hT (triv_norm.2 hφ)
    exact (Finset.card_le_card sub).trans Finset.card_image_le
  -- outputs are distinct gates
  have hg : ∀ p, ∃ g, C.outputs p = .gate g := fun p => by
    cases hp : C.outputs p with
    | input m => exact absurd hp (h.outputs_ne_input hn p m)
    | gate g => exact ⟨g, rfl⟩
  choose og hog using hg
  have hoginj : Function.Injective og := fun p q hpq =>
    h.outputs_injective (by rw [hog p, hog q, hpq])
  -- the high outputs
  let hi : Fin n × Fin w → Fin C.size := fun q => og (pos q.1 q.2.castSucc)
  have hhi : Function.Injective hi := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hq
    obtain ⟨h1, h2⟩ := pos_injective (hoginj hq)
    exact Prod.ext h1 (Fin.castSucc_injective _ h2)
  let H : Finset (Fin C.size) := Finset.univ.image hi
  have hHcard : H.card = n * w := by
    rw [Finset.card_image_of_injective _ hhi]; simp
  have hdisj : Disjoint A H := by
    rw [Finset.disjoint_left]
    intro g hgA hgH
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hgA
    obtain ⟨⟨i, j⟩, -, rfl⟩ := Finset.mem_image.1 hgH
    apply hgA
    refine Or.inl ⟨false, ?_⟩
    funext y
    have e := h.eval_emb y i j.castSucc
    have e2 : C.eval I (emb n w y) (pos i j.castSucc) =
        C.program.wireFunction I (C.outputs (pos i j.castSucc)) (emb n w y) := rfl
    rw [e2, hog] at e
    change C.program.gateFunction I (og (pos i j.castSucc)) (emb n w y) = false
    rw [Program.wireFunction_gate] at e
    rw [e]
    simp [Fin.castSucc_ne_last]
  have hcard : (A ∪ H).card ≤ C.size := by
    simpa using Finset.card_le_univ (A ∪ H)
  rw [Finset.card_union_of_disjoint hdisj, hHcard] at hcard
  have : n * (w + 1) = n * w + n := Nat.mul_succ n w
  omega

/-- **Sorting `w`-bit keys needs `n * w + 2 * n - 4` gates** in `B₂`. -/
theorem sorting_lower_bound_multibit (n w : ℕ) (hn : 2 ≤ n) (hw : 1 ≤ w)
    (C : Circuit (fullSignature 2 Bool) (n * w) (n * w)) (h : Sorts B2 C) :
    n * w + 2 * n - 4 ≤ C.size :=
  sorting_lower_bound_multibit_of_fanIn B2 n w hn hw C (fanInAtMost_two_full C.program) h

end SortVsCheck

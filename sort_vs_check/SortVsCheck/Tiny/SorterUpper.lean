module

public import SortVsCheck.CheckToSort
public import SortVsCheck.Checker

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits

/-- Compare-and-swap module built from a TWO-key checker `K₂`. -/
theorem cs_impl_two {n w : ℕ} (N : ℕ) (K : Circuit (fullSignature 2 Bool) (2 * w) 1)
    (hK : ChecksSorted B2 K) (i j : Fin n) :
    Impl N (cs i j : KV n w → KV n w) (K.size + 4 * w) := by
  intro s F hF
  let c : (Fin N → Bool) → Bool := fun x => decide (val (F x i) ≤ val (F x j))
  have hc : Synthesis B2 s {c} K.size :=
    le_synth_of_checker (n := 2) le_rfl K hK (fun x => F x i) (fun x => F x j) (hF i) (hF j)
  have hsw := swap_synth (s := s ∪ {c}) (fun b x => F x i b) (fun b x => F x j b) c
    (fun b => Or.inl (hF i b)) (fun b => Or.inl (hF j b)) (Or.inr rfl)
  refine (synth_keep (hc.trans hsw)).mono subset_rfl ?_ le_rfl
  rintro _ ⟨⟨a, b⟩, rfl⟩
  have e : (fun x => cs i j (F x) a b) = fun x =>
      if a = i then swapLo (F x i b) (F x j b) (c x)
      else if a = j then swapHi (F x i b) (F x j b) (c x)
      else F x a b := funext fun x => cs_apply i j (F x) a b
  change (fun x => cs i j (F x) a b) ∈ _
  rw [e]
  by_cases h1 : a = i
  · simp only [eq_true h1, ite_true]
    exact Or.inr (Set.mem_iUnion.mpr ⟨b, Or.inl rfl⟩)
  · by_cases h2 : a = j
    · simp only [eq_false h1, eq_true h2, ite_true, ite_false]
      exact Or.inr (Set.mem_iUnion.mpr ⟨b, Or.inr rfl⟩)
    · simp only [eq_false h1, eq_false h2, ite_false]
      exact Or.inl (hF a b)

/-- An `n`-key sorter from a two-key checker. -/
theorem sorter_of_two_checker {n w : ℕ} (hn : 2 ≤ n)
    (K : Circuit (fullSignature 2 Bool) (2 * w) 1) (hK : ChecksSorted B2 K) :
    ∃ S : Circuit (fullSignature 2 Bool) (n * w) (n * w), Sorts B2 S ∧
      S.size ≤ n * (n - 1) / 2 * (K.size + 4 * w) := by
  obtain ⟨T, hT, hv⟩ := rounds_impl (fun i j => cs_impl_two (n * w) K hK i j) (n - 1) (by omega : n - 1 + 1 ≤ n)
  rw [sum_passes] at hT
  have h := hT (inputs (n * w)) (fun x => key x) (fun a b => ⟨pos a b, rfl⟩)
  have h' : Synthesis B2 (inputs (n * w))
      (Set.range fun (p : Fin (n * w)) x => ofKeys (T (key x)) p) _ :=
    h.mono subset_rfl (by
      rintro _ ⟨p, rfl⟩
      obtain ⟨a, b, rfl⟩ := pos_surjective p
      exact ⟨(a, b), by simp⟩) le_rfl
  obtain ⟨S, hS, hsize⟩ := h'.exists_circuit_outputs
  refine ⟨S, fun x => ?_, hsize⟩
  rw [hS x]
  obtain ⟨⟨π, hπ⟩, hsorted⟩ := hv (key x)
  refine ⟨⟨π, fun i => ?_⟩, fun a b hab => ?_⟩
  · change key (ofKeys (T (key x))) i = _
    rw [key_ofKeys, hπ]
  · change val (key (ofKeys (T (key x))) a) ≤ val (key (ofKeys (T (key x))) b)
    rw [key_ofKeys, key_ofKeys]
    rcases Nat.eq_zero_or_pos b.val with hb | hb
    · have : a = b := Fin.ext (by have : a.val ≤ b.val := hab; omega)
      rw [this]
    · exact hsorted a b hab (by omega)

/-- **Explicit sorter upper bound**: `n(n-1)/2 · (8w - 3)` gates. -/
theorem exists_sorter_B2 {n w : ℕ} (hn : 2 ≤ n) (hw : 1 ≤ w) :
    ∃ S : Circuit (fullSignature 2 Bool) (n * w) (n * w), Sorts B2 S ∧
      S.size ≤ n * (n - 1) / 2 * (8 * w - 3) := by
  obtain ⟨K, hK, hs⟩ := exists_checker_B2 (n := 2) (w := w) le_rfl hw
  obtain ⟨S, hS, hsz⟩ := sorter_of_two_checker hn K hK
  refine ⟨S, hS, hsz.trans (Nat.mul_le_mul_left _ ?_)⟩
  omega

/-- Corollary using `sorter_of_checker` as is. -/
theorem exists_sorter_B2_weak {n w : ℕ} (hn : 2 ≤ n) (hw : 1 ≤ w) :
    ∃ S : Circuit (fullSignature 2 Bool) (n * w) (n * w), Sorts B2 S ∧
      S.size ≤ n * (n - 1) / 2 * ((n - 1) * (4 * w - 3) + (n - 2) + 4 * w) := by
  obtain ⟨K, hK, hs⟩ := exists_checker_B2 hn hw
  obtain ⟨S, hS, hsz⟩ := sorter_of_checker hn K hK
  exact ⟨S, hS, hsz.trans (Nat.mul_le_mul_left _ (by omega))⟩

end SortVsCheck

module

public import SortVsCheck.Cell33L7

/-!
# Cell `(3,3)` THETA, part A: normalised derivations and the non-new counting lemma
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits

open scoped Classical

namespace Theta

/-- A normalised derivation of the non-trivial classes of `S`: distinct non-trivial functions
`g 0, …, g (n-1)`, each `false` at `0`, each a gate of two wires which are trivial functions
or earlier `g j`. -/
structure Der {m : ℕ} (S : Finset (BF m)) (n : ℕ) (g : ℕ → BF m) (op : ℕ → Bool → Bool → Bool)
    (U V : ℕ → BF m) : Prop where
  gate : ∀ i < n, g i = fun z => op i (U i z) (V i z)
  wU : ∀ i < n, Triv (U i) ∨ ∃ j < i, U i = g j
  wV : ∀ i < n, Triv (V i) ∨ ∃ j < i, V i = g j
  nt : ∀ i < n, ¬Triv (g i)
  z0 : ∀ i < n, g i (fun _ => false) = false
  inj : ∀ i < n, ∀ j < n, g i = g j → i = j
  cover : ∀ f ∈ S, ¬Triv f → ∃ i < n, norm f = g i
  mem : ∀ i < n, ∃ f ∈ S, norm f = g i

theorem norm_zero {m : ℕ} (f : BF m) : norm f (fun _ => false) = false := by
  unfold norm
  split_ifs with h
  · simp [h]
  · simpa using h

theorem norm_eq_self {m : ℕ} {f : BF m} (h : f (fun _ => false) = false) : norm f = f := by
  unfold norm; simp [h]

theorem exists_der {m : ℕ} {S : Finset (BF m)} (hS : SL S) :
    ∃ n g op U V, Der S n g op U V := by
  induction hS with
  | empty =>
    exact ⟨0, fun _ _ => false, fun _ _ _ => false, fun _ _ => false, fun _ _ => false,
      ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩⟩
  | @step S op0 u v hS hu hv ih =>
    obtain ⟨n, g, op, U, V, D⟩ := ih
    set f : BF m := fun x => op0 (u x) (v x) with hf
    by_cases hfT : Triv f
    · refine ⟨n, g, op, U, V, ⟨D.gate, D.wU, D.wV, D.nt, D.z0, D.inj, ?_, ?_⟩⟩
      · intro f' hf' hT
        rcases Finset.mem_insert.1 hf' with rfl | h
        · exact absurd hfT hT
        · exact D.cover f' h hT
      · intro i hi
        obtain ⟨f', hf', e⟩ := D.mem i hi
        exact ⟨f', Finset.mem_insert_of_mem hf', e⟩
    by_cases hex : ∃ i < n, norm f = g i
    · obtain ⟨i0, hi0, e0⟩ := hex
      refine ⟨n, g, op, U, V, ⟨D.gate, D.wU, D.wV, D.nt, D.z0, D.inj, ?_, ?_⟩⟩
      · intro f' hf' hT
        rcases Finset.mem_insert.1 hf' with rfl | h
        · exact ⟨i0, hi0, e0⟩
        · exact D.cover f' h hT
      · intro i hi
        obtain ⟨f', hf', e⟩ := D.mem i hi
        exact ⟨f', Finset.mem_insert_of_mem hf', e⟩
    · push Not at hex
      have wire_rep : ∀ w, IsWire S w → ∃ (Uw : BF m) (σ : Bool),
          (Triv Uw ∨ ∃ j < n, Uw = g j) ∧ w = fun x => xor σ (Uw x) := by
        intro w hw
        by_cases hT : Triv w
        · exact ⟨w, false, Or.inl hT, by funext x; simp⟩
        · have hwS : w ∈ S := hw.resolve_left fun ha => hT (atom_triv ha)
          obtain ⟨j, hj, hj'⟩ := D.cover w hwS hT
          rcases norm_eq_cases (hj'.trans (norm_eq_self (D.z0 j hj)).symm) with h | h
          · exact ⟨g j, false, Or.inr ⟨j, hj, rfl⟩, by funext x; simp [h]⟩
          · exact ⟨g j, true, Or.inr ⟨j, hj, rfl⟩, by funext x; simp [h]⟩
      obtain ⟨Uw, σu, hUw, hu'⟩ := wire_rep u hu
      obtain ⟨Vw, σv, hVw, hv'⟩ := wire_rep v hv
      obtain ⟨σf, hσf⟩ : ∃ σf : Bool, norm f = fun x => xor σf (f x) := by
        rcases norm_cases f with h | h
        · exact ⟨false, by rw [h]; funext x; simp⟩
        · exact ⟨true, by rw [h]; funext x; simp⟩
      let opn : Bool → Bool → Bool := fun a b => xor σf (op0 (xor σu a) (xor σv b))
      have hfn : norm f = fun x => opn (Uw x) (Vw x) := by
        rw [hσf]
        funext x
        simp only [hf, opn]
        rw [hu', hv']
      refine ⟨n + 1, fun k => if k < n then g k else norm f,
        fun k => if k < n then op k else opn, fun k => if k < n then U k else Uw,
        fun k => if k < n then V k else Vw, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro i hi
        by_cases h : i < n
        · simp only [h, ite_true]; exact D.gate i h
        · have : i = n := by omega
          subst this
          simpa using hfn
      · intro i hi
        by_cases h : i < n
        · simp only [h, ite_true]
          rcases D.wU i h with h1 | ⟨j, hj, hj'⟩
          · exact Or.inl h1
          · exact Or.inr ⟨j, hj, by simp [lt_trans hj h, hj']⟩
        · have : i = n := by omega
          subst this
          simp only [lt_irrefl, ite_false]
          rcases hUw with h1 | ⟨j, hj, hj'⟩
          · exact Or.inl h1
          · exact Or.inr ⟨j, hj, by simp [hj, hj']⟩
      · intro i hi
        by_cases h : i < n
        · simp only [h, ite_true]
          rcases D.wV i h with h1 | ⟨j, hj, hj'⟩
          · exact Or.inl h1
          · exact Or.inr ⟨j, hj, by simp [lt_trans hj h, hj']⟩
        · have : i = n := by omega
          subst this
          simp only [lt_irrefl, ite_false]
          rcases hVw with h1 | ⟨j, hj, hj'⟩
          · exact Or.inl h1
          · exact Or.inr ⟨j, hj, by simp [hj, hj']⟩
      · intro i hi
        by_cases h : i < n
        · simp only [h, ite_true]; exact D.nt i h
        · have : i = n := by omega
          subst this
          simpa using (triv_norm.not.2 hfT)
      · intro i hi
        by_cases h : i < n
        · simp only [h, ite_true]; exact D.z0 i h
        · have : i = n := by omega
          subst this
          simpa using norm_zero f
      · intro i hi j hj hij
        by_cases h1 : i < n <;> by_cases h2 : j < n
        · simp only [h1, h2, ite_true] at hij; exact D.inj i h1 j h2 hij
        · have : j = n := by omega
          subst this
          simp only [h1, h2, ite_true, ite_false] at hij
          exact absurd hij.symm (hex i h1)
        · have : i = n := by omega
          subst this
          simp only [h1, h2, ite_true, ite_false] at hij
          exact absurd hij (hex j h2)
        · omega
      · intro f' hf' hT
        rcases Finset.mem_insert.1 hf' with rfl | h
        · exact ⟨n, by omega, by simp⟩
        · obtain ⟨i, hi, e⟩ := D.cover f' h hT
          exact ⟨i, by omega, by simp [hi, e]⟩
      · intro i hi
        by_cases h : i < n
        · obtain ⟨f', hf', e⟩ := D.mem i h
          exact ⟨f', Finset.mem_insert_of_mem hf', by simpa [h] using e⟩
        · have : i = n := by omega
          subst this
          exact ⟨f, Finset.mem_insert_self _ _, by simp⟩

/-! ### Non-new indices and the kill count -/

/-- Index `i` is *non-new* under the substitution `e`: its image is trivial or repeats the class
of an earlier non-trivial image. -/
def NonNew {m : ℕ} (g : ℕ → BF m) (e : (Fin m → Bool) → (Fin m → Bool)) (i : ℕ) : Prop :=
  Triv (precomp e (g i)) ∨
    ∃ j < i, ¬Triv (precomp e (g j)) ∧ norm (precomp e (g j)) = norm (precomp e (g i))

theorem kill_of_nonnew {m : ℕ} {S : Finset (BF m)} {n : ℕ} {g : ℕ → BF m}
    {op : ℕ → Bool → Bool → Bool} {U V : ℕ → BF m} (D : Der S n g op U V)
    (e : (Fin m → Bool) → (Fin m → Bool)) (he : ∀ p, Atom (fun y => e y p))
    (I : Finset ℕ) (hI : ∀ i ∈ I, i < n ∧ NonNew g e i) :
    N (S.image (precomp e)) + I.card ≤ N S := by
  -- n ≤ N S
  have h1 : n ≤ N S := by
    have : (Finset.range n).image g ⊆ (S.image norm).filter (fun f => ¬Triv f) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      have hi' := Finset.mem_range.1 hi
      obtain ⟨f, hf, e'⟩ := D.mem i hi'
      simp only [Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨f, hf, e'⟩, D.nt i hi'⟩
    have hc := Finset.card_le_card this
    rw [Finset.card_image_of_injOn (fun i hi j hj h => D.inj i (Finset.mem_range.1 hi) j
      (Finset.mem_range.1 hj) h), Finset.card_range] at hc
    exact hc
  -- N(S|e) ≤ n - |I|
  set J := (Finset.range n).filter (fun i => ¬NonNew g e i) with hJ
  have h2 : N (S.image (precomp e)) ≤ J.card := by
    have sub : ((S.image (precomp e)).image norm).filter (fun f => ¬Triv f) ⊆
        J.image (fun i => norm (precomp e (g i))) := by
      intro κ hκ
      simp only [Finset.mem_filter, Finset.mem_image] at hκ
      obtain ⟨⟨_, ⟨f, hf, rfl⟩, rfl⟩, hκT⟩ := hκ
      have hfT : ¬Triv f := fun h => hκT (triv_norm.2 (triv_cmp e he h))
      obtain ⟨i, hi, hfi0⟩ := D.cover f hf hfT
      have hfi : norm f = norm (g i) := hfi0.trans (norm_eq_self (D.z0 i hi)).symm
      have hex : ∃ k, k < n ∧ ¬Triv (precomp e (g k)) ∧
          norm (precomp e (g k)) = norm (precomp e f) := by
        refine ⟨i, hi, ?_, ?_⟩
        · intro h
          apply hκT
          rw [triv_norm]
          exact (triv_congr (cmp_congr e hfi)).2 h
        · exact (cmp_congr e hfi).symm
      let k := Nat.find hex
      obtain ⟨hk1, hk2, hk3⟩ := Nat.find_spec hex
      refine Finset.mem_image.2 ⟨k, ?_, hk3⟩
      rw [hJ, Finset.mem_filter, Finset.mem_range]
      refine ⟨hk1, ?_⟩
      rintro (h | ⟨j, hj, hjT, hje⟩)
      · exact hk2 h
      · exact Nat.find_min hex hj ⟨lt_trans hj hk1, hjT, hje.trans hk3⟩
    exact (Finset.card_le_card sub).trans Finset.card_image_le
  have h3 : I.card + J.card ≤ n := by
    have hdisj : Disjoint I J := by
      rw [Finset.disjoint_left]
      intro i hiI hiJ
      rw [hJ, Finset.mem_filter] at hiJ
      exact hiJ.2 (hI i hiI).2
    have hsub : I ∪ J ⊆ Finset.range n := by
      intro i hi
      rcases Finset.mem_union.1 hi with h | h
      · exact Finset.mem_range.2 (hI i h).1
      · exact (Finset.mem_filter.1 h).1
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_range] at this
    exact this
  omega

end Theta
end SortVsCheck

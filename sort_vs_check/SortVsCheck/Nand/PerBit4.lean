module

public import SortVsCheck.Nand.PerBit

/-!
# SIDE STATEMENT: a fourth death when the minimum gate has two distinct non-atom inputs

`PerBit.three_deaths` produces three deaths under `x := 0`.  When the gate
`mo = NAND(u, v)` has two distinct non-atom inputs (so the three deaths are `mo, u, v`, and all
three agree at the sensitivity witness `z0`, because `mo z0 = 0` forces `u z0 = v z0 = 1`), the
agreement lemma `PerBit.agree` shows that a *fourth* member must die: otherwise every wire would
agree at `z0` and `fix0 x z0`, contradicting the sensitive wire.

The remaining case (`mo = ¬c`, an inverter) only gives `mo, c` and one more death `d` (a reader
`NAND(x, q)`); there the third death can be the last one (3-key circuits in
`data/nand/bitkill` have exactly 3 deaths), so a fourth unit must come from merges.
-/

@[expose] public section

namespace SortVsCheck.Nand.PerBit
open SortVsCheck SortVsCheck.Nand.TwoKey

open scoped Classical

/-- **Four deaths, distinct-inputs case.** -/
theorem four_deaths_distinct {m : ℕ} {x : Fin m} {S : Finset (BF m)} (hS : NSL S) {mo : BF m}
    (hm : mo ∈ S) (hmx : ∀ z, mo z = true → z x = true) (hmna : ¬Atom mo)
    (hsens : ∃ z0, z0 x = true ∧ mo z0 = false ∧
      ∃ f, IsWire S f ∧ f ≠ (fun z => z x) ∧ f z0 ≠ f (fix0 x z0))
    {u v : BF m} (hu : IsWire S u) (hv : IsWire S v)
    (hmuv : mo = fun z => !(u z && v z)) (hua : ¬Atom u) (hva : ¬Atom v) (huv : u ≠ v) :
    ∃ D ⊆ S, 4 ≤ D.card ∧ ∀ d ∈ D, Dies x d := by
  have hm0 : ∀ z, mo (fix0 x z) = false := by
    intro z; by_contra h
    have := hmx _ (by simpa using h); simp [fix0] at this
  have huv1 : ∀ z, u (fix0 x z) = true ∧ v (fix0 x z) = true := fun z => by
    have := congrFun hmuv (fix0 x z); rw [hm0] at this
    revert this; cases u (fix0 x z) <;> cases v (fix0 x z) <;> simp
  have huS : u ∈ S := hu.resolve_left hua
  have hvS : v ∈ S := hv.resolve_left hva
  have hne : ∀ w : BF m, (∀ z, w (fix0 x z) = true) → mo ≠ w := fun w hw h => by
    have := hm0 (fun _ => false); rw [h, hw] at this; simp at this
  have hDu : Dies x u := ⟨hua, Or.inl ⟨true, funext fun z => (huv1 z).1⟩⟩
  have hDv : Dies x v := ⟨hva, Or.inl ⟨true, funext fun z => (huv1 z).2⟩⟩
  have hDm : Dies x mo := ⟨hmna, Or.inl ⟨false, funext fun z => hm0 z⟩⟩
  have hmu := hne u (fun z => (huv1 z).1)
  have hmv := hne v (fun z => (huv1 z).2)
  obtain ⟨z0, hz0x, hz0m, f, hfW, hfx, hfne⟩ := hsens
  obtain ⟨d, hdS, hdD, hdT⟩ : ∃ d ∈ S, Dies x d ∧ d ≠ mo ∧ d ≠ u ∧ d ≠ v := by
    by_contra hno; push Not at hno
    have hT : ∀ f ∈ S, Dies x f → f ∈ ({mo, u, v} : Finset (BF m)) := by
      intro f hf hd
      by_cases h1 : f = mo
      · simp [h1]
      by_cases h2 : f = u
      · simp [h2]
      by_cases h3 : f = v
      · simp [h3]
      exact absurd (hno f hf hd h1 h2) h3
    have huz : u z0 = true ∧ v z0 = true := by
      have := congrFun hmuv z0; rw [hz0m] at this
      revert this; cases u z0 <;> cases v z0 <;> simp
    have hk : ∀ k ∈ ({mo, u, v} : Finset (BF m)), k z0 = k (fix0 x z0) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl
      · rw [hz0m, hm0]
      · rw [huz.1, (huv1 z0).1]
      · rw [huz.2, (huv1 z0).2]
    rcases hfW with (⟨b, rfl⟩ | ⟨i, rfl⟩) | hf
    · exact hfne rfl
    · have hi : i ≠ x := fun h => hfx (by subst h; rfl)
      exact hfne (fix0_ne hi z0).symm
    rcases agree hS hT f hf with h | h
    · exact hfne (hk f h)
    · exact hfne (h z0 hk)
  obtain ⟨hdm, hdu, hdv⟩ := hdT
  refine ⟨{d, mo, u, v}, ?_, ?_, ?_⟩
  · intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> assumption
  · rw [Finset.card_insert_of_notMem (by simp [hdm, hdu, hdv]),
      Finset.card_insert_of_notMem (by simp [hmu, hmv]),
      Finset.card_insert_of_notMem (by simp [huv]), Finset.card_singleton]
  · intro f hf; simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> assumption

/-- NF drops by four in the distinct-inputs case. -/
theorem nf_perbit_four_distinct {m : ℕ} {x : Fin m} {S : Finset (BF m)} (hS : NSL S) {mo : BF m}
    (hm : mo ∈ S) (hmx : ∀ z, mo z = true → z x = true) (hmna : ¬Atom mo)
    (hsens : ∃ z0, z0 x = true ∧ mo z0 = false ∧
      ∃ f, IsWire S f ∧ f ≠ (fun z => z x) ∧ f z0 ≠ f (fix0 x z0))
    {u v : BF m} (hu : IsWire S u) (hv : IsWire S v)
    (hmuv : mo = fun z => !(u z && v z)) (hua : ¬Atom u) (hva : ¬Atom v) (huv : u ≠ v) :
    NF (S.image (precomp (fix0 x))) + 4 ≤ NF S := by
  obtain ⟨D, hDS, hD4, hD⟩ := four_deaths_distinct hS hm hmx hmna hsens hu hv hmuv hua hva huv
  have := NF_image_add (fix0 x) (fix0_atom x) hDS hD
  omega

end SortVsCheck.Nand.PerBit

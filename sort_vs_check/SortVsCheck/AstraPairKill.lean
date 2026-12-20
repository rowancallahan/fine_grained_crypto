module

public import SortVsCheck.CmpB2Slope3

@[expose] public section

namespace SortVsCheck
open scoped Classical

/-- Adding wire functions cannot reduce the number of classes lost under an
atom-preserving substitution. No straight-line hypothesis is needed. -/
theorem restriction_loss_mono {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool))
    (he : ∀ p, Atom (fun y => e y p)) {A B : Finset (BF m)} (hAB : A ⊆ B) :
    N (B.image (precomp e)) + N A ≤ N (A.image (precomp e)) + N B := by
  let counted {r : ℕ} (S : Finset (BF r)) := (S.image norm).filter (fun f => ¬Triv f)
  have sub : counted A ⊆ counted B :=
    Finset.filter_subset_filter _ (Finset.image_subset_image hAB)
  let D := counted B \ counted A
  let g := fun f => norm (precomp e f)
  have cov : counted (B.image (precomp e)) ⊆ counted (A.image (precomp e)) ∪ D.image g := by
    intro f hf
    simp only [counted, Finset.mem_filter, Finset.mem_image] at hf
    obtain ⟨⟨_, ⟨u, hu, rfl⟩, rfl⟩, hnt⟩ := hf
    have hnu : ¬Triv (norm u) := by
      intro ht
      exact hnt (triv_norm.mpr (triv_cmp e he (triv_norm.mp ht)))
    by_cases h : norm u ∈ counted A
    · obtain ⟨v,hv,hvu⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h).1
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨precomp e v, Finset.mem_image.mpr ⟨v,hv,rfl⟩, cmp_congr e hvu⟩, hnt⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨norm u,Finset.mem_sdiff.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨u,hu,rfl⟩,hnu⟩,h⟩,
          norm_cmp_norm e u⟩)
  have hcov := (Finset.card_le_card cov).trans (Finset.card_union_le _ _)
  have himage : (D.image g).card ≤ D.card := Finset.card_image_le
  have hD : D.card + (counted A).card = (counted B).card :=
    Finset.card_sdiff_add_card_eq_card sub
  change (counted (B.image (precomp e))).card + (counted A).card ≤
    (counted (A.image (precomp e))).card + (counted B).card
  omega

/-- A two-bit four-loss certificate for a subfamily transfers to the full
family under the same fixing. The chain restriction is unchanged. -/
theorem pairKill_loss_of_subset {m : ℕ} {A B : Finset (BF m)} (hAB : A ⊆ B)
    (a b : Fin m) (α β : Bool)
    (h : N ((A.image (precomp (upd a α))).image (precomp (upd b β))) + 4 ≤ N A) :
    N ((B.image (precomp (upd a α))).image (precomp (upd b β))) + 4 ≤ N B := by
  let e := fun z => upd a α (upd b β z)
  have he (p : Fin m) : Atom (fun z => e z p) := by
    by_cases hp : p = a
    · subst p
      exact Or.inl ⟨α, by funext z; simp [e]⟩
    · simpa [e, upd_ne hp] using upd_atom b β p
  have hr := restriction_loss_mono e he hAB
  rw [Finset.image_image] at h ⊢
  change N (A.image (precomp e)) + 4 ≤ N A at h
  change N (B.image (precomp e)) + 4 ≤ N B
  omega

end SortVsCheck

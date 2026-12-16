module

public import SortVsCheck.AstraSlopeBonus

@[expose] public section

namespace SortVsCheck
open scoped Classical

def majorityBit (a b c : Bool) : Bool :=
  (a && b) || (a && c) || (b && c)

/-- A canonical two-pair chain on five independent variables. -/
def canonicalTwoPair : BF 5 :=
  fun z => majorityBit (z 0) (z 1) (majorityBit (z 2) (z 3) (z 4))

private theorem majorityBit_prl (pa pb x y t : Bool) :
    (if xor pa (xor (!pa) x) = xor pb (xor pb y) then t else xor pb (xor pb y)) =
      majorityBit x y t := by
  cases pa <;> cases pb <;> cases x <;> cases y <;> cases t <;> rfl

/-- Each weight-six pure chain projects to the canonical two-pair chain
under signed projections and constants. -/
theorem ch_two_pair_projection {m : ℕ} {f : BF m} (h : Ch 3 f 6 0) :
    ∃ E : (Fin 5 → Bool) → (Fin m → Bool),
      (∀ p, Triv (fun z => E z p)) ∧ precomp E f = canonicalTwoPair := by
  cases h with
  | @pair a b pa pb R n s hab hC ha hb hR =>
    cases hR with
    | @pair c d pc pd Q n' s' hcd hQ hc hd hQch =>
      cases hQch with
      | triv ht =>
        rcases ht with ⟨v,rfl⟩ | ⟨e,v,rfl⟩
        · exact (hQ ⟨_,rfl⟩).elim
        let Q : BF m := fun z => xor v (z e)
        have heQ : ¬IndepOf e Q := by
          intro hi
          have hh := hi (fun _ => false) true
          cases v <;> simp [Q] at hh
        have hec : e ≠ c := fun he => heQ (he ▸ hc)
        have hed : e ≠ d := fun he => heQ (he ▸ hd)
        have hdepC : ¬IndepOf c (prl c d pc pd Q) := by
          intro hi
          have hf := indep_fixv hcd false hi
          rw [prl_fix_b hcd hd] at hf
          exact sgl_dep_self hQ hc _ _ hf
        have hdepD : ¬IndepOf d (prl c d pc pd Q) := by
          intro hi
          have hf := indep_fixv hcd.symm false hi
          rw [prl_fix_a hcd hc] at hf
          exact sgl_dep_self hQ hd _ _ hf
        have hdepE := prl_dep_other hcd hec hed hc hd pc pd heQ
        have hca : c ≠ a := fun he => hdepC (he ▸ ha)
        have hcb : c ≠ b := fun he => hdepC (he ▸ hb)
        have hda : d ≠ a := fun he => hdepD (he ▸ ha)
        have hdb : d ≠ b := fun he => hdepD (he ▸ hb)
        have hea : e ≠ a := fun he => hdepE (he ▸ ha)
        have heb : e ≠ b := fun he => hdepE (he ▸ hb)
        let E (z : Fin 5 → Bool) (p : Fin m) :=
          if p = a then xor (!pa) (z 0) else if p = b then xor pb (z 1)
          else if p = c then xor (!pc) (z 2) else if p = d then xor pd (z 3)
          else if p = e then xor v (z 4) else false
        refine ⟨E, ?_, ?_⟩
        · intro p
          by_cases hp : p = a
          · exact Or.inr ⟨0,!pa,by funext z; simp [E,hp]⟩
          by_cases hpb : p = b
          · exact Or.inr ⟨1,pb,by funext z; simp [E,hpb,hab.symm]⟩
          by_cases hpc : p = c
          · exact Or.inr ⟨2,!pc,by funext z; simp [E,hpc,hca,hcb]⟩
          by_cases hpd : p = d
          · exact Or.inr ⟨3,pd,by funext z; simp [E,hpd,hda,hdb,hcd.symm]⟩
          by_cases hpe : p = e
          · exact Or.inr ⟨4,v,by funext z; simp [E,hpe,hea,heb,hec,hed]⟩
          exact Or.inl ⟨false,by funext z; simp [E,hp,hpb,hpc,hpd,hpe]⟩
        · funext z
          change prl a b pa pb (prl c d pc pd Q) (E z) = canonicalTwoPair z
          simp only [prl,E,Q,canonicalTwoPair,hab.symm,hca,hcb,hda,hdb,hcd.symm,
            hea,heb,hec,hed,ite_true,ite_false,majorityBit_prl]
          cases v <;> simp

/-- An eight-class lower bound for the canonical five-input function
implies the same bound for every pure two-pair chain. -/
theorem ch_two_pair_lower_of_canonical
    (base : ∀ {S : Finset (BF 5)}, SL S → IsWire S canonicalTwoPair → 8 ≤ N S)
    {m : ℕ} {f : BF m} {S : Finset (BF m)}
    (h : Ch 3 f 6 0) (hS : SL S) (hw : IsWire S f) : 8 ≤ N S := by
  obtain ⟨E,he,hf⟩ := ch_two_pair_projection h
  have hm := hw.resolve_left (fun ha => h.not_triv (by decide) (by decide) (atom_triv ha))
  have hW : IsWire (S.image (precomp E)) canonicalTwoPair :=
    Or.inr (hf ▸ Finset.mem_image_of_mem (precomp E) hm)
  exact (base (signedProjection_family E he hS) hW).trans (signedProjection_cost E he S)

/-- The only remaining hypothesis here concerns one fixed function on five bits. -/
theorem cmp_size_ge_three_of_canonical
    (base : ∀ {S : Finset (BF 5)}, SL S → IsWire S canonicalTwoPair → 8 ≤ N S)
    {w : ℕ} (hw : 3 ≤ w)
    (C : Cslib.Circuits.Circuit (Cslib.Circuits.fullSignature 2 Bool) (2*w) 1)
    (hC : ComputesLE w C) : 3*w ≤ C.size :=
  cmp_size_ge_three_of_two_pair_base (ch_two_pair_lower_of_canonical base) hw C hC

end SortVsCheck

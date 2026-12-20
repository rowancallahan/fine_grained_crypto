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

private theorem canonicalTwoPair_prl :
    canonicalTwoPair = prl 0 1 true false (prl 2 3 true false (litv 4 false)) := by
  funext z
  simp only [canonicalTwoPair,litv,prl]
  rw [← majorityBit_prl true false (z 2) (z 3), ← majorityBit_prl true false (z 0) (z 1)]
  simp

private theorem litv_nonconstant {m : ℕ} (a : Fin m) (b : Bool) : ¬Cst (litv a b) := by
  rintro ⟨k,hk⟩
  have h₀ := congrFun hk (fun _ => false)
  have h₁ := congrFun hk (fun _ => true)
  cases b <;> cases k <;> simp [litv] at h₀ h₁

/-- Every fixing of one input of the five-input chain retains one pair
level and one single level. -/
theorem canonicalTwoPair_fix_chain (i : Fin 5) (c : Bool) :
    Ch 3 (fixv i c canonicalTwoPair) 4 1 := by
  let Q := litv (4 : Fin 5) false
  let R := prl (2 : Fin 5) 3 true false Q
  have hQ : Ch 3 Q 0 0 := Ch.triv (Or.inr ⟨4,false,rfl⟩)
  have hQC : ¬Cst Q := litv_nonconstant _ _
  have hiQ (j : Fin 5) (hj : (4 : Fin 5) ≠ j) : IndepOf j Q := by
    intro z b
    simp [Q,litv,upd_ne hj]
  have hR : Ch 3 R 3 0 := Ch.pair (by decide) hQC (hiQ 2 (by decide)) (hiQ 3 (by decide)) hQ
  have hRC : ¬Cst R := fun h => hR.not_triv (by decide) (by decide) (Or.inl h)
  have hiR (j : Fin 5) (h2 : (2 : Fin 5) ≠ j) (h3 : (3 : Fin 5) ≠ j)
      (h4 : (4 : Fin 5) ≠ j) : IndepOf j R := by
    intro z b
    simp [R,prl,upd_ne h2,upd_ne h3,hiQ j h4 z b]
  have lift (j : Fin 5) (h0 : j ≠ 0) (h1 : j ≠ 1)
      (hr : Ch 3 (fixv j c R) 1 1) :
      Ch 3 (fixv j c (prl 0 1 true false R)) 4 1 := by
    rw [prl_fix_other h0 h1]
    have hnt : ¬Cst (fixv j c R) := fun hh => hr.not_triv (by decide) (by decide) (Or.inl hh)
    exact Ch.pair (by decide) hnt
      (indep_fixv h0.symm c (hiR 0 (by decide) (by decide) (by decide)))
      (indep_fixv h1.symm c (hiR 1 (by decide) (by decide) (by decide))) hr
  rw [canonicalTwoPair_prl]
  change Ch 3 (fixv i c (prl 0 1 true false R)) 4 1
  fin_cases i
  · change Ch 3 (fixv 0 c (prl 0 1 true false R)) 4 1
    rw [prl_fix_a (by decide : (0 : Fin 5) ≠ 1) (hiR 0 (by decide) (by decide) (by decide))]
    exact Ch.single hRC (hiR 1 (by decide) (by decide) (by decide)) hR
  · change Ch 3 (fixv 1 c (prl 0 1 true false R)) 4 1
    rw [prl_fix_b (by decide : (0 : Fin 5) ≠ 1) (hiR 1 (by decide) (by decide) (by decide))]
    exact Ch.single hRC (hiR 0 (by decide) (by decide) (by decide)) hR
  · apply lift 2 (by decide) (by decide)
    change Ch 3 (fixv 2 c (prl 2 3 true false Q)) 1 1
    rw [prl_fix_a (by decide) (hiQ 2 (by decide))]
    exact Ch.single hQC (hiQ 3 (by decide)) hQ
  · apply lift 3 (by decide) (by decide)
    change Ch 3 (fixv 3 c (prl 2 3 true false Q)) 1 1
    rw [prl_fix_b (by decide) (hiQ 3 (by decide))]
    exact Ch.single hQC (hiQ 2 (by decide)) hQ
  · apply lift 4 (by decide) (by decide)
    change Ch 3 (fixv 4 c (prl 2 3 true false Q)) 1 1
    have he : fixv 4 c Q = fun _ => c := by funext z; simp [Q,precomp,litv]
    rw [prl_fix_other (by decide : (4 : Fin 5) ≠ 2) (by decide : (4 : Fin 5) ≠ 3),he,prl_cst]
    exact Ch.single (litv_nonconstant _ _)
      (by intro z b; simp [litv,upd_ne (by decide : (3 : Fin 5) ≠ 2)])
      (Ch.triv (Or.inr ⟨3,false,rfl⟩))

theorem canonicalTwoPair_fix_lower (i : Fin 5) (c : Bool) {S : Finset (BF 5)}
    (hS : SL S) (hw : IsWire S (fixv i c canonicalTwoPair)) : 5 ≤ N S :=
  ch_lower_pair_bonus _ _ le_rfl hS _ _ _ (canonicalTwoPair_fix_chain i c) hw (by decide)

theorem canonicalTwoPair_fix_loss_le_two (i : Fin 5) (c : Bool) {S : Finset (BF 5)}
    (hS : SL S) (hw : IsWire S canonicalTwoPair) (hN : N S ≤ 7) :
    N S ≤ N (S.image (precomp (upd i c))) + 2 := by
  have h := canonicalTwoPair_fix_lower i c (sl_cmp _ (upd_atom i c) hS)
    (isWire_cmp _ (upd_atom i c) hw)
  omega

end SortVsCheck

module

public import SortVsCheck.TwoCmpNoShare
public import SortVsCheck.CmpB2Slope3

@[expose] public section

namespace SortVsCheck.JobCosts
open Cslib.Circuits BlockZero
open scoped Classical

private theorem outer_zero_losses {w : ℕ} {S : Finset (BF (3 * w))}
    (hS : SL S) {F : BF (3 * w)} (hW : IsWire S F) (d : Bool)
    (hprobe : ∀ j : Fin w, F (unitKeys ![false, false, d] j) = true ∧
      F (unitKeys ![true, false, d] j) = false ∧
      F (unitKeys ![true, true, d] j) = true) :
    ∀ T : Finset (Fin (3 * w)), (∀ p ∈ T, ∃ j : Fin w, p = pos 0 j) →
      N (S.image (precomp (zeroOn T))) + T.card ≤ N S := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    have he : precomp (zeroOn (∅ : Finset (Fin (3 * w)))) = id := by
      funext f z
      change f (zeroOn ∅ z) = f z
      congr 1
    simp [he]
  | @insert t T ht ih =>
    intro hT
    obtain ⟨j, rfl⟩ := hT t (Finset.mem_insert_self _ _)
    have hprev := ih (fun p hp => hT p (Finset.mem_insert_of_mem hp))
    let R := S.image (precomp (zeroOn T))
    let f := precomp (zeroOn T) F
    have hwire := isWire_cmp _ (zeroOn_atom T) hW
    have hpres (P : Fin 3 → Bool) : zeroOn T (unitKeys P j) = unitKeys P j := by
      funext p
      by_cases hp : p ∈ T
      · obtain ⟨l, rfl⟩ := hT p (Finset.mem_insert_of_mem hp)
        have hl : l ≠ j := fun e => ht (by simpa [e] using hp)
        simp [zeroOn, hp, unitKeys, hl]
      · simp [zeroOn, hp]
    let x := unitKeys ![false, false, d] j
    let y := unitKeys ![true, false, d] j
    let z := unitKeys ![true, true, d] j
    have hyx : upd (pos (0 : Fin 3) j) true x = y := by
      funext p
      obtain ⟨i, l, rfl⟩ := pos_surjective p
      fin_cases i <;> simp [x, y, unitKeys, upd_pos]
    have hzy : upd (pos (1 : Fin 3) j) true y = z := by
      funext p
      obtain ⟨i, l, rfl⟩ := pos_surjective p
      fin_cases i <;> simp [y, z, unitKeys, upd_pos]
    have fx : f x = true := by
      change F (zeroOn T x) = _
      rw [hpres]
      exact (hprobe j).1
    have fy : f y = false := by
      change F (zeroOn T y) = _
      rw [hpres]
      exact (hprobe j).2.1
    have fz : f z = true := by
      change F (zeroOn T z) = _
      rw [hpres]
      exact (hprobe j).2.2
    have ha : ¬IndepOf (pos (0 : Fin 3) j) f := by
      intro h
      have := h x true
      rw [hyx, fx, fy] at this
      contradiction
    have hb : ¬IndepOf (pos (1 : Fin 3) j) f := by
      intro h
      have := h y true
      rw [hzy, fy, fz] at this
      contradiction
    have htriv : ¬Triv f := by
      rintro (⟨c, he⟩ | ⟨p, c, he⟩)
      · exact ha (by rw [he]; intro _ _; rfl)
      · by_cases hp : p = pos (0 : Fin 3) j
        · apply hb
          intro z c'
          simp only [he, upd_ne (fun e => (by decide : (0 : Fin 3) ≠ 1)
            (pos_injective (hp.symm.trans e)).1)]
        · apply ha
          intro z c'
          simp only [he, upd_ne hp]
    have hm : f ∈ R := hwire.resolve_left (fun h => htriv (atom_triv h))
    have loss := kill_one (sl_cmp _ (zeroOn_atom T) hS) _ false ⟨f, hm, htriv, ha⟩
    have he : R.image (precomp (upd (pos (0 : Fin 3) j) false)) =
        S.image (precomp (zeroOn (insert (pos (0 : Fin 3) j) T))) := by
      change (S.image _).image _ = _
      rw [Finset.image_image]
      congr 1
      funext f z
      change f (zeroOn T (upd (pos (0 : Fin 3) j) false z)) = _
      congr 1
      funext p
      by_cases hp : p = pos (0 : Fin 3) j
      · subst p; simp [zeroOn, ht]
      · simp [zeroOn, hp, upd_ne hp]
    rw [he] at loss
    rw [Finset.card_insert_of_notMem ht]
    omega

private theorem outer_family_bound {w : ℕ} {S : Finset (BF (3 * (w + 1)))}
    {F G : BF (3 * (w + 1))} (hS : SL S) (h0 : IsWire S F) (h1 : IsWire S G)
    (d : Bool) (hp : ∀ j : Fin (w + 1), F (unitKeys ![false, false, d] j) = true ∧
      F (unitKeys ![true, false, d] j) = false ∧ F (unitKeys ![true, true, d] j) = true)
    (hkeepG : ∀ z, key z (0 : Fin 3) = (fun _ => false) → G z = LE3 (w+1) 1 2 z) :
    2 * (2 * (w+1) - 1) ≤ N S := by
  let T := Finset.univ.image (fun j : Fin (w+1) => pos (0 : Fin 3) j)
  have hT : ∀ p ∈ T, ∃ j : Fin (w+1), p = pos 0 j := by
    intro p hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨j, rfl⟩
  have hc : T.card = w+1 := by
    dsimp [T]
    rw [Finset.card_image_of_injective _ (fun _ _ h => (pos_injective h).2),
      Finset.card_univ, Fintype.card_fin]
  have loss := outer_zero_losses hS h0 d hp T hT
  rw [hc] at loss
  have he : precomp (zeroOn T) G =
      LEG (fun j => pos (1 : Fin 3) j) (fun j => pos (2 : Fin 3) j) := by
    have hkeep (i : Fin 3) (hi : i ≠ 0) (j : Fin (w+1)) : pos i j ∉ T :=
      fun hm => by obtain ⟨l, hl⟩ := hT _ hm; exact hi (pos_injective hl).1
    funext z
    have hkey (i : Fin 3) (hi : i ≠ 0) : key (zeroOn T z) i = key z i := by
      funext j
      change zeroOn T z (pos i j) = z (pos i j)
      simp [zeroOn, hkeep i hi j]
    have ha : key (zeroOn T z) 0 = fun _ => false := by
      funext j
      change zeroOn T z (pos (0 : Fin 3) j) = _
      simp [zeroOn, T]
    change G (zeroOn T z) = _
    rw [hkeepG _ ha]
    simp only [LE3, LEG, hkey 1 (by decide), hkey 2 (by decide)]
    rfl
  have hV := isWire_cmp _ (zeroOn_atom T) h1
  rw [he] at hV
  have hCh := ch_LEG (ω := 3) (by decide) w
    (fun j => pos (1 : Fin 3) j) (fun j => pos (2 : Fin 3) j)
    (fun _ _ h => (pos_injective h).2) (fun _ _ h => (pos_injective h).2)
    (fun _ _ h => (by decide : (1 : Fin 3) ≠ 2) (pos_injective h).1)
  have hlo := ch_lower _ _ le_rfl (sl_cmp _ (zeroOn_atom T) hS) _ _ _ hCh hV
  omega

/-- Fixing the first key loses w classes and leaves a comparison of width w. -/
theorem twoCmp_size_ge_outer {w : ℕ} {C : Circuit (fullSignature 2 Bool) (3 * w) 2}
    (hC : ComputesTwoCmp w C) : 2 * (2 * w - 1) ≤ C.size := by
  cases w with
  | zero => simp
  | succ w =>
    let S := gateSet C.program B2
    have hS : SL S := sl_gateSet C.program B2 (fanInAtMost_two_full C.program)
    have hW (i : Fin 2) : IsWire S (fun z => C.eval B2 z i) :=
      isWire_wireFunction _ _ _
    have h0 : IsWire S (LE3 (w+1) 0 1) := by
      rw [show LE3 (w+1) 0 1 = (fun z => C.eval B2 z 0) from funext fun z => (hC z).1.symm]
      exact hW 0
    have h1 : IsWire S (LE3 (w+1) 1 2) := by
      rw [show LE3 (w+1) 1 2 = (fun z => C.eval B2 z 1) from funext fun z => (hC z).2.symm]
      exact hW 1
    have hlo := outer_family_bound hS h0 h1 false (by
      intro j
      refine ⟨le3_unit_eq _ j 0 1 rfl, ?_, le3_unit_eq _ j 0 1 rfl⟩
      rw [le3_unit_pos _ j 0 1 (by decide) (by decide)]) (fun _ _ => rfl)
    exact hlo.trans ((N_le_card S).trans
      (by simpa [S, gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C.size))))))

theorem twoCmpNoShare_zero_outer : TwoCmpNoShareOpen 0 := by
  intro w C hC
  simpa using twoCmp_size_ge_outer hC

/-- The three-key sortedness checker needs at least `4w−2` gates. -/
theorem checksSorted_three_size_ge_outer {w : ℕ}
    {C : Circuit (fullSignature 2 Bool) (3 * w) 1}
    (hC : ChecksSorted B2 C) : 2 * (2 * w - 1) ≤ C.size := by
  cases w with
  | zero => simp
  | succ w =>
    let S := gateSet C.program B2
    let f := fun z => C.eval B2 z 0
    have hS : SL S := sl_gateSet C.program B2 (fanInAtMost_two_full C.program)
    have hW : IsWire S f := isWire_wireFunction _ _ _
    have hspec (z : Fin (3 * (w+1)) → Bool) :
        f z = (LE3 (w+1) 0 1 z && LE3 (w+1) 1 2 z) := by
      rw [Bool.eq_iff_iff, hC, Bool.and_eq_true]
      simp only [LE3, decide_eq_true_eq, SortedKeys]
      constructor
      · intro h
        exact ⟨h 0 1 (by decide), h 1 2 (by decide)⟩
      · rintro ⟨h01, h12⟩ i j hij
        fin_cases i <;> fin_cases j <;> first
        | exact le_rfl
        | exact h01
        | exact h12
        | exact h01.trans h12
        | exfalso; exact (by decide : ¬ _) hij
    have hlo := outer_family_bound hS hW hW true (by
      intro j
      refine ⟨?_, ?_, ?_⟩
      · have he : LE3 (w+1) 1 2 (unitKeys ![false, false, true] j) = true := by
          unfold LE3
          rw [val_key_unitKeys_zero _ j 1 (by decide)]
          simp
        rw [hspec, le3_unit_eq _ j 0 1 rfl, he]
        rfl
      · rw [hspec, le3_unit_pos _ j 0 1 (by decide) (by decide)]
        rfl
      · rw [hspec, le3_unit_eq _ j 0 1 rfl, le3_unit_eq _ j 1 2 rfl]
        rfl) (by
      intro z hz
      rw [hspec]
      have ha : LE3 (w+1) 0 1 z = true := by
        simp [LE3, hz, val_const_false]
      rw [ha]
      rfl)
    exact hlo.trans ((N_le_card S).trans
      (by simpa [S, gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C.size))))))

end SortVsCheck.JobCosts

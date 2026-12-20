module

public import SortVsCheck.AstraMaskRank
public import SortVsCheck.IsolationOne
public import SortVsCheck.Phi
public import SortVsCheck.TwoKeyBase8

@[expose] public section
namespace SortVsCheck
open scoped Classical

/-- Dualize the winner slice, place the isolated minimum last, and
restrict to the standard two-key embedding. -/
theorem lastTop_one_lower {w L : ℕ} (hL : SortFamBound 2 (w+1) L)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (hT : SL T)
    (hW : ∀ p, IsWire T (fun z => F (zero {k} z) p)) :
    L ≤ N (T.image (precomp (upd (pos k 0) true))) := by
  let t := pos k (0 : Fin (w+2))
  let U := T.image (precomp (upd t true))
  let σ := Equiv.swap k (Fin.last 2)
  let P := permInp (w := w+2) σ
  let E := isoE 2 (w+1)
  let G := fun z => dualSort F (P z)
  have hs : IsSort G := hF.dualSort.perm σ
  have fixed (z) : zero {k} (upd t true (negIn (P (E z)))) = negIn (P (E z)) := by
    have top (i : Fin 3) : negIn (P (E z)) (pos i 0) = decide (i = k) := by
      change (!key (permInp σ (E z)) i 0) = _
      rw [key_permInp]
      by_cases hi : i = k
      · subst i
        simp [key,σ,E,isoE]
        exact embK_last 2 (w+2) (emb1n 2 (w+1) z) 0
      have ne : σ i ≠ Fin.last 2 := by
        rw [← show σ k = Fin.last 2 from Equiv.swap_apply_left _ _]
        exact σ.injective.ne hi
      obtain ⟨j,hj⟩ := Fin.eq_castSucc_of_ne_last ne
      rw [← hj]
      simp [key,E,isoE,hi]
    rw [upd_eq_self (show negIn (P (E z)) t = true by simp [t,top])]
    funext p
    obtain ⟨i,j,rfl⟩ := pos_surjective p
    by_cases hj : j = 0
    · subst j
      by_cases hi : i = k <;> simp [top,hi]
    simp [hj]
  have sU : SL U := sl_cmp _ (upd_atom t true) hT
  have pa : ∀ p, Atom (fun z => P z p) := fun p => Or.inr ⟨keyIdx σ (w+2) p,rfl⟩
  have ea : ∀ p, Atom (fun z => E z p) := isoE_atom 2 (w+1)
  refine le_trans (hL _ (isoF G) hs.dropMin.lowSort1
    (sl_cmp E ea (sl_cmp P pa (sl_dual sU))) ?_)
    ((N_cmp_le E ea _).trans ((N_cmp_le P pa _).trans (N_dual_le U)))
  intro p
  obtain ⟨i,j,rfl⟩ := pos_surjective p
  rw [isoF_pos]
  have wire := isWire_cmp E ea (isWire_cmp P pa (isWire_dual
    (isWire_cmp _ (upd_atom t true) (hW (pos (Fin.rev i.succ) j.succ)))))
  have eq : precomp E (fun z => G z (pos i.succ j.succ)) =
      precomp E (precomp P (dual (precomp (upd t true)
        (fun z => F (zero {k} z) (pos (Fin.rev i.succ) j.succ))))) := by
    funext z
    simp only [G,dualSort,ofKeys_pos,precomp,dual,fixed]
  rw [eq]
  exact wire

/-- Combine the two-key base bound and the masked loss on the same slice. -/
theorem muxResidual_tight_winner_interval {w B : ℕ} (hw : 2 ≤ w+1)
    (hB : SortFamBound 3 (w+1) B)
    {S : Finset (BF (3 * (w+2)))} {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hN : N (twoTopZeroW S i j) = B + 1) :
    let n := N ((twoTopZeroW S i j).image (precomp (upd (pos k 0) true)))
    4 * (w+1) ≤ n ∧ n + (w+1) ≤ B := by
  refine ⟨?_,muxResidual_tight_one_bound hw hB hF hS hW hij hik hjk hN⟩
  have ht : twoTopZeroW S i j = S.image (precomp (zero ({k} : Finset (Fin 3)))) := by
    have hR := univ_erase_pair i j k hjk hij hik
    have hz : ({j,k} : Finset (Fin 3)).erase j = {k} := by ext a; simp [hjk]
    rw [← hz, ← image_zero_upd, zero_pair_eq S hR]
    rfl
  rw [ht]
  exact lastTop_one_lower (sortFamBound_two_4w hw) hF k (sl_cmp _ (zero_atom {k}) hS)
    (fun p => isWire_cmp _ (zero_atom {k}) (hW p))

end SortVsCheck

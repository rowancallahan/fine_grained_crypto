module

public import SortVsCheck.CmpB2Slope3
public import SortVsCheck.BlockZero

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits BlockZero
open scoped Classical

private theorem checkN_prefix_losses {n w : ℕ}
    {S : Finset (BF ((n+2)*w))} {F : BF ((n+2)*w)}
    (hS : SL S) (hW : IsWire S F) (hF : ∀ z, F z = true ↔ SortedKeys z) :
    ∀ T : Finset (Fin ((n+2)*w)),
      (∀ p ∈ T, ∃ (i : Fin (n+2)) (j : Fin w), i.val < n ∧ p = pos i j) →
      N (S.image (precomp (zeroOn T))) + T.card ≤ N S := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _
    have he : precomp (zeroOn (∅ : Finset (Fin ((n+2)*w)))) = id := by
      funext f z
      change f (zeroOn ∅ z) = f z
      congr 1
    simp [he]
  | @insert t T ht ih =>
    intro hT
    obtain ⟨i, j, hi, rfl⟩ := hT t (Finset.mem_insert_self _ _)
    have hprev := ih (fun p hp => hT p (Finset.mem_insert_of_mem hp))
    let R := S.image (precomp (zeroOn T))
    let f := precomp (zeroOn T) F
    let pen : Fin (n+2) := ⟨n, by omega⟩
    let last : Fin (n+2) := ⟨n+1, by omega⟩
    have hpen : pos pen j ∉ T := by
      intro hp
      obtain ⟨a, b, ha, he⟩ := hT _ (Finset.mem_insert_of_mem hp)
      have := congrArg Fin.val (pos_injective he).1
      change n = a.val at this
      omega
    have hzero : f (fun _ => false) = true := by
      have h : zeroOn T (fun _ => false) = fun _ => false := by
        funext p
        simp [zeroOn]
      change F (zeroOn T (fun _ => false)) = true
      rw [h, hF]
      exact fun _ _ _ => le_rfl
    have rejects (a : Fin (n+2)) (ha : a < last) (hm : pos a j ∉ T) :
        f (upd (pos a j) true (fun _ => false)) ≠ true := by
      let z := upd (pos a j) true (fun _ => false)
      have hfix : zeroOn T z = z := by
        funext p
        by_cases hp : p = pos a j
        · subst p; simp [zeroOn, hm]
        · simp [zeroOn, z, upd_ne hp]
      change F (zeroOn T z) ≠ true
      rw [hfix]
      change ¬ (F z = true)
      rw [hF]
      intro hs
      have hpos : 0 < val (key z a) := val_pos (j := j) (by simp [key, z])
      have hlast : val (key z last) = 0 := val_eq_zero fun l => by
        have hn : pos last l ≠ pos a j := fun e => (ne_of_lt ha) (pos_injective e).1.symm
        simp [key, z, upd_ne hn]
      have := hs a last ha.le
      omega
    have hdep (a : Fin (n+2)) (ha : a < last) (hm : pos a j ∉ T) :
        ¬IndepOf (pos a j) f := by
      intro h
      exact rejects a ha hm ((h (fun _ => false) true).trans hzero)
    have ha := hdep i (show i.val < n+1 by omega) ht
    have hb := hdep pen (show n < n+1 by omega) hpen
    have htriv : ¬Triv f := by
      rintro (⟨c, he⟩ | ⟨p, c, he⟩)
      · exact ha (by rw [he]; intro _ _; rfl)
      · by_cases hp : p = pos i j
        · apply hb
          intro z c'
          have hn : p ≠ pos pen j := fun e => by
            have hh := congrArg Fin.val (pos_injective (hp.symm.trans e)).1
            change i.val = n at hh
            omega
          simp only [he, upd_ne hn]
        · apply ha
          intro z c'
          simp only [he, upd_ne hp]
    have hmem : f ∈ R := (isWire_cmp _ (zeroOn_atom T) hW).resolve_left
      (fun h => htriv (atom_triv h))
    have loss := kill_one (sl_cmp _ (zeroOn_atom T) hS) _ false ⟨f, hmem, htriv, ha⟩
    have he : R.image (precomp (upd (pos i j) false)) =
        S.image (precomp (zeroOn (insert (pos i j) T))) := by
      change (S.image _).image _ = _
      rw [Finset.image_image]
      congr 1
      funext f z
      change f (zeroOn T (upd (pos i j) false z)) = _
      congr 1
      funext p
      by_cases hp : p = pos i j
      · subst p; simp [zeroOn, ht]
      · simp [zeroOn, hp, upd_ne hp]
    rw [he] at loss
    rw [Finset.card_insert_of_notMem ht]
    omega

/-- Fixing the prefix keys leaves one comparison after at least one loss per fixed input. -/
theorem checksSorted_size_ge_prefix {n w : ℕ} (hn : 2 ≤ n) (hw : 1 ≤ w)
    {C : Circuit (fullSignature 2 Bool) (n*w) 1} (hC : ChecksSorted B2 C) :
    (n+1)*w - 2 ≤ C.size := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  obtain ⟨w, rfl⟩ : ∃ k, w = k+1 := ⟨w-1, by omega⟩
  let pen : Fin (n+2) := ⟨n, by omega⟩
  let last : Fin (n+2) := ⟨n+1, by omega⟩
  let T := Finset.univ.image (fun p : Fin n × Fin (w+1) =>
    pos (Fin.castAdd 2 p.1) p.2)
  have hT : ∀ p ∈ T, ∃ (i : Fin (n+2)) (j : Fin (w+1)), i.val < n ∧ p = pos i j := by
    intro p hp
    obtain ⟨⟨i,j⟩, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨Fin.castAdd 2 i,j,i.isLt,rfl⟩
  have hc : T.card = n*(w+1) := by
    dsimp [T]
    rw [Finset.card_image_of_injective _ ?_, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    intro x y h
    obtain ⟨h1,h2⟩ := pos_injective h
    exact Prod.ext (Fin.ext (congrArg (fun i : Fin (n+2) => i.val) h1)) h2
  let S := gateSet C.program B2
  let F := fun z => C.eval B2 z 0
  have hS : SL S := sl_gateSet C.program B2 (fanInAtMost_two_full C.program)
  have hW : IsWire S F := isWire_wireFunction _ _ _
  have loss := checkN_prefix_losses hS hW hC T hT
  rw [hc] at loss
  have he : precomp (zeroOn T) F =
      LEG (fun j => pos pen j) (fun j => pos last j) := by
    funext z
    let x := zeroOn T z
    have hpre (i : Fin (n+2)) (hi : i.val < n) : val (key x i) = 0 := by
      apply val_eq_zero
      intro j
      have hm : pos i j ∈ T := Finset.mem_image.mpr
        ⟨(⟨i.val,hi⟩,j), Finset.mem_univ _, by congr 1⟩
      change zeroOn T z (pos i j) = _
      simp [zeroOn, hm]
    have hkeep (i : Fin (n+2)) (hi : n ≤ i.val) : key x i = key z i := by
      funext j
      have hm : pos i j ∉ T := by
        intro hp
        obtain ⟨a,b,ha,h⟩ := hT _ hp
        have := congrArg Fin.val (pos_injective h).1
        omega
      change zeroOn T z (pos i j) = z (pos i j)
      simp [zeroOn, hm]
    change F x = _
    rw [Bool.eq_iff_iff, hC]
    change SortedKeys x ↔ decide (val (key z pen) ≤ val (key z last)) = true
    rw [decide_eq_true_eq, ← hkeep pen le_rfl, ← hkeep last (by dsimp [last]; omega)]
    constructor
    · intro hs
      exact hs pen last (show n ≤ n+1 by omega)
    · intro hl i j hij
      by_cases hp : i.val < n
      · rw [hpre _ hp]; exact Nat.zero_le _
      · have hi : i = pen ∨ i = last := by
          have := i.isLt
          by_cases h : i.val = n
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext (by change i.val = n+1; omega))
        have hj : j = pen ∨ j = last := by
          have := j.isLt
          have hh : i.val ≤ j.val := hij
          by_cases h : j.val = n
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext (by change j.val = n+1; omega))
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · exact le_rfl
        · exact hl
        · exact False.elim ((by omega : ¬ n+1 ≤ n) hij)
        · exact le_rfl
  have hV := isWire_cmp _ (zeroOn_atom T) hW
  rw [he] at hV
  have hCh := ch_LEG (ω := 3) (by decide) w
    (fun j => pos pen j) (fun j => pos last j)
    (fun _ _ h => (pos_injective h).2) (fun _ _ h => (pos_injective h).2)
    (fun _ _ h => by
      have hh := congrArg Fin.val (pos_injective h).1
      change n = n+1 at hh
      omega)
  have hlo := ch_lower _ _ le_rfl (sl_cmp _ (zeroOn_atom T) hS) _ _ _ hCh hV
  have hsize : N S ≤ C.size := (N_le_card S).trans
    (by simpa [S, gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C.size)))))
  rw [show n+2+1 = n+3 by omega, Nat.add_mul]
  omega

end SortVsCheck

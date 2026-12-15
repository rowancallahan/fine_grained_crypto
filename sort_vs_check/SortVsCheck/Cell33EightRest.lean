module

public import SortVsCheck.Cell33Eight
public import SortVsCheck.Cell33ThetaM
public import SortVsCheck.Cell33ThetaO

/-!
# `L8Theta` narrowed: the AND/OR half of THETA0 is proved

`L8Theta` (`Cell33Eight.lean`) asks for an eighth non-new class under `Z(0,c)` in the THETA case
(no single top fixing kills three). `theta0_and_eight` (`Cell33ThetaM.lean`) proves it when every
top has a singleton XOR reader (THETA0) and the first top output is AND/OR-type. What is left is
the OPEN index-level statement `L8Rest`: THETA1 (some top read by both AND and OR) or a first top
output of XOR type. `l8Theta_of_rest : L8Rest → L8Theta`, hence
`widthStep_three_eight_of_rest : ThinMaskedOpen3 → L8Rest → WidthStep 3 8`.

Narrower: `theta0_eight` (`Cell33ThetaO.lean`) proves all of THETA0, so only THETA1 is left:
OPEN `L8Rest1`, `l8Theta_of_rest1`, `widthStep_three_eight_of_rest1`.
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

namespace Theta
open BlockZero

/-- **OPEN.** The remaining THETA cases have eight non-new indices for some `c`: THETA1, or THETA0
with a first top output that is not AND/OR-type. -/
def L8Rest : Prop :=
  ∀ (m : ℕ) (T : Tc m), HSmall T → ∀ o, FirstX T o →
    ((∃ s ∈ T.Tt, AO T s) ∨ ¬∃ x0 y0 k : Bool, ∀ a b, T.op o a b = xor k (decide (a = x0 ∧ b = y0))) →
    ∃ c, ∃ I : Finset ℕ, I.card = 8 ∧ ∀ i ∈ I, i < T.n ∧ NonNew T.g (Zc T.Tt c) i

theorem theta_core8 (H : L8Rest) {m : ℕ} (T : Tc m) (hH : HSmall T) :
    ∃ c, ∃ I : Finset ℕ, I.card = 8 ∧ ∀ i ∈ I, i < T.n ∧ NonNew T.g (Zc T.Tt c) i := by
  have hP : ∃ i, i < T.n ∧ IsXf T.Tt (T.g i) := ⟨T.iA, T.hiA.1, Or.inl T.hiA.2⟩
  have ho : FirstX T (Nat.find hP) :=
    ⟨(Nat.find_spec hP).1, (Nat.find_spec hP).2, fun j hj hX =>
      Nat.find_min hP hj ⟨lt_trans hj (Nat.find_spec hP).1, hX⟩⟩
  by_cases hao : ∃ s ∈ T.Tt, AO T s
  · exact H m T hH _ ho (Or.inl hao)
  · by_cases hand : ∃ x0 y0 k : Bool, ∀ a b, T.op (Nat.find hP) a b = xor k (decide (a = x0 ∧ b = y0))
    · push Not at hao
      exact theta0_and_eight T hH hao ho hand
    · exact H m T hH _ ho (Or.inr hand)

/-- **OPEN.** THETA1 (some top read by both the AND and the OR output) has eight non-new indices
for some `c`. -/
def L8Rest1 : Prop :=
  ∀ (m : ℕ) (T : Tc m), HSmall T → (∃ s ∈ T.Tt, AO T s) →
    ∃ c, ∃ I : Finset ℕ, I.card = 8 ∧ ∀ i ∈ I, i < T.n ∧ NonNew T.g (Zc T.Tt c) i

theorem rest_of_rest1 (H : L8Rest1) : L8Rest := by
  intro m T hH o ho hcase
  by_cases hao : ∃ s ∈ T.Tt, AO T s
  · exact H m T hH hao
  · push Not at hao
    exact theta0_eight T hH hao ho

/-- **THETA1 is impossible.** If a top `t0` is read only by the AND and the OR output, then at points
where the other two tops differ no member sees `t0` (AND is `0`, OR is `1` there), but the median
output equals `t0` at such points. -/
theorem not_AO {m : ℕ} (T : Tc m) {t0 : Fin m} (ht0 : t0 ∈ T.Tt) (hao : AO T t0) : False := by
  obtain ⟨s1, s2, h01, h02, h12, hTt⟩ := triple T.hT ht0
  have claim : ∀ j, j < T.n → ∀ z : Fin m → Bool, z s1 = true → z s2 = false →
      T.g j (upd t0 false z) = T.g j (upd t0 true z) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj z h1 h2
      by_cases hA : j = T.iA
      · subst hA
        rw [T.hiA.2, hTt, thrOn_three h01 h02 h12, thrOn_three h01 h02 h12]
        simp [upd_ne h01.symm, upd_ne h02.symm, h1, h2]
      by_cases hO : j = T.iO
      · subst hO
        rw [T.hiO.2, hTt, thrOn_three h01 h02 h12, thrOn_three h01 h02 h12]
        simp [upd_ne h01.symm, upd_ne h02.symm, h1, h2]
      have wire : ∀ W, (W = T.U j ∨ W = T.V j) → (Triv W ∨ ∃ k < j, W = T.g k) →
          W (upd t0 false z) = W (upd t0 true z) := by
        intro W hWm hW
        rcases hW with (⟨b, rfl⟩ | ⟨p, b, hp⟩) | ⟨k, hk, rfl⟩
        · rfl
        · by_cases hpt : p = t0
          · subst hpt
            exfalso
            have hrd : Rd T.toCx p j := by
              refine ⟨hj, b, ?_⟩
              rcases hWm with rfl | rfl
              · exact Or.inl (by rw [hp]; rfl)
              · exact Or.inr (by rw [hp]; rfl)
            rcases (hao j).1 hrd with e | e
            · exact hA e
            · exact hO e
          · rw [hp]; simp [upd_ne hpt]
        · exact ih k hk (lt_trans hk hj) z h1 h2
      rw [T.gate j hj]
      simp only
      rw [wire (T.U j) (Or.inl rfl) (T.wU j hj), wire (T.V j) (Or.inr rfl) (T.wV j hj)]
  have := claim T.iM T.hiM.1 (fun p => decide (p = s1)) (by simp) (by simp [Ne.symm h12])
  rw [T.hiM.2, hTt, thrOn_three h01 h02 h12, thrOn_three h01 h02 h12] at this
  simp [upd_ne h01.symm, upd_ne h02.symm, Ne.symm h12] at this

/-- `L8Rest1` holds vacuously. -/
theorem l8Rest1 : L8Rest1 := fun _ T _ ⟨_, ht0, hao⟩ => (not_AO T ht0 hao).elim

end Theta

/-- `L8Rest` gives `L8Theta`. -/
theorem l8Theta_of_rest (H : Theta.L8Rest) : L8Theta := by
  intro w F S hF hS hW hsmall
  obtain ⟨n, g, op, U, V, D⟩ := Theta.exists_der hS
  have hcard := Theta.TtS_card (w := w)
  have idx : ∀ (k : ℕ) (p : Fin (3 * (w + 2))), 1 ≤ k →
      Theta.IsXf (Theta.TtS w) (BlockZero.thrOn (Theta.TtS w) k) →
      (∀ z, F z p = BlockZero.thrOn (Theta.TtS w) k z) →
      ∃ i, i < n ∧ g i = BlockZero.thrOn (Theta.TtS w) k := by
    intro k p hk hX hFp
    have hfun : (fun z => F z p) = BlockZero.thrOn (Theta.TtS w) k := funext hFp
    have hw := hW p
    rw [hfun] at hw
    have hmem : BlockZero.thrOn (Theta.TtS w) k ∈ S :=
      hw.resolve_left fun ha => Theta.thr_not_triv hcard hX (atom_triv ha)
    obtain ⟨i, hi, e⟩ := D.cover _ hmem (Theta.thr_not_triv hcard hX)
    refine ⟨i, hi, ?_⟩
    rw [← e]
    exact Theta.norm_eq_self (Theta.thrOn_false hk)
  obtain ⟨iA, hiA, hgA⟩ := idx 3 (pos 0 0) (by omega) (Or.inl rfl) (Theta.topA hF)
  obtain ⟨iM, hiM, hgM⟩ := idx 2 (pos 1 0) (by omega) (Or.inr (Or.inl rfl)) (Theta.topM hF)
  obtain ⟨iO, hiO, hgO⟩ := idx 1 (pos 2 0) (by omega) (Or.inr (Or.inr rfl)) (Theta.topO hF)
  let T : Theta.Tc (3 * (w + 2)) :=
    { n := n, g := g, op := op, U := U, V := V, gate := D.gate, wU := D.wU, wV := D.wV,
      nt := D.nt, z0 := D.z0, inj := D.inj, Tt := Theta.TtS w, hT := hcard, iA := iA, iM := iM,
      iO := iO, hiA := ⟨hiA, hgA⟩, hiM := ⟨hiM, hgM⟩, hiO := ⟨hiO, hgO⟩ }
  have hH : Theta.HSmall T := by
    intro s hs c I hI
    by_contra hlt
    push Not at hlt
    obtain ⟨i, rfl⟩ := Theta.mem_TtS.1 hs
    have := Theta.kill_of_nonnew D (upd (pos i 0) c) (upd_atom _ c) I hI
    exact hsmall i c (by omega)
  obtain ⟨c, I, hI8, hI⟩ := Theta.theta_core8 H T hH
  refine ⟨c, ?_⟩
  have := Theta.kill_of_nonnew D (Theta.Zc (Theta.TtS w) c) (Theta.Zc_atom _ c) I hI
  omega

/-- **ThinMaskedOpen3 is FALSE** (H3 lift, `data/isomask_h3/`; see `Cell33ThinFix.lean`), so this is vacuous. (`ThinMaskedOpen3`, `L8Rest`): a bit layer costs `8` for three keys. -/
theorem widthStep_three_eight_of_rest (H1 : ThinMaskedOpen3) (H2 : Theta.L8Rest) :
    WidthStep 3 8 :=
  widthStep_three_eight_of H1 (l8Theta_of_rest H2)

/-- **ThinMaskedOpen3 is FALSE** (H3 lift, `data/isomask_h3/`; see `Cell33ThinFix.lean`), so this is vacuous. (`ThinMaskedOpen3`, `L8Rest`): strict separation for three keys at
every width `≥ 2`. -/
theorem strictSeparation_three_all_of_rest (H1 : ThinMaskedOpen3) (H2 : Theta.L8Rest) (k : ℕ) :
    StrictSeparation 3 (2 + k) :=
  strictSeparation_three_all_of H1 (l8Theta_of_rest H2) k

/-- **ThinMaskedOpen3 is FALSE** (H3 lift, `data/isomask_h3/`; see `Cell33ThinFix.lean`), so this is vacuous. (`ThinMaskedOpen3`, `L8Rest1`): a bit layer costs `8` for three keys. -/
theorem widthStep_three_eight_of_rest1 (H1 : ThinMaskedOpen3) (H2 : Theta.L8Rest1) :
    WidthStep 3 8 :=
  widthStep_three_eight_of_rest H1 (Theta.rest_of_rest1 H2)

/-- **ThinMaskedOpen3 is FALSE** (H3 lift, `data/isomask_h3/`; see `Cell33ThinFix.lean`), so this is vacuous. (`ThinMaskedOpen3`, `L8Rest1`): strict separation for three keys at
every width `≥ 2`. -/
theorem strictSeparation_three_all_of_rest1 (H1 : ThinMaskedOpen3) (H2 : Theta.L8Rest1) (k : ℕ) :
    StrictSeparation 3 (2 + k) :=
  strictSeparation_three_all_of_rest H1 (Theta.rest_of_rest1 H2) k

/-- `L8Theta` is a theorem. -/
theorem l8Theta : L8Theta := l8Theta_of_rest (Theta.rest_of_rest1 Theta.l8Rest1)

/-- **ThinMaskedOpen3 is FALSE** (H3 lift, `data/isomask_h3/`; see `Cell33ThinFix.lean`), so this is vacuous. A bit layer costs `8` for three keys. -/
theorem widthStep_three_eight_of_thin (H1 : ThinMaskedOpen3) : WidthStep 3 8 :=
  widthStep_three_eight_of H1 l8Theta

/-- **ThinMaskedOpen3 is FALSE** (H3 lift, `data/isomask_h3/`; see `Cell33ThinFix.lean`), so this is vacuous. Strict separation for three keys at every width
`≥ 2`. -/
theorem strictSeparation_three_all_of_thin (H1 : ThinMaskedOpen3) (k : ℕ) :
    StrictSeparation 3 (2 + k) :=
  strictSeparation_three_all_of H1 l8Theta k

end SortVsCheck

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

/-- **Conditional** (open: `ThinMaskedOpen3`, `L8Rest`): a bit layer costs `8` for three keys. -/
theorem widthStep_three_eight_of_rest (H1 : ThinMaskedOpen3) (H2 : Theta.L8Rest) :
    WidthStep 3 8 :=
  widthStep_three_eight_of H1 (l8Theta_of_rest H2)

/-- **Conditional** (open: `ThinMaskedOpen3`, `L8Rest`): strict separation for three keys at
every width `≥ 2`. -/
theorem strictSeparation_three_all_of_rest (H1 : ThinMaskedOpen3) (H2 : Theta.L8Rest) (k : ℕ) :
    StrictSeparation 3 (2 + k) :=
  strictSeparation_three_all_of H1 (l8Theta_of_rest H2) k

/-- **Conditional** (open: `ThinMaskedOpen3`, `L8Rest1`): a bit layer costs `8` for three keys. -/
theorem widthStep_three_eight_of_rest1 (H1 : ThinMaskedOpen3) (H2 : Theta.L8Rest1) :
    WidthStep 3 8 :=
  widthStep_three_eight_of_rest H1 (Theta.rest_of_rest1 H2)

/-- **Conditional** (open: `ThinMaskedOpen3`, `L8Rest1`): strict separation for three keys at
every width `≥ 2`. -/
theorem strictSeparation_three_all_of_rest1 (H1 : ThinMaskedOpen3) (H2 : Theta.L8Rest1) (k : ℕ) :
    StrictSeparation 3 (2 + k) :=
  strictSeparation_three_all_of_rest H1 (Theta.rest_of_rest1 H2) k

end SortVsCheck

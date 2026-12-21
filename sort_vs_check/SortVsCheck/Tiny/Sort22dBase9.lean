module

public import SortVsCheck.Tiny.Sort22dFin
public import SortVsCheck.TwoKeySeed14

/-!
# `TwoKeyBase9` reduced to two finite kernel checks (`Fin9 0`, `Fin9 2`)

`Fin9 p`: the rigid-family searches for both constants and the main canonical gate-list search for
the variable `p` (`0` = `a0`, `2` = `b0`) succeed.  `twoKeyBase9_of_fin9` shows these two
finite statements imply `TwoKeyBase9`.  The two statements are NOT yet kernel-checked (see
`data/core/STATUS_atom.md`, section "TwoKeyBase9 (2026-12-21)").
-/

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits
open scoped Classical

namespace Sort22d

open Sort22b Sort22c

/-- The finite statement for one variable. -/
def Fin9 (p : ℕ) : Prop :=
  ∃ (U0 U1 : List ℕ) (FM0 FM1 : List (ℕ × ℕ)),
    gsearchX (indepAdm p false) [Sort22c.rs p false 52800, Sort22c.rs p false 64908]
      (finM U0 FM0) 5 [] = true ∧
    gsearchX (indepAdm p true) [Sort22c.rs p true 52800, Sort22c.rs p true 64908]
      (finM U1 FM1) 5 [] = true ∧
    gm p U0 U1 tgM 8 6 [41120, 64250] (stF p false U0 FM0 [41120, 64250])
      (stF p true U1 FM1 [41120, 64250]) = true

theorem pw_gen {p : ℕ} (hp : p = 0 ∨ p = 2) (c : Bool) :
    [Sort22c.rs p c 52800, Sort22c.rs p c 64908].Pairwise (fun a b => hit a b = false) := by
  rcases hp with rfl | rfl <;> cases c <;> decide +kernel

theorem nt_gen {p : ℕ} (hp : p = 0 ∨ p = 2) (c : Bool) :
    ∀ t ∈ [Sort22c.rs p c 52800, Sort22c.rs p c 64908], ¬Triv (tbl t) := by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases hp with rfl | rfl <;> cases c <;> rcases ht with rfl | rfl <;>
    exact not_triv_tbl _ (by decide +kernel) (by decide +kernel)

end Sort22d

open Sort22d Sort22c in
/-- **`TwoKeyBase9` from the two finite checks.** -/
theorem twoKeyBase9_of_fin9 (h0 : Fin9 0) (h2 : Fin9 2) : TwoKeyBase9 := by
  rw [TwoKeyBase9, twoKeyN_iff]
  intro S hS hW
  by_contra hlt
  have hN : N S ≤ 8 := by omega
  have hmem : ∀ (p : Fin (2 * 2)) (n : ℕ), (fun z => sort2 2 z p) = Sort22b.tbl n →
      ¬Triv (Sort22b.tbl n) → Sort22b.tbl n ∈ S := by
    intro p n he hn
    have := hW p
    rw [he] at this
    exact this.resolve_left fun h => hn (atom_triv h)
  have h1 := hmem _ _ (funext Sort22b.out00) Sort22b.nt_41120
  have h2' := hmem _ _ (funext Sort22b.out01) Sort22b.nt_52800
  have h3 := hmem _ _ (funext Sort22b.out10) Sort22b.nt_64250
  have h4 := hmem _ _ (funext Sort22b.out11) Sort22b.nt_64908
  have hxy : (pos 0 0 : Fin (2 * 2)) ≠ pos 1 0 := by decide +kernel
  have hm : (fun z : Fin (2 * 2) → Bool => z (pos 0 0) && z (pos 1 0)) ∈ S := by
    have := hW (pos 0 0)
    rw [funext top_min] at this
    exact this.resolve_left fun h => and_not_triv' hxy (atom_triv h)
  have hM : (fun z : Fin (2 * 2) → Bool => z (pos 0 0) || z (pos 1 0)) ∈ S := by
    have := hW (pos 1 0)
    rw [funext top_max] at this
    exact this.resolve_left fun h => or_not_triv' hxy (atom_triv h)
  have hoT : ¬Triv (fun z : Fin (2 * 2) → Bool => sort2 2 z (pos 0 1)) := by
    rw [funext Sort22b.out01]; exact Sort22b.nt_52800
  have hoS : (fun z : Fin (2 * 2) → Bool => sort2 2 z (pos 0 1)) ∈ S := by
    rw [funext Sort22b.out01]; exact h2'
  obtain ⟨g, hg, hgT, hgP, t, ht, hgc⟩ :=
    first_bad hS (Sym2 (pos 0 0) (pos 1 0)) (fun _ _ => rfl) sym2_op ⟨_, hoS, hoT, min1_not_sym⟩
  have ht' : t = pos 0 0 ∨ t = pos 1 0 := by
    by_contra h
    simp only [not_or] at h
    exact ht fun z => by
      change z (Equiv.swap (pos 0 0) (pos 1 0) t) = z t
      rw [Equiv.swap_apply_of_ne_of_ne h.1 h.2]
  have hA : ∀ c : Bool, N (S.image (precomp (upd t c))) ≤ 5 := by
    intro c
    have := stepAc hxy ht' c hm hM hg hgT hgP (hgc c)
    omega
  have hp0 : (0 : ℕ) = 0 ∨ (0 : ℕ) = 2 := Or.inl rfl
  have hp2 : (2 : ℕ) = 0 ∨ (2 : ℕ) = 2 := Or.inr rfl
  rcases ht' with rfl | rfl
  · have e : tv 0 hp0 = (pos 0 0 : Fin (2 * 2)) := Fin.ext rfl
    obtain ⟨U0, U1, FM0, FM1, r0, r1, hm0⟩ := h0
    exact eight_for_p hp0 U0 U1 FM0 FM1 r0 r1 (pw_gen hp0 false) (pw_gen hp0 true)
      (nt_gen hp0 false) (nt_gen hp0 true) hm0 hS h1 h2' h3 h4 hN
      (by rw [e]; exact hA false) (by rw [e]; exact hA true)
  · have e : tv 2 hp2 = (pos 1 0 : Fin (2 * 2)) := Fin.ext rfl
    obtain ⟨U0, U1, FM0, FM1, r0, r1, hm0⟩ := h2
    exact eight_for_p hp2 U0 U1 FM0 FM1 r0 r1 (pw_gen hp2 false) (pw_gen hp2 true)
      (nt_gen hp2 false) (nt_gen hp2 true) hm0 hS h1 h2' h3 h4 hN
      (by rw [e]; exact hA false) (by rw [e]; exact hA true)

end SortVsCheck

#print axioms SortVsCheck.twoKeyBase9_of_fin9

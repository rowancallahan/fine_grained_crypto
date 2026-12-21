module

public import SortVsCheck.MinCex

/-!
# Long keys: the block route

`s(m)` = least class count of a two-key width-`m` sorter family (`SortFamBound 2 m B` says `s(m) ≥ B`).

* `Superadd` (OPEN): `s(a + b) ≥ s(a) + s(b)`, in bound form.
* `BlockSix a` (OPEN): a sorter family at width `m + a` (`m ≥ 1`) with fewer than `6(m+a) − 4`
  classes has a width-`m` sorter family with at least `6a` fewer classes. Intended witness: tie the
  top `a` pairs (measured by `lake exe blockloss`, `data/core/STATUS_longkeys.md`). The concrete
  block-tie form is not formalised; this existential form is weaker and is all the assembly needs.

Proved (no sorry, no axiom beyond the standard three):
* `sixMinusFour_of_blockSix`: `BlockSix a` (`a ≥ 1`) + the bound on `a` consecutive base widths
  `M0 … M0+a−1` (`M0 ≥ 1`) ⇒ `SortFamBound 2 m (6m − 4)` for every `m ≥ M0`.
* `sixMinusFour_of_superadd`: `Superadd` + `SortFamBound 2 4 24` + `SortFamBound 2 5 31`
  ⇒ `SortFamBound 2 m (6m − 4)` for every `m ≥ 12` (indeed `6m`).
Both base facts of the second are OPEN (only `s(2) ≥ 8` and `+4` per pair are proved).
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical

/-- Two-key sorter family at width `m`. -/
def TwoFam (m : ℕ) (S : Finset (BF (2 * m))) : Prop :=
  SL S ∧ ∀ p, IsWire S (fun z => sort2 m z p)

/-- **OPEN.** Superadditivity of the two-key class count. -/
def Superadd : Prop :=
  ∀ a b A B : ℕ, 1 ≤ a → 1 ≤ b → SortFamBound 2 a A → SortFamBound 2 b B →
    SortFamBound 2 (a + b) (A + B)

/-- **OPEN.** Block six at block length `a` (size-restricted, existential residual). -/
def BlockSix (a : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ S : Finset (BF (2 * (m + a))), TwoFam (m + a) S → N S + 5 ≤ 6 * (m + a) →
    ∃ S' : Finset (BF (2 * m)), TwoFam m S' ∧ N S' + 6 * a ≤ N S

theorem sfb_mono {n w B B' : ℕ} (h : SortFamBound n w B) (hle : B' ≤ B) : SortFamBound n w B' :=
  fun S F hF hS hW => le_trans hle (h S F hF hS hW)

/-- **Assembly from `BlockSix a`.** -/
theorem sixMinusFour_of_blockSix {a M0 : ℕ} (H : BlockSix a) (ha : 1 ≤ a) (hM : 1 ≤ M0)
    (base : ∀ m, M0 ≤ m → m < M0 + a → SortFamBound 2 m (6 * m - 4)) :
    ∀ m, M0 ≤ m → SortFamBound 2 m (6 * m - 4) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases hlt : m < M0 + a
    · exact base m hm hlt
    obtain ⟨k, rfl⟩ : ∃ k, m = k + a := ⟨m - a, by omega⟩
    have hk := ih k (by omega) (by omega)
    refine twoKeyN_iff.mpr fun S hS hW => ?_
    by_contra hc
    obtain ⟨S', hF', hN'⟩ := H k (by omega) S ⟨hS, hW⟩ (by omega)
    have := twoKeyN_iff.mp hk S' hF'.1 hF'.2
    omega

/-- `Superadd` with the two base values gives `6m` for every `m ≥ 12`. -/
theorem sixM_of_superadd (H : Superadd) (h4 : SortFamBound 2 4 24) (h5 : SortFamBound 2 5 31) :
    ∀ m, 12 ≤ m → SortFamBound 2 m (6 * m) := by
  have h8 : SortFamBound 2 8 48 := H 4 4 24 24 (by omega) (by omega) h4 h4
  have h9 : SortFamBound 2 9 55 := H 4 5 24 31 (by omega) (by omega) h4 h5
  have h10 : SortFamBound 2 10 62 := H 5 5 31 31 (by omega) (by omega) h5 h5
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases (show m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ 16 ≤ m by omega) with h | h | h | h | h
    · subst h; exact H 8 4 48 24 (by omega) (by omega) h8 h4
    · subst h; exact sfb_mono (H 8 5 48 31 (by omega) (by omega) h8 h5) (by omega)
    · subst h; exact sfb_mono (H 9 5 55 31 (by omega) (by omega) h9 h5) (by omega)
    · subst h; exact sfb_mono (H 10 5 62 31 (by omega) (by omega) h10 h5) (by omega)
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
      exact sfb_mono (H k 4 (6 * k) 24 (by omega) (by omega) (ih k (by omega) (by omega)) h4)
        (by omega)

/-- **Assembly from `Superadd`.** -/
theorem sixMinusFour_of_superadd (H : Superadd) (h4 : SortFamBound 2 4 24)
    (h5 : SortFamBound 2 5 31) : ∀ m, 12 ≤ m → SortFamBound 2 m (6 * m - 4) :=
  fun m hm => sfb_mono (sixM_of_superadd H h4 h5 m hm) (by omega)

/-- **General `Superadd` assembly.** One width `a` with `s(a) ≥ 6a` and `6m − 4` on the `a`
widths `M0 … M0+a−1` give `6m − 4` for every `m ≥ M0`. (`s(3) ≤ 17 < 18` by the stored 17-gate
sorter, so `a ≤ 3` cannot be used; `a = 4` needs `s(4) = 24` exactly; `a = 5` needs `s(5) ≥ 30`.) -/
theorem sixMinusFour_of_superadd_window (H : Superadd) {a M0 : ℕ} (ha : 1 ≤ a) (hM : 1 ≤ M0)
    (hA : SortFamBound 2 a (6 * a))
    (base : ∀ m, M0 ≤ m → m < M0 + a → SortFamBound 2 m (6 * m - 4)) :
    ∀ m, M0 ≤ m → SortFamBound 2 m (6 * m - 4) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases hlt : m < M0 + a
    · exact base m hm hlt
    obtain ⟨k, rfl⟩ : ∃ k, m = k + a := ⟨m - a, by omega⟩
    exact sfb_mono (H k a _ _ (by omega) ha (ih k (by omega) (by omega)) hA) (by omega)

end SortVsCheck

#print axioms SortVsCheck.sixMinusFour_of_blockSix
#print axioms SortVsCheck.sixMinusFour_of_superadd
#print axioms SortVsCheck.sixMinusFour_of_superadd_window

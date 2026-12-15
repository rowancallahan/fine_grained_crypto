module
public import SortVsCheck.Lift
public import SortVsCheck.TwoKeyAdaptive
/-!
# Semantic layer step and linear slope, conditional

* `LayerStepSem n a` (OPEN statement): from any sorter family at width `w + 1` one gets a sorter
  family at width `w` that is `a` classes smaller. It implies `WidthStep n a`.
* `SortSlope n a K w0` (OPEN statement): `SortFamBound n w (a * w - K)` for `w ≥ w0`.
* `strictSeparation_of_sortSlope`: CONDITIONAL, `a > 4 (n-1)` gives separation for `w > K`.
* `layerStepSem_two_five_of_adaptive`: CONDITIONAL on `TwoKeyAM0OpenAdaptive`.
-/
@[expose] public section
namespace SortVsCheck
open Cslib.Circuits

/-- OPEN. Peeling one bit per key from a sorter family at width `w + 1` gives a sorter family at
width `w` with `a` fewer classes. -/
def LayerStepSem (n a : ℕ) : Prop :=
  ∀ w ≥ 1, ∀ (S : Finset (BF (n * (w + 1)))) (F : (Fin (n * (w + 1)) → Bool) → Fin (n * (w + 1)) → Bool),
    IsSort F → SL S → (∀ p, IsWire S (fun z => F z p)) →
    ∃ (F' : (Fin (n * w) → Bool) → Fin (n * w) → Bool) (T : Finset (BF (n * w))),
      IsSort F' ∧ SL T ∧ (∀ p, IsWire T (fun z => F' z p)) ∧ N T + a ≤ N S

/-- CONDITIONAL on `LayerStepSem n a`: the semantic layer step is a width step. -/
theorem widthStep_of_layerStepSem {n a : ℕ} (H : LayerStepSem n a) : WidthStep n a := by
  intro w B hw hB S F hF hS hW
  obtain ⟨F', T, h1, h2, h3, h4⟩ := H w hw S F hF hS hW
  have := hB T F' h1 h2 h3
  omega

/-- OPEN. Linear lower bound with slope `a`, offset `K`, from width `w0`. -/
def SortSlope (n a K w0 : ℕ) : Prop :=
  ∀ w ≥ w0, SortFamBound n w (a * w - K)

/-- CONDITIONAL on `LayerStepSem n a` and a width-1 bound `B`. -/
theorem sortSlope_of_layerStepSem {n a B : ℕ} (H : LayerStepSem n a) (hB : SortFamBound n 1 B) :
    SortSlope n a (a - B) 1 := by
  intro w hw
  obtain ⟨k, rfl⟩ : ∃ k, w = 1 + k := ⟨w - 1, by omega⟩
  have h := sortFamBound_add (widthStep_of_layerStepSem H) le_rfl hB k
  intro S F hF hS hW
  have := h S F hF hS hW
  have e : a * (1 + k) = a + k * a := by ring
  omega

/-- CONDITIONAL on `SortSlope n a K w0`, `a > 4 (n-1)`: strict separation for `w ≥ max w0 (K+1)`. -/
theorem strictSeparation_of_sortSlope {n a K w0 : ℕ} (hn : 2 ≤ n) (hS : SortSlope n a K w0)
    (ha : 4 * (n - 1) < a) {w : ℕ} (hw0 : w0 ≤ w) (hK : K < w) : StrictSeparation n w := by
  refine strictSeparation_of_sortFamBound hn (by omega) (hS w hw0) ?_
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 2 := ⟨n - 2, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  simp only [show q + 2 - 1 = q + 1 by omega, show q + 2 - 2 = q by omega,
    show 4 * (v + 1) - 3 = 4 * v + 1 by omega] at *
  obtain ⟨d, rfl⟩ : ∃ d, a = 4 * (q + 1) + 1 + d := ⟨a - (4 * (q + 1) + 1), by omega⟩
  have : (4 * (q + 1) + 1 + d) * (v + 1) = (q + 1) * (4 * v + 1) + 3 * (q + 1) + (v + 1) + d * (v + 1) := by
    ring
  omega

/-- CONDITIONAL on `SortSlope n a K w0`. Ratio form: for `1 ≤ w`, `w ≥ w0`, `m * K ≤ w` there is a
checker with `(a m - 1) * |checker| ≤ 4 (n-1) m * |S|` for every sorter `S`, i.e.
sorter/checker `≥ (a m - 1) / (4 (n-1) m)`. -/
theorem sortSlope_ratio {n a K w0 : ℕ} (hn : 2 ≤ n) (hS : SortSlope n a K w0) {m w : ℕ}
    (hw : 1 ≤ w) (hw0 : w0 ≤ w) (hm : m * K ≤ w) :
    ∃ C : Circuit (fullSignature 2 Bool) (n * w) 1, ChecksSorted B2 C ∧
      ∀ S : Circuit (fullSignature 2 Bool) (n * w) (n * w), Sorts B2 S →
        (a * m - 1) * C.size ≤ 4 * (n - 1) * m * S.size := by
  obtain ⟨C, hC, hs⟩ := exists_checker_B2 hn hw
  refine ⟨C, hC, fun S hSo => ?_⟩
  have hb := size_of_sortFamBound (hS w hw0) S hSo
  have h3 : C.size ≤ 4 * (n - 1) * w := by
    refine hs.trans ?_
    obtain ⟨q, rfl⟩ : ∃ q, n = q + 2 := ⟨n - 2, by omega⟩
    simp only [show q + 2 - 1 = q + 1 by omega, show q + 2 - 2 = q by omega]
    obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
    rw [show 4 * (v + 1) - 3 = 4 * v + 1 by omega]
    nlinarith
  have e1 : (a * m - 1) * w ≤ m * (a * w - K) := by
    rcases Nat.eq_zero_or_pos (a * m) with h0 | h0
    · rw [h0]; simp
    have ha1 : 0 < a := Nat.pos_of_mul_pos_right h0
    have hm1 : 0 < m := Nat.pos_of_mul_pos_left h0
    have hk : K ≤ a * w := by
      by_contra hk
      have : K ≤ m * K := Nat.le_mul_of_pos_left _ hm1
      have : w ≤ a * w := Nat.le_mul_of_pos_left _ ha1
      omega
    have h1 : m * (a * w - K) + m * K = m * (a * w) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hk]
    have h5 : (a * m - 1) * w + w = a * m * w := by
      rw [Nat.sub_mul, Nat.one_mul]
      have : w ≤ a * m * w := Nat.le_mul_of_pos_left _ h0
      omega
    have h6 : a * m * w = m * (a * w) := by ring
    linarith
  have e2 : (a * m - 1) * C.size ≤ (a * m - 1) * (4 * (n - 1) * w) := Nat.mul_le_mul_left _ h3
  have e3 : 4 * (n - 1) * ((a * m - 1) * w) ≤ 4 * (n - 1) * (m * S.size) :=
    Nat.mul_le_mul_left _ (e1.trans (Nat.mul_le_mul_left _ hb))
  calc (a * m - 1) * C.size ≤ (a * m - 1) * (4 * (n - 1) * w) := e2
    _ = 4 * (n - 1) * ((a * m - 1) * w) := by ring
    _ ≤ 4 * (n - 1) * (m * S.size) := e3
    _ = 4 * (n - 1) * m * S.size := by ring

/-- CONDITIONAL on `SortSlope n a K w0`, `a > 4 (n-1)`: an explicit ratio above one. For
`w ≥ max w0 (2 * K)` and `w ≥ 1`, some checker `C` has `(8 (n-1) + 1) |C| ≤ 8 (n-1) |S|` for every
sorter `S`, i.e. sorter/checker `≥ 1 + 1 / (8 (n-1))`. -/
theorem sortSlope_ratio_gt_one {n a K w0 : ℕ} (hn : 2 ≤ n) (hS : SortSlope n a K w0)
    (ha : 4 * (n - 1) < a) {w : ℕ} (hw : 1 ≤ w) (hw0 : w0 ≤ w) (hK : 2 * K ≤ w) :
    ∃ C : Circuit (fullSignature 2 Bool) (n * w) 1, ChecksSorted B2 C ∧
      ∀ S : Circuit (fullSignature 2 Bool) (n * w) (n * w), Sorts B2 S →
        (8 * (n - 1) + 1) * C.size ≤ 8 * (n - 1) * S.size := by
  obtain ⟨C, hC, h⟩ := sortSlope_ratio (m := 2) hn hS hw hw0 (by omega)
  refine ⟨C, hC, fun S hSo => ?_⟩
  have := h S hSo
  have h2 : 8 * (n - 1) + 1 ≤ a * 2 - 1 := by omega
  calc (8 * (n - 1) + 1) * C.size ≤ (a * 2 - 1) * C.size := Nat.mul_le_mul_right _ h2
    _ ≤ 4 * (n - 1) * 2 * S.size := this
    _ = 8 * (n - 1) * S.size := by ring

/-- CONDITIONAL on `TwoKeyAM0OpenAdaptive`: the syntactic peel gives the semantic layer step
`LayerStepSem 2 5` (`F'` is `sort2`, `T` the peeled image). -/
theorem layerStepSem_two_five_of_adaptive (H : TwoKeyAM0OpenAdaptive) : LayerStepSem 2 5 := by
  intro w hw S F hF hS hW
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  rw [hF.eq_sort2] at hW
  obtain ⟨c, h5⟩ := step5_exists_of_adaptive H hS hW
  exact ⟨sort2 (v + 1), _, isSort_sort2 _, sl_cmp _ (embc_atom c (v + 1)) hS,
    isWire_sort2_embc c hW, h5⟩

end SortVsCheck

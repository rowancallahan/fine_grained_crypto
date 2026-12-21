module

public import SortVsCheck.CircuitLayer
public import SortVsCheck.CheckerLower

/-!
# Per-pair readers: two `LocalDegen` gates at every pair `j`

* `pairReaders_two` (**Lemma A**, proved): in every derivation of the two-key sorter family, for every
  pair `j` there are two distinct gates reading `±a_j` or `±b_j` literally.
* `localDegen_two`: hence at least two `LocalDegen` gates at `j` (first disjunct).
* `sum_LD_ge_two`: `Σ_j (#LocalDegen at j) ≥ 2 (w+2)`.
* `SumSix` (OPEN, the averaging form) and `sumSix_imp_degSix` (proved).
* `PairThreeUnlessMasked` (OPEN): the stretch statement for non-top pairs.
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical
open Theta

/-- Gate `i` has an input equal to `±a_j` or `±b_j`. -/
def PairReader {m : ℕ} (j : Fin m) (U V : ℕ → BF (2 * m)) (i : ℕ) : Prop :=
  ∃ (r : Fin 2) (b : Bool), U i = (fun z => xor b (z (pos r j))) ∨ V i = (fun z => xor b (z (pos r j)))

/-! ### Evaluation of the sorter on the cube `a_i = b_i` for `i ≠ j` -/

theorem sort2_unitKeys {m : ℕ} (P : Fin 2 → Bool) (j : Fin m) :
    sort2 m (unitKeys P j) (pos 0 j) = (P 0 && P 1) ∧
      sort2 m (unitKeys P j) (pos 1 j) = (P 0 || P 1) := by
  have hP : ∀ t, unitKeys P j (pos t j) = P t := by intro t; simp [unitKeys]
  cases h0 : P 0 <;> cases h1 : P 1
  · have e0 := val_key_unitKeys_zero P j 0 h0
    have e1 := val_key_unitKeys_zero P j 1 h1
    rw [sort2_of_le (by omega)]; simp [hP, h0, h1]
  · have e0 := val_key_unitKeys_zero P j 0 h0
    have e1 := val_key_unitKeys_pos P j 1 h1
    rw [sort2_of_le (by omega)]; simp [hP, h0, h1]
  · have e0 := val_key_unitKeys_pos P j 0 h0
    have e1 := val_key_unitKeys_zero P j 1 h1
    have hlt : val (key (unitKeys P j) 1) < val (key (unitKeys P j) 0) := by omega
    rw [sort2_of_gt hlt 0 j, sort2_of_gt hlt 1 j]; simp [hP, h0, h1]
  · have hk : key (unitKeys P j) 0 = key (unitKeys P j) 1 := by
      funext j'; simp [key, unitKeys, h0, h1]
    rw [sort2_of_le (by rw [hk])]; simp [hP, h0, h1]

theorem unit_agree {m : ℕ} (P P' : Fin 2 → Bool) (j : Fin m) (q : Fin (2 * m))
    (hq : ¬(q = pos 0 j ∨ q = pos 1 j)) : unitKeys P j q = unitKeys P' j q := by
  obtain ⟨t, j', rfl⟩ := pos_surjective q
  by_cases hj : j' = j
  · subst hj; exfalso; apply hq; fin_cases t <;> simp
  · simp [unitKeys, hj]

theorem min_not_triv {m : ℕ} (j : Fin m) : ¬Triv (fun z : Fin (2 * m) → Bool => sort2 m z (pos 0 j)) := by
  rintro (⟨c, hc⟩ | ⟨i, b, hc⟩)
  · have e : ∀ P : Fin 2 → Bool, (P 0 && P 1) = c := fun P => by
      rw [← (sort2_unitKeys P j).1]; exact congrFun hc _
    have h1 := e (fun _ => true); have h2 := e (fun _ => false)
    simp at h1 h2; simp_all
  · have e : ∀ P : Fin 2 → Bool, (P 0 && P 1) = xor b (unitKeys P j i) := fun P => by
      rw [← (sort2_unitKeys P j).1]; exact congrFun hc _
    obtain ⟨t, j', rfl⟩ := pos_surjective i
    have h0 := e (fun _ => false)
    have h1 := e (fun _ => true)
    have h2 := e (fun s => decide (s = t))
    fin_cases t <;> simp [unitKeys] at h0 h1 h2 <;> simp_all

theorem max_not_triv {m : ℕ} (j : Fin m) : ¬Triv (fun z : Fin (2 * m) → Bool => sort2 m z (pos 1 j)) := by
  rintro (⟨c, hc⟩ | ⟨i, b, hc⟩)
  · have e : ∀ P : Fin 2 → Bool, (P 0 || P 1) = c := fun P => by
      rw [← (sort2_unitKeys P j).2]; exact congrFun hc _
    have h1 := e (fun _ => true); have h2 := e (fun _ => false)
    simp at h1 h2; simp_all
  · have e : ∀ P : Fin 2 → Bool, (P 0 || P 1) = xor b (unitKeys P j i) := fun P => by
      rw [← (sort2_unitKeys P j).2]; exact congrFun hc _
    obtain ⟨t, j', rfl⟩ := pos_surjective i
    have h0 := e (fun _ => false)
    have h1 := e (fun _ => true)
    have h2 := e (fun s => decide (s ≠ t))
    fin_cases t <;> simp [unitKeys] at h0 h1 h2 <;> simp_all

/-! ### Propagating agreement through a derivation -/

theorem agree_all {n k : ℕ} {S : Finset (BF n)} {g : ℕ → BF n} {op : ℕ → Bool → Bool → Bool}
    {U V : ℕ → BF n} (D : Der S k g op U V) (A : Fin n → Prop) (G : ℕ) (z z' : Fin n → Bool)
    (hz : ∀ q, ¬A q → z q = z' q)
    (hread : ∀ i < k, (∃ q b, A q ∧ (U i = (fun x => xor b (x q)) ∨ V i = (fun x => xor b (x q)))) →
      i = G)
    (hG : G < k → g G z = g G z') : ∀ i < k, g i z = g i z' := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    by_cases hiG : i = G
    · subst hiG; exact hG hi
    · have key : ∀ X : BF n, (Triv X ∨ ∃ l < i, X = g l) →
          (∀ q b, A q → X ≠ fun x => xor b (x q)) → X z = X z' := by
        intro X hX hn
        rcases hX with (⟨c, rfl⟩ | ⟨q, b, rfl⟩) | ⟨l, hl, rfl⟩
        · rfl
        · by_cases hA : A q
          · exact absurd rfl (hn q b hA)
          · simp [hz q hA]
        · exact ih l hl (hl.trans hi)
      have hU : U i z = U i z' :=
        key _ (D.wU i hi) (fun q b hA h => hiG (hread i hi ⟨q, b, hA, Or.inl h⟩))
      have hV : V i z = V i z' :=
        key _ (D.wV i hi) (fun q b hA h => hiG (hread i hi ⟨q, b, hA, Or.inr h⟩))
      rw [D.gate i hi]; simp only [hU, hV]

theorem out_cover {m k : ℕ} {S : Finset (BF (2 * m))} {g : ℕ → BF (2 * m)}
    {op : ℕ → Bool → Bool → Bool} {U V : ℕ → BF (2 * m)} (D : Der S k g op U V)
    (hW : ∀ p, IsWire S (fun z => sort2 m z p)) (q : Fin (2 * m))
    (hq : ¬Triv (fun z : Fin (2 * m) → Bool => sort2 m z q)) :
    ∃ i < k, norm (fun z : Fin (2 * m) → Bool => sort2 m z q) = g i := by
  rcases hW q with h | h
  · exact absurd (atom_triv h) hq
  · exact D.cover _ h hq

/-- If all gates agree on two points, so does every non-trivial output wire. -/
theorem out_agree {m k : ℕ} {S : Finset (BF (2 * m))} {g : ℕ → BF (2 * m)}
    {op : ℕ → Bool → Bool → Bool} {U V : ℕ → BF (2 * m)} (D : Der S k g op U V)
    (hW : ∀ p, IsWire S (fun z => sort2 m z p)) (q : Fin (2 * m))
    (hq : ¬Triv (fun z : Fin (2 * m) → Bool => sort2 m z q)) (z z' : Fin (2 * m) → Bool)
    (h : ∀ i < k, g i z = g i z') : sort2 m z q = sort2 m z' q := by
  obtain ⟨i, hi, he⟩ := out_cover D hW q hq
  have := h i hi
  rw [← he] at this
  rcases norm_cases (fun z : Fin (2 * m) → Bool => sort2 m z q) with h1 | h1
  · rw [h1] at this; exact this
  · rw [h1] at this; simpa using this

/-! ### Lemma A -/

theorem reader_exists {m k : ℕ} {S : Finset (BF (2 * m))} {g : ℕ → BF (2 * m)}
    {op : ℕ → Bool → Bool → Bool} {U V : ℕ → BF (2 * m)} (D : Der S k g op U V)
    (hW : ∀ p, IsWire S (fun z => sort2 m z p)) (j : Fin m) (r : Fin 2) :
    ∃ i < k, ∃ b, U i = (fun z => xor b (z (pos r j))) ∨ V i = (fun z => xor b (z (pos r j))) := by
  by_contra hno
  have hno' : ∀ i < k, ∀ b, ¬(U i = (fun z => xor b (z (pos r j))) ∨
      V i = (fun z => xor b (z (pos r j)))) := fun i hi b h => hno ⟨i, hi, b, h⟩
  have hz : ∀ q, ¬(q = pos r j) → unitKeys (fun _ => true) j q =
      unitKeys (fun t => decide (t ≠ r)) j q := by
    intro q hq
    obtain ⟨t, j', rfl⟩ := pos_surjective q
    by_cases hj : j' = j
    · subst hj
      have : t ≠ r := fun e => hq (by rw [e])
      simp [unitKeys, this]
    · simp [unitKeys, hj]
  have hall := agree_all D (fun q => q = pos r j) k _ _ hz
    (fun i hi ⟨q, b, hq, h⟩ => by subst hq; exact absurd h (hno' i hi b)) (fun h => absurd h (lt_irrefl _))
  have hag := out_agree D hW (pos 0 j) (min_not_triv j) _ _ hall
  rw [(sort2_unitKeys _ j).1, (sort2_unitKeys _ j).1] at hag
  fin_cases r <;> simp at hag

theorem pairReaders_two {m k : ℕ} {S : Finset (BF (2 * m))} {g : ℕ → BF (2 * m)}
    {op : ℕ → Bool → Bool → Bool} {U V : ℕ → BF (2 * m)} (D : Der S k g op U V)
    (hW : ∀ p, IsWire S (fun z => sort2 m z p)) (j : Fin m) :
    ∃ i₁ i₂, i₁ ≠ i₂ ∧ i₁ < k ∧ i₂ < k ∧ PairReader j U V i₁ ∧ PairReader j U V i₂ := by
  obtain ⟨G, hGk, b0, hG0⟩ := reader_exists D hW j 0
  have hGr : PairReader j U V G := ⟨0, b0, hG0⟩
  by_contra hne
  have hall : ∀ i < k, PairReader j U V i → i = G := by
    intro i hi hr; by_contra h; exact hne ⟨i, G, h, hi, hGk, hr, hGr⟩
  let A : Fin (2 * m) → Prop := fun q => q = pos 0 j ∨ q = pos 1 j
  have hread : ∀ i < k, (∃ q b, A q ∧ (U i = (fun x => xor b (x q)) ∨ V i = (fun x => xor b (x q)))) →
      i = G := by
    rintro i hi ⟨q, b, (rfl | rfl), h⟩
    · exact hall i hi ⟨0, b, h⟩
    · exact hall i hi ⟨1, b, h⟩
  have key : ∀ P P' : Fin 2 → Bool, g G (unitKeys P j) = g G (unitKeys P' j) →
      (P 0 && P 1) = (P' 0 && P' 1) ∧ (P 0 || P 1) = (P' 0 || P' 1) := by
    intro P P' hG
    have hall' := agree_all D A G (unitKeys P j) (unitKeys P' j)
      (fun q hq => unit_agree P P' j q hq) hread (fun _ => hG)
    have h1 := out_agree D hW (pos 0 j) (min_not_triv j) _ _ hall'
    have h2 := out_agree D hW (pos 1 j) (max_not_triv j) _ _ hall'
    rw [(sort2_unitKeys _ j).1, (sort2_unitKeys _ j).1] at h1
    rw [(sort2_unitKeys _ j).2, (sort2_unitKeys _ j).2] at h2
    exact ⟨h1, h2⟩
  let P00 : Fin 2 → Bool := fun _ => false
  let P01 : Fin 2 → Bool := fun t => decide (t = 1)
  let P11 : Fin 2 → Bool := fun _ => true
  by_cases h1 : g G (unitKeys P00 j) = g G (unitKeys P01 j)
  · have := (key _ _ h1).2; simp [P00, P01] at this
  by_cases h2 : g G (unitKeys P01 j) = g G (unitKeys P11 j)
  · have := (key _ _ h2).1; simp [P01, P11] at this
  have h3 : g G (unitKeys P00 j) = g G (unitKeys P11 j) := by
    revert h1 h2
    cases g G (unitKeys P00 j) <;> cases g G (unitKeys P01 j) <;> cases g G (unitKeys P11 j) <;> simp
  have := (key _ _ h3).1; simp [P00, P11] at this

/-! ### Local degeneracy -/

theorem localDegen_of_reader {w : ℕ} (j : Fin (w + 2)) (g U V : ℕ → BF (2 * (w + 2))) (i : ℕ)
    (h : PairReader j U V i) : LocalDegen j g U V i := Or.inl h

/-- Two `LocalDegen` gates at every pair `j`. -/
theorem localDegen_two {w k : ℕ} {S : Finset (BF (2 * (w + 2)))} {g : ℕ → BF (2 * (w + 2))}
    {op : ℕ → Bool → Bool → Bool} {U V : ℕ → BF (2 * (w + 2))} (D : Der S k g op U V)
    (hW : ∀ p, IsWire S (fun z => sort2 (w + 2) z p)) (j : Fin (w + 2)) :
    ∃ I : Finset ℕ, 2 ≤ I.card ∧ ∀ i ∈ I, i < k ∧ LocalDegen j g U V i := by
  obtain ⟨i₁, i₂, hne, h1, h2, r1, r2⟩ := pairReaders_two D hW j
  refine ⟨{i₁, i₂}, by rw [Finset.card_pair hne], ?_⟩
  intro i hi
  rcases Finset.mem_insert.1 hi with rfl | hi
  · exact ⟨h1, Or.inl r1⟩
  · rw [Finset.mem_singleton] at hi; subst hi; exact ⟨h2, Or.inl r2⟩

/-- Number of `LocalDegen` gates at the pair `j`. -/
noncomputable def LDcount {w : ℕ} (j : Fin (w + 2)) (k : ℕ) (g U V : ℕ → BF (2 * (w + 2))) : ℕ :=
  ((Finset.range k).filter (fun i => LocalDegen j g U V i)).card

theorem LDcount_ge_two {w k : ℕ} {S : Finset (BF (2 * (w + 2)))} {g : ℕ → BF (2 * (w + 2))}
    {op : ℕ → Bool → Bool → Bool} {U V : ℕ → BF (2 * (w + 2))} (D : Der S k g op U V)
    (hW : ∀ p, IsWire S (fun z => sort2 (w + 2) z p)) (j : Fin (w + 2)) :
    2 ≤ LDcount j k g U V := by
  obtain ⟨I, hI, hI'⟩ := localDegen_two D hW j
  refine hI.trans (Finset.card_le_card ?_)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range]
  exact hI' i hi

theorem LDcount_ge_of_subset {w k : ℕ} (j : Fin (w + 2)) (g U V : ℕ → BF (2 * (w + 2))) (n : ℕ)
    (h : ∃ I : Finset ℕ, n ≤ I.card ∧ ∀ i ∈ I, i < k ∧ LocalDegen j g U V i) :
    n ≤ LDcount j k g U V := by
  obtain ⟨I, hI, hI'⟩ := h
  refine hI.trans (Finset.card_le_card ?_)
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range]
  exact hI' i hi

/-- `Σ_j #LocalDegen_j ≥ 2 (w + 2)` for any single derivation. -/
theorem sum_LD_ge_two {w k : ℕ} {S : Finset (BF (2 * (w + 2)))} {g : ℕ → BF (2 * (w + 2))}
    {op : ℕ → Bool → Bool → Bool} {U V : ℕ → BF (2 * (w + 2))} (D : Der S k g op U V)
    (hW : ∀ p, IsWire S (fun z => sort2 (w + 2) z p)) :
    2 * (w + 2) ≤ ∑ j : Fin (w + 2), LDcount j k g U V := by
  calc 2 * (w + 2) = ∑ _j : Fin (w + 2), 2 := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun j _ => LDcount_ge_two D hW j

/-! ### SumSix and averaging -/

/-- **OPEN (SumSix); false at width 2 (`astraTwo_sum`, AstraSum.lean); REFUTED at table level: `SortVsCheck.CircTest.astraAllPairs_tables` (AstraAllPairs.lean) is a 74-gate width-3 sorter with local count 5 at every pair and both constants. A formal `¬` needs the gate-list ↔ `Theta.Der` bridge (CircTestBridge.lean, steps (b), (c)); not yet proved.** For a derivation of the family and one of its dual, the sum over pairs of the
better of the two local-degeneracy counts is at least `6 (w + 2)`. -/
def SumSix : Prop :=
  ∀ w : ℕ, 1 ≤ w → ∀ S : Finset (BF (2 * (w + 2))), SL S →
    (∀ p, IsWire S (fun z => sort2 (w + 2) z p)) →
    ∀ (k : ℕ) (g : ℕ → BF (2 * (w + 2))) (op : ℕ → Bool → Bool → Bool) (U V : ℕ → BF (2 * (w + 2))),
      Der S k g op U V →
    ∀ (k' : ℕ) (g' : ℕ → BF (2 * (w + 2))) (op' : ℕ → Bool → Bool → Bool)
      (U' V' : ℕ → BF (2 * (w + 2))), Der (S.image dual) k' g' op' U' V' →
      6 * (w + 2) ≤ ∑ j : Fin (w + 2), max (LDcount j k g U V) (LDcount j k' g' U' V')

theorem sumSix_imp_degSix (H : SumSix) : DegSix := by
  intro w hw S hS hW k g op U V D k' g' op' U' V' D'
  have hs := H w hw S hS hW k g op U V D k' g' op' U' V' D'
  have hne : (Finset.univ : Finset (Fin (w + 2))).Nonempty := ⟨0, Finset.mem_univ _⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le hne
    (f := fun _ => 6) (g := fun j => max (LDcount j k g U V) (LDcount j k' g' U' V'))
    (by simpa [mul_comm] using hs)
  refine ⟨j, ?_⟩
  rcases le_max_iff.1 hj with h | h
  · left
    refine ⟨(Finset.range k).filter (fun i => LocalDegen j g U V i), h, ?_⟩
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    exact hi
  · right
    refine ⟨(Finset.range k').filter (fun i => LocalDegen j g' U' V' i), h, ?_⟩
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    exact hi

/-- Averaging form of the weaker per-pair guarantee: two at every pair. -/
theorem two_sum {w : ℕ} (k : ℕ) (g : ℕ → BF (2 * (w + 2))) {S : Finset (BF (2 * (w + 2)))}
    {op : ℕ → Bool → Bool → Bool} {U V : ℕ → BF (2 * (w + 2))} (D : Der S k g op U V)
    (hW : ∀ p, IsWire S (fun z => sort2 (w + 2) z p)) (k' : ℕ) (g' : ℕ → BF (2 * (w + 2)))
    {S' : Finset (BF (2 * (w + 2)))} {op' : ℕ → Bool → Bool → Bool} {U' V' : ℕ → BF (2 * (w + 2))}
    (D' : Der S' k' g' op' U' V') (hW' : ∀ p, IsWire S' (fun z => sort2 (w + 2) z p)) :
    2 * (w + 2) ≤ ∑ j : Fin (w + 2), max (LDcount j k g U V) (LDcount j k' g' U' V') := by
  calc 2 * (w + 2) ≤ ∑ j : Fin (w + 2), LDcount j k g U V := sum_LD_ge_two D hW
    _ ≤ _ := Finset.sum_le_sum fun j _ => le_max_left _ _

/-! ### Stretch: three per non-top pair unless xor-masked -/

/-- `X` is `±a_j` or `±b_j`. -/
def PairLit {m : ℕ} (j : Fin m) (X : BF (2 * m)) : Prop :=
  ∃ (r : Fin 2) (b : Bool), X = fun z => xor b (z (pos r j))

/-- Every pair-`j` reader has exactly one pair-`j` literal input, of xor/xnor type, and no gate depends
only on `(a_j, b_j)`. -/
def XorMasked {w : ℕ} (j : Fin (w + 2)) (k : ℕ) (g : ℕ → BF (2 * (w + 2)))
    (op : ℕ → Bool → Bool → Bool) (U V : ℕ → BF (2 * (w + 2))) : Prop :=
  (∀ i < k, PairReader j U V i →
    (op i = xor ∨ op i = fun a b => !xor a b) ∧
    ((PairLit j (U i) ∧ ¬PairLit j (V i)) ∨ (PairLit j (V i) ∧ ¬PairLit j (U i)))) ∧
  ∀ i < k, ¬∃ f : Bool → Bool → Bool, g i = fun z => f (z (pos 0 j)) (z (pos 1 j))

/-- **OPEN (PairThreeUnlessMasked).** For a non-top pair that is not xor-masked, some derivation
(of the family or of its dual) has three `LocalDegen` gates at `j`. -/
def PairThreeUnlessMasked : Prop :=
  ∀ w : ℕ, 1 ≤ w → ∀ S : Finset (BF (2 * (w + 2))), SL S →
    (∀ p, IsWire S (fun z => sort2 (w + 2) z p)) →
    ∀ (k : ℕ) (g : ℕ → BF (2 * (w + 2))) (op : ℕ → Bool → Bool → Bool) (U V : ℕ → BF (2 * (w + 2))),
      Der S k g op U V →
    ∀ (k' : ℕ) (g' : ℕ → BF (2 * (w + 2))) (op' : ℕ → Bool → Bool → Bool)
      (U' V' : ℕ → BF (2 * (w + 2))), Der (S.image dual) k' g' op' U' V' →
    ∀ j : Fin (w + 2), j ≠ 0 → ¬(XorMasked j k g op U V ∧ XorMasked j k' g' op' U' V') →
      3 ≤ max (LDcount j k g U V) (LDcount j k' g' U' V')

end SortVsCheck

#print axioms SortVsCheck.pairReaders_two
#print axioms SortVsCheck.localDegen_two
#print axioms SortVsCheck.sum_LD_ge_two
#print axioms SortVsCheck.sumSix_imp_degSix

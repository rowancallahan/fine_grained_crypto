module

public import SortVsCheck.CoreReuse
public import SortVsCheck.Lift

/-!
# Peeling the bottom bit level

No output bit above the lowest level depends on the bottom input bits.  So the bottom bit of
each key may be replaced by a constant, a literal, or a signed existing wire.  The upper output
bits still sort the width-`w` prefixes (`isSort_upperOut`).

The wire substitution is straight-line when the family splits as `T ∪ R`, where:
- `T` is straight-line and none of its members depends on the bottom bits;
- `R` is straight-line over `T`;
- each substituted wire lies in `T`.

This is `bottomPeel`.  `BottomKill n w k` is the step statement "some such substitution removes
`k` classes"; `widthStep_of_bottomKill` turns it into `WidthStep n k`.
-/

@[expose] public section
namespace SortVsCheck
open scoped Classical

/-- Width `w` input to width `w+1` input. The key prefixes come from `z`, and the bottom bit
of key `i` is `c i z`. -/
def embBot {n w : ℕ} (c : Fin n → BF (n * w)) (z : Fin (n * w) → Bool) :
    Fin (n * (w + 1)) → Bool :=
  ofKeys fun i j => if h : (j : ℕ) < w then z (pos i ⟨j, h⟩) else c i z

@[simp] theorem embBot_cast {n w : ℕ} (c : Fin n → BF (n * w)) (z : Fin (n * w) → Bool)
    (i : Fin n) (j : Fin w) : embBot c z (pos i j.castSucc) = z (pos i j) := by
  simp [embBot]

@[simp] theorem embBot_last {n w : ℕ} (c : Fin n → BF (n * w)) (z : Fin (n * w) → Bool)
    (i : Fin n) : embBot c z (pos i (Fin.last w)) = c i z := by
  simp [embBot]

/-- The upper output bits, read on the substituted input. -/
def upperOut {n w : ℕ} (F : (Fin (n * (w + 1)) → Bool) → Fin (n * (w + 1)) → Bool)
    (c : Fin n → BF (n * w)) (z : Fin (n * w) → Bool) : Fin (n * w) → Bool :=
  ofKeys fun i j => F (embBot c z) (pos i j.castSucc)

theorem val_prefix {w : ℕ} (b : Fin (w + 1) → Bool) :
    val (fun j : Fin w => b j.castSucc) = val b / 2 := by
  show _ = (2 * val (fun j : Fin w => b j.castSucc) + (b (Fin.last w)).toNat) / 2
  cases b (Fin.last w) <;> simp; omega

/-- The upper outputs of a sorter sort the prefixes, for every bottom substitution. -/
theorem isSort_upperOut {n w : ℕ} {F : (Fin (n * (w + 1)) → Bool) → Fin (n * (w + 1)) → Bool}
    (hF : IsSort (n := n) (w := w + 1) F) (c : Fin n → BF (n * w)) :
    IsSort (n := n) (w := w) (upperOut F c) := by
  intro z
  obtain ⟨⟨π, hπ⟩, hs⟩ := hF (embBot c z)
  have hk : ∀ i, key (upperOut F c z) i = fun j => key (F (embBot c z)) i j.castSucc := by
    intro i; funext j; simp [upperOut, key]
  refine ⟨⟨π, fun i => ?_⟩, fun i j hij => ?_⟩
  · rw [hk, hπ]; funext j; simp [key]
  · rw [hk, hk, val_prefix, val_prefix]
    exact Nat.div_le_div_right (hs i j hij)

/-- No upper output of a sorter is a bottom literal. -/
theorem upper_ne_bottom {n w : ℕ} {F : (Fin (n * (w + 1)) → Bool) → Fin (n * (w + 1)) → Bool}
    (hF : IsSort (n := n) (w := w + 1) F) (i i' : Fin n) (j : Fin w)
    (h : (fun y => F y (pos i j.castSucc)) = fun y => y (pos i' (Fin.last w))) : False := by
  let y0 : Fin (n * (w + 1)) → Bool := fun p => decide (p = pos i' (Fin.last w))
  obtain ⟨⟨π, hπ⟩, -⟩ := hF y0
  have h1 : F y0 (pos i j.castSucc) = true := by
    have := congrFun h y0; simp [y0] at this; exact this
  have h2 : F y0 (pos i j.castSucc) = false := by
    have := congrFun (hπ i) j.castSucc
    simp only [key] at this
    rw [this]
    simp only [y0, decide_eq_false_iff_not]
    intro e
    have := (pos_injective e).2
    exact absurd this (Fin.castSucc_ne_last j)
  rw [h1] at h2; exact absurd h2 (by decide)

/-- Lift a derivation over `B` through a map whose coordinates are signed wires over `B'`. -/
theorem slo_image {n m : ℕ} (e : (Fin n → Bool) → (Fin m → Bool)) {B R : Finset (BF m)}
    {B' : Finset (BF n)} (hB : ∀ f ∈ B, precomp e f ∈ B')
    (he : ∀ q, ∃ u b, (Atom u ∨ u ∈ B') ∧ (fun z => e z q) = fun z => xor b (u z))
    (hR : SLo B R) : SLo B' (R.image (precomp e)) := by
  induction hR with
  | empty => simpa using (SLo.empty : SLo B' ∅)
  | @step R op u v _ hu hv ih =>
    have lift : ∀ y, (Atom y ∨ y ∈ B ∨ y ∈ R) → ∃ y' b,
        (Atom y' ∨ y' ∈ B' ∨ y' ∈ R.image (precomp e)) ∧
        precomp e y = fun z => xor b (y' z) := by
      rintro y ((⟨d, rfl⟩ | ⟨q, rfl⟩) | h | h)
      · exact ⟨fun _ => d, false, Or.inl (Or.inl ⟨d, rfl⟩), by funext z; simp [precomp]⟩
      · obtain ⟨u', b, hu', heq⟩ := he q
        refine ⟨u', b, ?_, ?_⟩
        · rcases hu' with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · funext z; exact congrFun heq z
      · exact ⟨precomp e y, false, Or.inr (Or.inl (hB y h)), by funext z; simp⟩
      · exact ⟨precomp e y, false, Or.inr (Or.inr (Finset.mem_image_of_mem _ h)),
          by funext z; simp⟩
    obtain ⟨u', b, hu', eu⟩ := lift u hu
    obtain ⟨v', b', hv', ev⟩ := lift v hv
    have himg : (insert (fun x => op (u x) (v x)) R).image (precomp e) =
        insert (fun z => (fun a c => op (xor b a) (xor b' c)) (u' z) (v' z))
          (R.image (precomp e)) := by
      rw [Finset.image_insert]
      congr 1
      funext z
      have h1 := congrFun eu z
      have h2 := congrFun ev z
      simp only [precomp] at h1 h2 ⊢
      rw [h1, h2]
    rw [himg]
    exact SLo.step (fun a c => op (xor b a) (xor b' c)) u' v' ih hu' hv'

theorem atom_embBot_false {n w : ℕ} (q : Fin (n * (w + 1))) :
    Atom (fun z => embBot (n := n) (w := w) (fun _ _ => false) z q) := by
  obtain ⟨i, j, rfl⟩ := pos_surjective q
  by_cases h : (j : ℕ) < w
  · exact Or.inr ⟨pos i ⟨j, h⟩, by funext z; simp [embBot, h]⟩
  · exact Or.inl ⟨false, by funext z; simp [embBot, h]⟩

/-- **Bottom peel.**  Substitute the bottom bits by signed wires of a bottom-independent
straight-line part `T`.  The image is a straight-line family carrying a sorter of width `w`. -/
theorem bottomPeel {n w k : ℕ} {F : (Fin (n * (w + 1)) → Bool) → Fin (n * (w + 1)) → Bool}
    (hF : IsSort (n := n) (w := w + 1) F) {T R : Finset (BF (n * (w + 1)))}
    (hT : SL T) (hR : SLo T R) (c : Fin n → BF (n * w))
    (hind : ∀ f ∈ T, ∀ z, f (embBot c z) = f (embBot (fun _ _ => false) z))
    (hc : ∀ i, ∃ u b, (Atom u ∨ u ∈ T.image (precomp (embBot c))) ∧ c i = fun z => xor b (u z))
    (hW : ∀ p, IsWire (T ∪ R) (fun z => F z p))
    (hN : N ((T ∪ R).image (precomp (embBot c))) + k ≤ N (T ∪ R)) :
    ∃ (S' : Finset (BF (n * w))) (G : (Fin (n * w) → Bool) → Fin (n * w) → Bool),
      IsSort (n := n) (w := w) G ∧ SL S' ∧ (∀ p, IsWire S' (fun z => G z p)) ∧
        N S' + k ≤ N (T ∪ R) := by
  set e := embBot c with he_def
  set T0 := T.image (precomp e)
  have hT0eq : T0 = T.image (precomp (embBot (n := n) (w := w) (fun _ _ => false))) := by
    apply Finset.image_congr
    intro f hf
    funext z
    exact hind f hf z
  have hT0 : SL T0 := by
    rw [hT0eq]; exact sl_cmp _ atom_embBot_false hT
  have hcoord : ∀ q, ∃ u b, (Atom u ∨ u ∈ T0) ∧ (fun z => e z q) = fun z => xor b (u z) := by
    intro q
    obtain ⟨i, j, rfl⟩ := pos_surjective q
    by_cases h : (j : ℕ) < w
    · exact ⟨fun z => z (pos i ⟨j, h⟩), false, Or.inl (Or.inr ⟨_, rfl⟩),
        by funext z; simp [e, embBot, h]⟩
    · obtain ⟨u, b, hu, hcu⟩ := hc i
      refine ⟨u, b, hu, ?_⟩
      funext z
      have : e z (pos i j) = c i z := by simp [e, embBot, h]
      rw [this, hcu]
  have hR0 : SLo T0 (R.image (precomp e)) :=
    slo_image e (fun f hf => Finset.mem_image_of_mem _ hf) hcoord hR
  have hS0 : SL (T0 ∪ R.image (precomp e)) := sl_union_of_slo hT0 subset_rfl hR0
  have himg : (T ∪ R).image (precomp e) = T0 ∪ R.image (precomp e) := Finset.image_union _ _
  refine ⟨T0 ∪ R.image (precomp e), upperOut F c, isSort_upperOut hF c, hS0, ?_, ?_⟩
  · intro p
    obtain ⟨i, j, rfl⟩ := pos_surjective p
    have hG : (fun z => upperOut F c z (pos i j)) = precomp e (fun y => F y (pos i j.castSucc)) := by
      funext z; simp [upperOut, precomp, e]
    rw [hG]
    rcases hW (pos i j.castSucc) with (⟨d, hd⟩ | ⟨q, hq⟩) | hm
    · exact Or.inl (Or.inl ⟨d, by rw [hd]; rfl⟩)
    · obtain ⟨i', j', rfl⟩ := pos_surjective q
      by_cases h : (j' : ℕ) < w
      · refine Or.inl (Or.inr ⟨pos i' ⟨j', h⟩, ?_⟩)
        rw [hq]; funext z; simp [precomp, e, embBot, h]
      · exfalso
        have hj : j' = Fin.last w := Fin.ext (by simp; omega)
        subst hj
        exact upper_ne_bottom hF i i' j hq
    · exact Or.inr (himg ▸ Finset.mem_image_of_mem _ hm)
  · rw [← himg]; exact hN

/-- The bottom step: every sorter family of width `w+1` admits a valid bottom substitution
removing at least `k` classes. -/
def BottomKill (n w k : ℕ) : Prop :=
  ∀ (S : Finset (BF (n * (w + 1)))) (F : (Fin (n * (w + 1)) → Bool) → Fin (n * (w + 1)) → Bool),
    IsSort F → SL S → (∀ p, IsWire S (fun z => F z p)) →
    ∃ (T R : Finset (BF (n * (w + 1)))) (c : Fin n → BF (n * w)),
      T ∪ R = S ∧ SL T ∧ SLo T R ∧
      (∀ f ∈ T, ∀ z, f (embBot c z) = f (embBot (fun _ _ => false) z)) ∧
      (∀ i, ∃ u b, (Atom u ∨ u ∈ T.image (precomp (embBot c))) ∧ c i = fun z => xor b (u z)) ∧
      N (S.image (precomp (embBot c))) + k ≤ N S

theorem sortFamBound_succ_of_bottomKill {n w k B : ℕ} (h : BottomKill n w k)
    (hB : SortFamBound n w B) : SortFamBound n (w + 1) (B + k) := by
  intro S F hF hS hW
  obtain ⟨T, R, c, rfl, hT, hR, hind, hc, hN⟩ := h S F hF hS hW
  obtain ⟨S', G, hG, hS', hW', hN'⟩ := bottomPeel hF hT hR c hind hc hW hN
  have := hB S' G hG hS' hW'
  omega

theorem widthStep_of_bottomKill {n k : ℕ} (h : ∀ w, 1 ≤ w → BottomKill n w k) :
    WidthStep n k := fun w _ hw hB => sortFamBound_succ_of_bottomKill (h w hw) hB

/-- If every width admits an 8-class bottom peel, three keys cost `8w - 2` from width 1. -/
theorem sortFamBound_three_of_bottomKill (h : ∀ w, 1 ≤ w → BottomKill 3 w 8) {w : ℕ}
    (hw : 1 ≤ w) : SortFamBound 3 w (8 * w - 2) := by
  have := sortFamBound_add (widthStep_of_bottomKill h) (w := 1) (B := 2 * 3 * 1 + 3 - 3)
    le_rfl (sortFamBound_general (by omega) 1 le_rfl) (w - 1)
  rw [show 1 + (w - 1) = w by omega] at this
  rwa [show 2 * 3 * 1 + 3 - 3 + (w - 1) * 8 = 8 * w - 2 by omega] at this

end SortVsCheck

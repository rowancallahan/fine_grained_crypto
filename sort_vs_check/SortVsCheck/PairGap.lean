module

public import SortVsCheck.AstraPairResynthesis
public import SortVsCheck.AstraPairFinish

/-!
# The pair gap: what is left of `4w - 3` for one comparison

`PureAt n` : every straight-line family with a wire computing a pure pair chain of weight `n`
(`Ch 4 f n 0`, the carry-in comparator of `n / 4` bit pairs) has at least `n` classes.

Proved here (no `sorry`, no axiom, no `native_decide`):
* `PureAt 0`, `PureAt 4` (one pair, majority), `PureAt 8` (two pairs, nested majority:
  `canonicalTwoPair_lower`), and `PureAt n` forces `4 ∣ n`.
* A single level on top of a pure chain costs exactly one class (`ch_four_of_pureLE`), so
  `PureAt (4 * w')` gives `4 (w' + 1) - 3 ≤ size` for one comparison of width `w' + 1`
  (`cmpLowerAt_four_of_pureAt`). The first width not covered is `w' + 1 = 4` (`PureAt 12`).
* `PureChainFour` (all `n`) gives `CmpLowerOpen (4w - 3)` and `TwoKeyCheckerTarget w` for all `w`;
  it follows from `PairResynthesisOpen`, and it follows from `PureChainFromTwelve`.

The single open step: `PureChainFromTwelve` (three or more pairs).
-/

@[expose] public section
namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

/-- Pure chains do not depend on the level weight: a pure `ω`-chain of weight `n` is `k` pair
levels, and the same levels form a pure `ω'`-chain of weight `ω' * k`. -/
theorem Ch.reweight_pure {ω ω' m : ℕ} {f : BF m} {n s : ℕ} (h : Ch ω f n s) (hs : s = 0) :
    ∃ k, n = ω * k ∧ Ch ω' f (ω' * k) 0 := by
  induction h with
  | triv ht => exact ⟨0, by simp, Ch.triv ht⟩
  | single _ _ _ _ => omega
  | @pair a b pa pb R n s hab hC hIa hIb h' ih =>
    obtain ⟨k, hk, h2⟩ := ih hs
    refine ⟨k + 1, by rw [hk]; ring, ?_⟩
    have e : ω' * (k + 1) = ω' * k + ω' := by ring
    rw [e]
    exact Ch.pair hab hC hIa hIb h2

/-- Pure chains of weight `n` have `n` classes. -/
def PureAt (n : ℕ) : Prop :=
  ∀ (m : ℕ) (f : BF m), Ch 4 f n 0 → ∀ S : Finset (BF m), SL S → IsWire S f → n ≤ N S

/-- All pure chains of weight `n` have `n` classes (all `n`). -/
def PureChainFour : Prop := ∀ n, PureAt n

/-- **THE OPEN STEP.** Pure chains with at least three pairs have `n` classes. -/
def PureChainFromTwelve : Prop := ∀ n, 12 ≤ n → PureAt n

theorem pureAt_zero : PureAt 0 := fun _ _ _ _ _ _ => Nat.zero_le _

theorem pureAt_four : PureAt 4 := fun _ _ h _ hS hW => ch_one_pair_four h hS hW

theorem pureAt_eight : PureAt 8 := by
  intro m f h S hS hW
  obtain ⟨k, hk, h3⟩ := Ch.reweight_pure (ω' := 3) h rfl
  have hk2 : k = 2 := by omega
  subst hk2
  exact ch_two_pair_lower_of_canonical canonicalTwoPair_lower h3 hS hW

theorem PureAt.dvd {n : ℕ} (m : ℕ) (f : BF m) (h : Ch 4 f n 0) : 4 ∣ n := by
  obtain ⟨k, hk, _⟩ := Ch.reweight_pure (ω' := 4) h rfl
  exact ⟨k, hk⟩

/-- Only the three-or-more-pair case is missing. -/
theorem pureChainFour_of_fromTwelve (H : PureChainFromTwelve) : PureChainFour := by
  intro n
  by_cases h12 : 12 ≤ n
  · exact H n h12
  intro m f h S hS hW
  obtain ⟨k, hk⟩ := PureAt.dvd m f h
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl | rfl
  · subst hk; exact pureAt_zero m f h S hS hW
  · subst hk; exact pureAt_four m f h S hS hW
  · subst hk; exact pureAt_eight m f h S hS hW

/-- `Ch.remove_single` with the exact bookkeeping `s' + 1 = s`. -/
theorem Ch.remove_single_exact {ω : ℕ} (hω : 1 ≤ ω) {m : ℕ} {f : BF m} {n s : ℕ}
    (h : Ch ω f n s) (hs : 1 ≤ s) :
    ∃ x c n' s', ¬IndepOf x f ∧ Ch ω (fixv x c f) n' s' ∧ n' + 1 = n ∧ s' + 1 = s ∧
      ¬Cst (fixv x c f) := by
  induction h with
  | triv _ => omega
  | @single y b d R n s hC hI h' ih =>
    refine ⟨y, xor b d, n, s, sgl_dep_self hC hI b d, ?_, rfl, rfl, ?_⟩
    · rw [sgl_fix_self hI]; exact h'
    · rw [sgl_fix_self hI]; exact hC
  | @pair a b pa pb R n s hab hC hIa hIb h' ih =>
    obtain ⟨x, c, n', s', hdep, h1, hn, hs', hnc⟩ := ih hs
    have hxa : x ≠ a := fun e => hdep (e ▸ hIa)
    have hxb : x ≠ b := fun e => hdep (e ▸ hIb)
    have hh : Ch ω (fixv x c (prl a b pa pb R)) (n' + ω) s' := by
      rw [prl_fix_other hxa hxb]
      exact Ch.pair hab hnc (indep_fixv (Ne.symm hxa) c hIa) (indep_fixv (Ne.symm hxb) c hIb) h1
    refine ⟨x, c, n' + ω, s', prl_dep_other hab hxa hxb hIa hIb pa pb hdep, hh, by omega, hs', ?_⟩
    exact fun hc => hh.not_triv (by omega) (by omega) (Or.inl hc)

/-- Pure bounds up to weight `B` give the full chain bound for every chain whose pure part has
weight at most `B` (each single level costs one class). -/
theorem ch_four_of_pureLE {B : ℕ} (hP : ∀ n, n ≤ B → PureAt n) {m : ℕ} :
    ∀ (k : ℕ) (S : Finset (BF m)), N S ≤ k → SL S →
      ∀ (f : BF m) (n s : ℕ), Ch 4 f n s → n ≤ B + s → IsWire S f → n ≤ N S := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro S hk hS f n s h hB hW
  by_cases hn : n = 0
  · omega
  have hfT : ¬Triv f := h.not_triv (by norm_num) (by omega)
  have hf : f ∈ S := hW.resolve_left fun ha => hfT (atom_triv ha)
  by_cases hs : 1 ≤ s
  · obtain ⟨x, c, n', s', hdep, h1, hn', hs', _⟩ := h.remove_single_exact (by norm_num) hs
    have hkill := kill_one hS x c ⟨f, hf, hfT, hdep⟩
    have := ih (N (S.image (precomp (upd x c)))) (by omega) _ le_rfl
      (sl_cmp _ (upd_atom x c) hS) _ _ _ h1 (by omega) (isWire_cmp _ (upd_atom x c) hW)
    omega
  · have hs0 : s = 0 := by omega
    subst hs0
    exact hP n (by omega) m f h S hS hW

/-- `PureChainFour` gives the weight-four chain bound. -/
theorem ch_four_of_pureChain (H : PureChainFour) {m : ℕ} (S : Finset (BF m)) (hS : SL S)
    (f : BF m) (n s : ℕ) (h : Ch 4 f n s) (hW : IsWire S f) : n ≤ N S :=
  ch_four_of_pureLE (B := n) (fun n' _ => H n') _ S le_rfl hS f n s h (by omega) hW

/-- One comparison of width `w' + 1`: the pure bound at weight `4 w'` gives `4 (w'+1) - 3`. -/
theorem cmpLowerAt_four_of_pureAt {w' : ℕ} (hP : ∀ n, n ≤ 4 * w' → PureAt n)
    (C : Circuit (fullSignature 2 Bool) (2 * (w' + 1)) 1) (hC : ComputesLE (w' + 1) C) :
    4 * (w' + 1) - 3 ≤ C.size := by
  have hSL := sl_gateSet C.program B2 (fanInAtMost_two_full C.program)
  have hW : IsWire (gateSet C.program B2) (LE (w' + 1)) := by
    have e : (LE (w' + 1)) = C.program.wireFunction B2 (C.outputs 0) := by
      funext z; exact (hC z).symm
    rw [e]; exact isWire_wireFunction _ _ _
  have h1 := ch_four_of_pureLE hP _ _ le_rfl hSL _ _ _ (ch_LE_four w') (by omega) hW
  have hc : (gateSet C.program B2).card ≤ C.size := by
    simpa [gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C.size)))
      (f := fun j => C.program.gateFunction B2 j))
  have := (N_le_card (gateSet C.program B2)).trans hc
  omega

/-- Widths `1`, `2`, `3` need no hypothesis beyond the proved `PureAt 0, 4, 8`. -/
theorem pureAt_le_eight : ∀ n, n ≤ 8 → PureAt n := by
  intro n hn m f h S hS hW
  obtain ⟨k, hk⟩ := PureAt.dvd m f h
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl | rfl
  · subst hk; exact pureAt_zero m f h S hS hW
  · subst hk; exact pureAt_four m f h S hS hW
  · subst hk; exact pureAt_eight m f h S hS hW

theorem cmpLowerAt_four_three (C : Circuit (fullSignature 2 Bool) (2 * 3) 1)
    (hC : ComputesLE 3 C) : 4 * 3 - 3 ≤ C.size :=
  cmpLowerAt_four_of_pureAt (w' := 2) (fun n hn => pureAt_le_eight n (by omega)) C hC

/-- The first open width is four: `PureAt 12` gives `13` gates for `[a ≤ b]` on four-bit keys. -/
theorem cmpLowerAt_four_four_of_twelve (H : PureAt 12)
    (C : Circuit (fullSignature 2 Bool) (2 * 4) 1) (hC : ComputesLE 4 C) :
    4 * 4 - 3 ≤ C.size := by
  refine cmpLowerAt_four_of_pureAt (w' := 3) (fun n hn => ?_) C hC
  by_cases h : n ≤ 8
  · exact pureAt_le_eight n h
  · have hd : ∀ m (f : BF m), Ch 4 f n 0 → n = 12 := by
      intro m f h4
      obtain ⟨k, hk⟩ := PureAt.dvd m f h4
      omega
    intro m f h4 S hS hW
    have := hd m f h4
    subst this
    exact H m f h4 S hS hW

/-- `PureChainFour` gives one comparison `4w - 3` for every width. -/
theorem cmpLowerOpen_four_of_pureChain (H : PureChainFour) :
    CmpLowerOpen (fun w => 4 * w - 3) := by
  intro w C hC
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  exact cmpLowerAt_four_of_pureAt (fun n _ => H n) C hC

theorem cmpLowerOpen_four_of_fromTwelve (H : PureChainFromTwelve) :
    CmpLowerOpen (fun w => 4 * w - 3) :=
  cmpLowerOpen_four_of_pureChain (pureChainFour_of_fromTwelve H)

theorem twoKeyCheckerTarget_of_fromTwelve (H : PureChainFromTwelve) :
    ∀ w, TwoKeyCheckerTarget w :=
  cmpLowerOpen_four_iff.1 (cmpLowerOpen_four_of_fromTwelve H)

/-- The earlier resynthesis hypothesis is at least as strong as `PureChainFour`. -/
theorem pureChainFour_of_pairResynthesis (H : PairResynthesisOpen) : PureChainFour :=
  fun n => by
    intro m f h S hS hW
    exact ch_lower_four_of_pairResynthesis H _ _ le_rfl hS _ _ _ h hW

end SortVsCheck

#print axioms SortVsCheck.pureAt_eight
#print axioms SortVsCheck.pureChainFour_of_fromTwelve
#print axioms SortVsCheck.cmpLowerAt_four_three
#print axioms SortVsCheck.cmpLowerAt_four_four_of_twelve
#print axioms SortVsCheck.cmpLowerOpen_four_of_fromTwelve
#print axioms SortVsCheck.twoKeyCheckerTarget_of_fromTwelve
#print axioms SortVsCheck.pureChainFour_of_pairResynthesis

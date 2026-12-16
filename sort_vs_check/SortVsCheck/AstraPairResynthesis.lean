module

public import SortVsCheck.CmpB2Slope3

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

/-- Conditional pair step for a minimum family. The residual may be
resynthesized from scratch, with no requirement that the restricted original
family itself lose four classes. Minimality is for the fixed input arity
and function. -/
def PairResynthesisOpen : Prop :=
  ∀ (m : ℕ) (f : BF m) (n : ℕ), Ch 4 f n 0 → 1 ≤ n →
    ∀ S : Finset (BF m), SL S → IsWire S f →
      (∀ T : Finset (BF m), SL T → IsWire T f → N S ≤ N T) →
      ∃ (a b : Fin m) (α β : Bool) (n' : ℕ) (T : Finset (BF m)), a ≠ b ∧
        Ch 4 (fixv b β (fixv a α f)) n' 0 ∧ n' + 4 = n ∧ SL T ∧
        IsWire T (fixv b β (fixv a α f)) ∧ N T + 4 ≤ N S

/-- A minimum family has no nontrivial wire depending on an input ignored
by the output. Fixing that input would preserve the output and lower cost. -/
theorem minimum_family_indep {m : ℕ} {f : BF m} {S : Finset (BF m)}
    (hS : SL S) (hW : IsWire S f)
    (hmin : ∀ T : Finset (BF m), SL T → IsWire T f → N S ≤ N T)
    {t : Fin m} (ht : IndepOf t f) {g : BF m} (hg : g ∈ S) (hnt : ¬Triv g) :
    IndepOf t g := by
  by_contra hn
  have loss := kill_one hS t false ⟨g,hg,hnt,hn⟩
  have he : precomp (upd t false) f = f := funext (fun z => ht z false)
  have hw := isWire_cmp _ (upd_atom t false) hW
  rw [he] at hw
  have hle := hmin _ (sl_cmp _ (upd_atom t false) hS) hw
  omega

/-- In the pair resynthesis hypothesis it suffices to consider minimum
families whose nontrivial wires use only essential inputs of the output. -/
theorem pairResynthesisOpen_of_support
    (H : ∀ (m : ℕ) (f : BF m) (n : ℕ), Ch 4 f n 0 → 1 ≤ n →
      ∀ S : Finset (BF m), SL S → IsWire S f →
        (∀ T : Finset (BF m), SL T → IsWire T f → N S ≤ N T) →
        (∀ t, IndepOf t f → ∀ g ∈ S, ¬Triv g → IndepOf t g) →
        ∃ (a b : Fin m) (α β : Bool) (n' : ℕ) (T : Finset (BF m)), a ≠ b ∧
          Ch 4 (fixv b β (fixv a α f)) n' 0 ∧ n' + 4 = n ∧ SL T ∧
          IsWire T (fixv b β (fixv a α f)) ∧ N T + 4 ≤ N S) :
    PairResynthesisOpen := by
  intro m f n hf hn S hs hw hmin
  exact H m f n hf hn S hs hw hmin
    (fun _ ht _ hg hnt => minimum_family_indep hs hw hmin ht hg hnt)

/-- The former universal image-loss hypothesis implies the resynthesis
hypothesis by using the restricted family itself. -/
theorem pairResynthesisOpen_of_pairKill (H : PairKillOpen) : PairResynthesisOpen := by
  intro m f n hf hn S hS hW _
  obtain ⟨a, b, α, β, n', hab, hchain, hn', hcost⟩ := H m S hS f n hf hn hW
  exact ⟨a, b, α, β, n', _, hab, hchain, hn',
    sl_cmp _ (upd_atom b β) (sl_cmp _ (upd_atom a α) hS),
    isWire_cmp _ (upd_atom b β) (isWire_cmp _ (upd_atom a α) hW), hcost⟩

/-- The conditional pair resynthesis step and unconditional single removal
give the weight-four chain lower bound. -/
theorem ch_lower_four_of_pairResynthesis (H : PairResynthesisOpen) {m : ℕ} : ∀ (k : ℕ) (S : Finset (BF m)), N S ≤ k →
    SL S → ∀ (f : BF m) (n s : ℕ), Ch 4 f n s → IsWire S f → n ≤ N S := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro S hk hS f n s h hW
  by_cases hn : n = 0
  · omega
  have hfT : ¬Triv f := h.not_triv (by norm_num) (by omega)
  have hf : f ∈ S := hW.resolve_left fun ha => hfT (atom_triv ha)
  by_cases hs : 1 ≤ s
  · obtain ⟨x, c, n', s', hdep, h1, hn', hnc⟩ := h.remove_single (by norm_num) hs
    have hkill := kill_one hS x c ⟨f, hf, hfT, hdep⟩
    have := ih (N (S.image (precomp (upd x c)))) (by omega) _ le_rfl
      (sl_cmp _ (upd_atom x c) hS) _ _ _ h1 (isWire_cmp _ (upd_atom x c) hW)
    omega
  · have hs0 : s = 0 := by omega
    subst hs0
    let P (j : ℕ) := ∃ T : Finset (BF m), SL T ∧ IsWire T f ∧ N T = j
    have hex : ∃ j, P j := ⟨N S, S, hS, hW, rfl⟩
    obtain ⟨T, hT, hTW, hTN⟩ := Nat.find_spec hex
    have hmin (U : Finset (BF m)) (hU : SL U) (hUW : IsWire U f) : N T ≤ N U :=
      hTN ▸ Nat.find_min' hex ⟨U, hU, hUW, rfl⟩
    have htS := hmin S hS hW
    obtain ⟨a, b, α, β, n', U, _, h1, hn', hU, hUW, hcost⟩ :=
      H m f n h (by omega) T hT hTW hmin
    have hlow := ih (N U) (by omega) U le_rfl hU _ _ _ h1 hUW
    omega

/-- Conditional comparator bound from minimum-family pair resynthesis. -/
theorem cmpLowerOpen_four_of_pairResynthesis (H : PairResynthesisOpen) :
    CmpLowerOpen (fun w => 4 * w - 3) := by
  intro w C hC
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
  have hSL := sl_gateSet C.program B2 (fanInAtMost_two_full C.program)
  have hW : IsWire (gateSet C.program B2) (LE (w' + 1)) := by
    have e : (LE (w' + 1)) = C.program.wireFunction B2 (C.outputs 0) := by
      funext z; exact (hC z).symm
    rw [e]; exact isWire_wireFunction _ _ _
  have h1 := ch_lower_four_of_pairResynthesis H _ _ le_rfl hSL _ _ _ (ch_LE_four w') hW
  have hc : (gateSet C.program B2).card ≤ C.size := by
    simpa [gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C.size)))
      (f := fun j => C.program.gateFunction B2 j))
  have := (N_le_card (gateSet C.program B2)).trans hc
  show 4 * (w' + 1) - 3 ≤ C.size
  omega

/-- `PairResynthesisOpen` gives `TwoKeyCheckerTarget` (`4w - 3`) for every `w`. -/
theorem twoKeyCheckerTarget_of_pairResynthesis (H : PairResynthesisOpen) : ∀ w, TwoKeyCheckerTarget w :=
  cmpLowerOpen_four_iff.1 (cmpLowerOpen_four_of_pairResynthesis H)

end SortVsCheck

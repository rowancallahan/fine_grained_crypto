module

public import SortVsCheck.AstraFourFive
public import SortVsCheck.CircTestLoss
public import SortVsCheck.TwoKeyTopSix

/-! Both top restrictions retain at least 210 classes out of at most 215.
The wire conversion follows DeepSixRefute. -/

@[expose] public section
namespace SortVsCheck.CircTest
open SortVsCheck

set_option maxHeartbeats 400000000
set_option maxRecDepth 8192

def ffRep : List Nat :=
  (List.range 215).filter fun i => !([0, 1, 2, 4, 10].contains i)

theorem ff_shape : ffRep.length = 210 ∧ ffRep.Nodup ∧ ffRep.all (· < 215) = true := by
  decide +kernel

theorem ff_wf : WF (2 * 4) astraFourFive := by
  unfold WF
  decide +kernel

theorem ff_reps :
    ffRep.all (resNontriv 8 (evalC 8 astraFourFive) (tieMask 8 0 false)) = true ∧
    pairOK 8 (evalC 8 astraFourFive) (tieMask 8 0 false) ffRep = true := by
  decide +kernel

theorem ff_repsD :
    ffRep.all (resNontriv 8 (evalC 8 (dualGates astraFourFive)) (tieMask 8 0 false)) = true ∧
    pairOK 8 (evalC 8 (dualGates astraFourFive)) (tieMask 8 0 false) ffRep = true := by
  decide +kernel

theorem ff_tabs :
    (evalC 8 astraFourFive)[8 + 0]! = 61755780926568637559237858671300217521743991821674967487710711470887002474632 ∧
    (evalC 8 astraFourFive)[8 + 16]! = 109574459542861084540904527447910113579436810391765701067689044477527132795456 ∧
    (evalC 8 astraFourFive)[8 + 24]! = 115790561856634734713454440757985518610088973789739340429721452884703402262528 ∧
    (evalC 8 astraFourFive)[8 + 213]! = 115792089237316195418144622842502320034059551895023619194894076739803513094144 ∧
    (evalC 8 astraFourFive)[8 + 1]! = 108072616621495115728666252674775380663051985687931193103493745074052254330606 ∧
    (evalC 8 astraFourFive)[8 + 17]! = 114747866688460562990591196313484817084348300665680335560822969952085302377904 ∧
    (evalC 8 astraFourFive)[8 + 25]! = 115791849770932466385772723350181050545192821180666677931641841475737628639232 ∧
    (evalC 8 astraFourFive)[8 + 214]! = 115792089237316195422720245439486814908644628013049842467900289087485002121216 := by decide +kernel

theorem ff_sorts : ∀ r, r < 256 →
    sort2 4 (zOf 4 r) (pos 0 0) = Nat.testBit 61755780926568637559237858671300217521743991821674967487710711470887002474632 r ∧
    sort2 4 (zOf 4 r) (pos 0 1) = Nat.testBit 109574459542861084540904527447910113579436810391765701067689044477527132795456 r ∧
    sort2 4 (zOf 4 r) (pos 0 2) = Nat.testBit 115790561856634734713454440757985518610088973789739340429721452884703402262528 r ∧
    sort2 4 (zOf 4 r) (pos 0 3) = Nat.testBit 115792089237316195418144622842502320034059551895023619194894076739803513094144 r ∧
    sort2 4 (zOf 4 r) (pos 1 0) = Nat.testBit 108072616621495115728666252674775380663051985687931193103493745074052254330606 r ∧
    sort2 4 (zOf 4 r) (pos 1 1) = Nat.testBit 114747866688460562990591196313484817084348300665680335560822969952085302377904 r ∧
    sort2 4 (zOf 4 r) (pos 1 2) = Nat.testBit 115791849770932466385772723350181050545192821180666677931641841475737628639232 r ∧
    sort2 4 (zOf 4 r) (pos 1 3) = Nat.testBit 115792089237316195422720245439486814908644628013049842467900289087485002121216 r := by decide +kernel

theorem ff_len : astraFourFive.length = 215 := by decide +kernel

theorem ff_wire {i N : Nat} {p : Fin 8} (hi : i < 215) (ht : (evalC 8 astraFourFive)[8 + i]! = N)
    (hs : ∀ r, r < 256 → sort2 4 (zOf 4 r) p = Nat.testBit N r) :
    IsWire (SD 4 astraFourFive) (fun z => sort2 4 z p) := by
  refine Or.inr ?_
  have e : (fun z => sort2 4 z p) = nodeF 4 astraFourFive (2 * 4 + i) := by
    funext z
    rw [nodeF_table, show 2 * 4 = 8 from rfl, ht]
    have := hs (rowOf 4 z) (rowOf_lt 4 z)
    rwa [zOf_rowOf] at this
  rw [e]
  simp only [SD, List.mem_toFinset, List.mem_map, List.mem_range]
  exact ⟨i, by rw [ff_len]; exact hi, rfl⟩

theorem ff_wires : ∀ p, IsWire (SD 4 astraFourFive) (fun z => sort2 4 z p) := by
  intro p
  obtain ⟨k, l, rfl⟩ := pos_surjective p
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := ff_tabs
  fin_cases k <;> fin_cases l
  · exact ff_wire (by norm_num) t0 fun r hr => (ff_sorts r hr).1
  · exact ff_wire (by norm_num) t1 fun r hr => (ff_sorts r hr).2.1
  · exact ff_wire (by norm_num) t2 fun r hr => (ff_sorts r hr).2.2.1
  · exact ff_wire (by norm_num) t3 fun r hr => (ff_sorts r hr).2.2.2.1
  · exact ff_wire (by norm_num) t4 fun r hr => (ff_sorts r hr).2.2.2.2.1
  · exact ff_wire (by norm_num) t5 fun r hr => (ff_sorts r hr).2.2.2.2.2.1
  · exact ff_wire (by norm_num) t6 fun r hr => (ff_sorts r hr).2.2.2.2.2.2.1
  · exact ff_wire (by norm_num) t7 fun r hr => (ff_sorts r hr).2.2.2.2.2.2.2

private theorem ff_impossible {a b c : Nat} (ha : a ≤ 215) (hb : b + 6 ≤ a)
    (hc : c ≤ b) (he : c = 210) : False := by omega

private theorem ff_transfer (gs : List (Nat × Nat × Nat)) (L : List Nat)
    (ff_len : gs.length = 215) (ff_wf : WF (2 * 4) gs)
    (ff_wires : ∀ p, IsWire (SD 4 gs) (fun z => sort2 4 z p))
    (ff_shape : L.length = 210 ∧ L.Nodup ∧ L.all (· < 215) = true)
    (ff_reps : L.all (resNontriv 8 (evalC 8 gs) (tieMask 8 0 false)) = true ∧
      pairOK 8 (evalC 8 gs) (tieMask 8 0 false) L = true)
    (ff_repsD : L.all (resNontriv 8 (evalC 8 (dualGates gs)) (tieMask 8 0 false)) = true ∧
      pairOK 8 (evalC 8 (dualGates gs)) (tieMask 8 0 false) L = true) : ¬ TwoKeyTopSix := by
  intro H
  have hS := N_SD_le 4 gs
  rw [ff_len] at hS
  obtain ⟨hl, hnd, hI⟩ := ff_shape
  have h := H 2 le_rfl (SD 4 gs) (sl_SD ff_wf) ff_wires
  rw [← embAt_zero 2] at h
  rcases h with h | h
  · have hL : L.length ≤ N ((SD 4 gs).image (precomp (embAt 2 0))) :=
      length_le_N_res (w := 2) ff_wf 0 L hnd (by rwa [ff_len])
        ff_reps.1 ff_reps.2
    exact ff_impossible hS h hL hl
  · rw [SD_dual ff_wf] at h
    have hL : L.length ≤ N ((SD 4 (dualGates gs)).image (precomp (embAt 2 0))) :=
      length_le_N_res (w := 2) (wf_dualGates ff_wf) 0 L hnd
        (by rwa [dualGates, List.length_map, ff_len]) ff_repsD.1 ff_repsD.2
    exact ff_impossible hS h hL hl

theorem astra_not_twoKeyTopSix : ¬ TwoKeyTopSix :=
  ff_transfer astraFourFive ffRep ff_len ff_wf ff_wires ff_shape ff_reps ff_repsD

end SortVsCheck.CircTest

#print axioms SortVsCheck.CircTest.astra_not_twoKeyTopSix

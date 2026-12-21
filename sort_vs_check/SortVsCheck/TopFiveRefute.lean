module

public import SortVsCheck.CircTestLossC
public import SortVsCheck.BlockSeq3

/-!
# `TopFiveAny` is false

A 21-gate width-three two-key sorter `topFour3` (found by care-set annealing on the objective
"maximum top-tie loss", `OBJ=top lake exe grow anneal`, from careFive22) loses exactly four
classes up to complement under the top tie at both values: the two top outputs and the two
masked top readers t ⊕ c, u ⊕ c. Via the value-`c` class-loss bridge (`length_le_N_resC`,
`N_SD_le`) this refutes `TopFiveAny` at `w = 1`. Finite facts by `decide +kernel`.
-/

@[expose] public section
namespace SortVsCheck.CircTest
open SortVsCheck

def topFour3 : List (Nat × Nat × Nat) :=
  [(0, 1, 8), (0, 1, 14), (2, 4, 6), (2, 3, 6), (0, 4, 6), (1, 4, 6), (11, 8, 2), (11, 8, 4), (12, 9, 8), (9, 11, 2), (10, 15, 4), (13, 16, 2), (14, 17, 14), (4, 5, 6), (18, 4, 6), (19, 20, 2), (9, 20, 8), (3, 22, 6), (9, 23, 6), (18, 21, 6), (19, 25, 6)]

def topT : Array Nat := #[12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320, 9838263505978427528, 17216961135462248174, 1085350949055099120, 1148435428713435120, 6149008514797120170, 3689517697150995660, 868121811094351920, 3472288559190248460, 864691334814892080, 3459820097328365580, 4995664763096935074, 4991152367375491746, 5567613188532609714, 281474976645120, 12878925710294196914, 12878887559396074162, 193657738959520432, 18280389824109149616, 17456218516444213824, 18446500747928666112, 18446705924513660928]

def topRep : List Nat := [2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]

set_option maxHeartbeats 40000000 in
theorem top_red : redChk (2 * 3) topFour3 = true := by decide +kernel

set_option maxHeartbeats 40000000 in
theorem top_T : evalC (2 * (1 + 2)) topFour3 = topT := by decide +kernel

theorem top_len : topFour3.length = 21 := by decide +kernel

set_option maxHeartbeats 40000000 in
theorem top_reps : ∀ c : Bool,
    topRep.length = 17 ∧ topRep.Nodup ∧ topRep.all (· < 21) = true ∧
    topRep.all (resNontriv 6 topT (tieMask 6 0 c)) = true ∧
    pairOK 6 topT (tieMask 6 0 c) topRep = true := by decide +kernel

set_option maxHeartbeats 40000000 in
theorem top_tabs :
    (evalC 6 topFour3)[6 + 0]! = 9838263505978427528 ∧
    (evalC 6 topFour3)[6 + 18]! = 17456218516444213824 ∧
    (evalC 6 topFour3)[6 + 19]! = 18446500747928666112 ∧
    (evalC 6 topFour3)[6 + 1]! = 17216961135462248174 ∧
    (evalC 6 topFour3)[6 + 17]! = 18280389824109149616 ∧
    (evalC 6 topFour3)[6 + 20]! = 18446705924513660928 := by decide +kernel

set_option maxHeartbeats 40000000 in
theorem top_sorts : ∀ r, r < 64 →
    sort2 3 (zOf 3 r) (pos 0 0) = Nat.testBit 9838263505978427528 r ∧
    sort2 3 (zOf 3 r) (pos 0 1) = Nat.testBit 17456218516444213824 r ∧
    sort2 3 (zOf 3 r) (pos 0 2) = Nat.testBit 18446500747928666112 r ∧
    sort2 3 (zOf 3 r) (pos 1 0) = Nat.testBit 17216961135462248174 r ∧
    sort2 3 (zOf 3 r) (pos 1 1) = Nat.testBit 18280389824109149616 r ∧
    sort2 3 (zOf 3 r) (pos 1 2) = Nat.testBit 18446705924513660928 r := by decide +kernel

theorem top_wire {i N : Nat} {p : Fin 6} (hi : i < 21) (ht : (evalC 6 topFour3)[6 + i]! = N)
    (hs : ∀ r, r < 64 → sort2 3 (zOf 3 r) p = Nat.testBit N r) :
    IsWire (SD 3 topFour3) (fun z => sort2 3 z p) := by
  refine Or.inr ?_
  have e : (fun z => sort2 3 z p) = nodeF 3 topFour3 (2 * 3 + i) := by
    funext z
    rw [nodeF_table, show 2 * 3 = 6 from rfl, ht]
    have := hs (rowOf 3 z) (rowOf_lt 3 z)
    rwa [zOf_rowOf] at this
  rw [e]
  simp only [SD, List.mem_toFinset, List.mem_map, List.mem_range]
  exact ⟨i, by rw [top_len]; exact hi, rfl⟩

theorem top_wires : ∀ p, IsWire (SD 3 topFour3) (fun z => sort2 3 z p) := by
  intro p
  obtain ⟨k, l, rfl⟩ := pos_surjective p
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := top_tabs
  fin_cases k <;> fin_cases l
  · exact top_wire (by norm_num) t0 fun r hr => (top_sorts r hr).1
  · exact top_wire (by norm_num) t1 fun r hr => (top_sorts r hr).2.1
  · exact top_wire (by norm_num) t2 fun r hr => (top_sorts r hr).2.2.1
  · exact top_wire (by norm_num) t3 fun r hr => (top_sorts r hr).2.2.2.1
  · exact top_wire (by norm_num) t4 fun r hr => (top_sorts r hr).2.2.2.2.1
  · exact top_wire (by norm_num) t5 fun r hr => (top_sorts r hr).2.2.2.2.2

/-- **`TopFiveAny` is false.** -/
theorem not_topFiveAny : ¬ TopFiveAny := by
  intro H
  have hwf := (red_facts top_red).1
  obtain ⟨c, h⟩ := H 1 (SD 3 topFour3) (sl_SD hwf) top_wires
  have hS := N_SD_le 3 topFour3
  rw [top_len] at hS
  obtain ⟨hl, hnd, hI, hnt, hds⟩ := top_reps c
  have : _ ≤ N ((SD 3 topFour3).image (precomp (embIns (1 + 1) c (0 : Fin (1 + 2))))) :=
    length_le_N_resC (w := 1) hwf c 0 topRep hnd (by rwa [top_len])
      (by rw [top_T]; exact hnt) (by rw [top_T]; exact hds)
  omega

/-- Corollary: the thin-masked open case is false (it implies `TopFiveAny`). -/
theorem not_twoKeyThinMaskedOpen : ¬ TwoKeyThinMaskedOpen :=
  fun H => not_topFiveAny (topFiveAny_of_thinMasked H)

/-- Corollary: the adaptive AM-0 core is false (it implies `TopFiveAny`). -/
theorem not_twoKeyAM0OpenAdaptive : ¬ TwoKeyAM0OpenAdaptive :=
  fun H => not_topFiveAny (topFiveAny_of_adaptive H)

end SortVsCheck.CircTest

#print axioms SortVsCheck.CircTest.not_topFiveAny
#print axioms SortVsCheck.CircTest.not_twoKeyThinMaskedOpen
#print axioms SortVsCheck.CircTest.not_twoKeyAM0OpenAdaptive

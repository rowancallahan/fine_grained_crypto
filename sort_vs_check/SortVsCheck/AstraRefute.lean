module

public import SortVsCheck.CircTestDer
public import SortVsCheck.AstraAllPairs

/-!
# `TwoKeyPairTieCount` is false

Astra's 74-gate width-3 two-key sorter (`astraAllPairs`) has, under every pair tie, at most five
locally degenerate gates, in its own derivation and in the derivation of its dual. With the bridge
(`der_of_red`, `sl_SD`, `degAtIdx_of_local`, `SD_dual`) this refutes the local count statement
`TwoKeyPairTieCount` (= `DegSix`). The finite facts are kernel computations (`decide +kernel`) on
the `Nat` truth tables; no `native_decide`.
-/

@[expose] public section
namespace SortVsCheck.CircTest
open SortVsCheck

set_option maxHeartbeats 40000000 in
theorem astra_red : redChk (2 * 3) astraAllPairs = true := by decide +kernel

set_option maxHeartbeats 40000000 in
theorem astra_redD : redChk (2 * 3) (dualGates astraAllPairs) = true := by decide +kernel

set_option maxHeartbeats 40000000 in
theorem astra_counts : ∀ j < 3,
    ((Finset.range 74).filter (fun i => degAtIdx 6 astraAllPairs j i = true)).card ≤ 5 ∧
    ((Finset.range 74).filter (fun i => degAtIdx 6 (dualGates astraAllPairs) j i = true)).card ≤ 5 := by
  decide +kernel

set_option maxHeartbeats 40000000 in
theorem astra_tabs :
    (evalC 6 astraAllPairs)[6 + 62]! = 9838263505978427528 ∧
    (evalC 6 astraAllPairs)[6 + 63]! = 17216961135462248174 ∧
    (evalC 6 astraAllPairs)[6 + 68]! = 17456218516444213824 ∧
    (evalC 6 astraAllPairs)[6 + 69]! = 18280389824109149616 ∧
    (evalC 6 astraAllPairs)[6 + 72]! = 18446500747928666112 ∧
    (evalC 6 astraAllPairs)[6 + 73]! = 18446705924513660928 := by decide +kernel

set_option maxHeartbeats 40000000 in
theorem astra_sorts : ∀ r, r < 64 →
    sort2 3 (zOf 3 r) (pos 0 0) = Nat.testBit 9838263505978427528 r ∧
    sort2 3 (zOf 3 r) (pos 1 0) = Nat.testBit 17216961135462248174 r ∧
    sort2 3 (zOf 3 r) (pos 0 1) = Nat.testBit 17456218516444213824 r ∧
    sort2 3 (zOf 3 r) (pos 1 1) = Nat.testBit 18280389824109149616 r ∧
    sort2 3 (zOf 3 r) (pos 0 2) = Nat.testBit 18446500747928666112 r ∧
    sort2 3 (zOf 3 r) (pos 1 2) = Nat.testBit 18446705924513660928 r := by decide +kernel

theorem astra_wire {i N : Nat} {p : Fin 6} (hi : i < 74) (ht : (evalC 6 astraAllPairs)[6 + i]! = N)
    (hs : ∀ r, r < 64 → sort2 3 (zOf 3 r) p = Nat.testBit N r) :
    IsWire (SD 3 astraAllPairs) (fun z => sort2 3 z p) := by
  refine Or.inr ?_
  have e : (fun z => sort2 3 z p) = nodeF 3 astraAllPairs (2 * 3 + i) := by
    funext z
    rw [nodeF_table, show 2 * 3 = 6 from rfl, ht]
    have := hs (rowOf 3 z) (rowOf_lt 3 z)
    rwa [zOf_rowOf] at this
  rw [e]
  simp only [SD, List.mem_toFinset, List.mem_map, List.mem_range]
  exact ⟨i, by simpa [astraAllPairs] using hi, rfl⟩

theorem astra_wires : ∀ p, IsWire (SD 3 astraAllPairs) (fun z => sort2 3 z p) := by
  intro p
  obtain ⟨k, l, rfl⟩ := pos_surjective p
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := astra_tabs
  fin_cases k <;> fin_cases l
  · exact astra_wire (by norm_num) t0 fun r hr => (astra_sorts r hr).1
  · exact astra_wire (by norm_num) t2 fun r hr => (astra_sorts r hr).2.2.1
  · exact astra_wire (by norm_num) t4 fun r hr => (astra_sorts r hr).2.2.2.2.1
  · exact astra_wire (by norm_num) t1 fun r hr => (astra_sorts r hr).2.1
  · exact astra_wire (by norm_num) t3 fun r hr => (astra_sorts r hr).2.2.2.1
  · exact astra_wire (by norm_num) t5 fun r hr => (astra_sorts r hr).2.2.2.2.2

/-- **`TwoKeyPairTieCount` (= `DegSix`) is false.** -/
theorem not_twoKeyPairTieCount : ¬ TwoKeyPairTieCount := by
  intro H
  have hwf := (red_facts astra_red).1
  have hwfD := (red_facts astra_redD).1
  have D := der_of_red astra_red
  have D' := der_of_red astra_redD
  rw [← SD_dual hwf] at D'
  obtain ⟨j, h⟩ := H 1 le_rfl (SD 3 astraAllPairs) (sl_SD hwf) astra_wires _ _ _ _ _ D _ _ _ _ _ D'
  have hj : (j : Nat) < 3 := j.isLt
  rcases h with ⟨I, h6, hI⟩ | ⟨I, h6, hI⟩
  · have hsub : I ⊆ (Finset.range 74).filter (fun i => degAtIdx 6 astraAllPairs j i = true) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by simpa [astraAllPairs] using (hI i hi).1, degAtIdx_of_local (w := 1) j (hI i hi).2⟩
    have := Finset.card_le_card hsub
    have := (astra_counts j hj).1
    omega
  · have hsub : I ⊆ (Finset.range 74).filter
        (fun i => degAtIdx 6 (dualGates astraAllPairs) j i = true) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by simpa [astraAllPairs, dualGates] using (hI i hi).1,
        degAtIdx_of_local (w := 1) j (hI i hi).2⟩
    have := Finset.card_le_card hsub
    have := (astra_counts j hj).2
    omega

end SortVsCheck.CircTest

#print axioms SortVsCheck.CircTest.not_twoKeyPairTieCount

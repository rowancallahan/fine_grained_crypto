module

public import SortVsCheck.CircTest

/-!
# Deterministic pair-choice rules for `TwoKeyPairTieCount` (computable tests)

A rule picks a pair position `j` from the circuit's gate list alone. The score of a rule on a circuit
is `max_c degCount n gs j c` (the constant `c` stays existential, as in `TwoKeyPairTieCount`, where
`c = 1` is the dual family). `lake exe pairrule FILE…` prints, per rule, the minimum score and the
number of circuits scoring below 6. Same caveat as `CircTest.lean`: computations on gate lists, not
theorems about `LocalDegen`.
-/

@[expose] public section
namespace SortVsCheck.CircTest

/-- `degCount` with the node tables precomputed. -/
def degT (n : Nat) (T : Array Nat) (gs : List (Nat × Nat × Nat)) (j : Nat) (c : Bool) : Nat :=
  (gs.filter fun g => degAt n T g j c).length

def score (n : Nat) (T : Array Nat) (gs : List (Nat × Nat × Nat)) (j : Nat) : Nat :=
  max (degT n T gs j false) (degT n T gs j true)

def pairOf (v : Nat) : Nat := v / 2

def argmaxJ (w : Nat) (f : Nat → Nat) : Nat :=
  (List.range w).foldl (fun b j => if f j > f b then j else b) 0

def readersOf (n : Nat) (gs : List (Nat × Nat × Nat)) (j : Nat) : Nat :=
  (gs.filter fun g => (g.1 < n ∧ pairOf g.1 = j) ∨ (g.2.1 < n ∧ pairOf g.2.1 = j)).length

def fanout (gs : List (Nat × Nat × Nat)) (v : Nat) : Nat :=
  (gs.filter fun g => g.1 = v ∨ g.2.1 = v).length

def bothReader (n : Nat) (g : Nat × Nat × Nat) : Option Nat :=
  if g.1 < n ∧ g.2.1 < n ∧ pairOf g.1 = pairOf g.2.1 ∧ g.1 ≠ g.2.1 then some (pairOf g.1) else none

/-- gates constant on the tie cube that have at least one successor -/
def constSucc (n : Nat) (T : Array Nat) (gs : List (Nat × Nat × Nat)) (j : Nat) (c : Bool) : Nat :=
  let M := tieMask n j c
  ((List.range gs.length).filter fun k =>
    constOn M T[n + k]! && fanout gs (n + k) > 0).length

def rules : List String :=
  ["top", "bottom", "second", "secondLowest", "maxReaders", "maxFanoutInput", "bothReaderFirst",
   "bothReaderLast", "firstGate", "maxConstSucc", "best"]

def ruleJ (n w : Nat) (T : Array Nat) (gs : List (Nat × Nat × Nat)) : String → Nat
  | "top" => 0
  | "bottom" => w - 1
  | "second" => 1
  | "secondLowest" => w - 2
  | "maxReaders" => argmaxJ w (readersOf n gs)
  | "maxFanoutInput" => pairOf ((List.range n).foldl (fun b v => if fanout gs v > fanout gs b then v else b) 0)
  | "bothReaderFirst" => ((gs.filterMap (bothReader n)).head?).getD 0
  | "bothReaderLast" => ((gs.filterMap (bothReader n)).getLast?).getD 0
  | "firstGate" => match gs.head? with | some g => pairOf (min g.1 g.2.1) | none => 0
  | "maxConstSucc" => argmaxJ w (fun j => max (constSucc n T gs j false) (constSucc n T gs j true))
  | _ => argmaxJ w (score n T gs)

end SortVsCheck.CircTest

import SortVsCheck.BlockTen
import SortVsCheck.HiddenRefute
import SortVsCheck.DeepSixRefute
import SortVsCheck.AstraFourFive
import SortVsCheck.TopSixRefute
import SortVsCheck.NonTopFive18
import SortVsCheck.CareFive22
/-! Full-chain loss profile: tie levels 0, 1, …, w-2 in order (values `cs`), count
non-trivial classes after each tie. Not root-imported; `#eval` only. -/
open SortVsCheck.CircTest

/-- Canonical class of table `t` on rows `M` (up to complement), or `none` if trivial
(constant or ± an input literal on `M`). -/
def canon (n : Nat) (T : Array Nat) (M t : Nat) : Option Nat :=
  if trivOn n T M t then none else
  let low := (List.range (2 ^ n)).find? (fun r => (M >>> r) % 2 = 1)
  match low with
  | none => none
  | some r => some (if (t >>> r) % 2 = 1 then (t ^^^ M) &&& M else t &&& M)

/-- Number of non-trivial classes of the gates on rows `M`. -/
def nOn (n : Nat) (gs : List (Nat × Nat × Nat)) (M : Nat) : Nat :=
  let T := evalC n gs
  ((List.range gs.length).filterMap fun k => canon n T M T[n + k]!).eraseDups.length

/-- Class counts after tying levels `0 … k-1` at values `cs`, for `k = 0 … |cs|`. -/
def chain (w : Nat) (gs : List (Nat × Nat × Nat)) (cs : List Bool) : List Nat :=
  let n := 2 * w
  let full := 2 ^ (2 ^ n) - 1
  (List.range (cs.length + 1)).map fun k =>
    nOn n gs ((List.range k).foldl (fun M j => M &&& tieMask n j cs[j]!) full)

def losses (l : List Nat) : List Nat := (l.zip l.tail).map fun (a, b) => a - b

def allVecs : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allVecs k).flatMap fun v => [false :: v, true :: v]

/-- For every value vector: (values, class counts, per-tie losses). -/
def profile (w : Nat) (gs : List (Nat × Nat × Nat)) : List (List Nat × List Nat × List Nat) :=
  (allVecs (w - 1)).map fun cs => let c := chain w gs cs; (cs.map fun b => if b then 1 else 0, c, losses c)

/-- Single-tie losses at each level `j < w` and value: (j, loss at 0, loss at 1). -/
def single (w : Nat) (gs : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) :=
  let n := 2 * w
  let N0 := nOn n gs (2 ^ (2 ^ n) - 1)
  (List.range w).map fun j => (j, N0 - nOn n gs (tieMask n j false), N0 - nOn n gs (tieMask n j true))

def widthOf (gs : List (Nat × Nat × Nat)) : List Nat := [2, 3, 4, 5].filter fun w => isSorter (2 * w) w gs

def cs : List (String × List (Nat × Nat × Nat)) :=
  [("blockTen4", blockTen4), ("blockTen4p", blockTen4p), ("hid5", Hid.hid5), ("topFour3", topFour3),
   ("astraFourFive", astraFourFive), ("deepFive4", deepFive4), ("topFive4", topFive4),
   ("nonTopFive18", nonTopFive18), ("careFive22", careFive22)]

-- widths checked: #eval cs.map fun (s, g) => (s, g.length, widthOf g)

def ws : List (String × Nat × List (Nat × Nat × Nat)) :=
  [("blockTen4", 4, blockTen4), ("blockTen4p", 4, blockTen4p), ("hid5", 5, Hid.hid5), ("topFour3", 3, topFour3),
   ("astraFourFive", 4, astraFourFive), ("deepFive4", 4, deepFive4), ("topFive4", 4, topFive4),
   ("nonTopFive18", 3, nonTopFive18), ("careFive22", 3, careFive22)]

-- Distinct (counts, losses) chains over all value vectors, plus single-tie losses.
#eval ws.map fun ((s, w, g) : String × Nat × List (Nat × Nat × Nat)) =>
  (s, ((profile w g).map fun (_, c, l) => (c, l)).eraseDups, single w g)

def memN (x : Nat) : List Nat → Bool
  | [] => false
  | y :: l => Nat.beq x y || memN x l

def nrm (M x : Nat) : Nat := if x % 2 = 1 then x ^^^ M else x

def gen (M u v : Nat) : List Nat :=
  [nrm M (u &&& v), nrm M (u &&& (v ^^^ M)), nrm M ((u ^^^ M) &&& v),
   nrm M ((u ^^^ M) &&& (v ^^^ M)), nrm M (u ^^^ v)]

/-- add new gens of `c` against `base`, filtered by `ok`, deduped into `acc` -/
def addGens (M c : Nat) (blocked : List Nat) : List Nat → List Nat → List Nat
  | [], acc => acc
  | b :: bs, acc =>
    addGens M c blocked bs
      ((gen M c b).foldl (fun a g => if Nat.beq g 0 || memN g blocked || memN g a then a else g :: a) acc)

def V3 : List Nat := [170, 204, 240]
def tgt3 : List Nat := [128, 232, 254]
def Flist : List (List Nat) :=
  [[128, 168, 192, 232, 252, 254], [128, 136, 224, 232, 238, 254], [128, 136, 232, 238, 248, 254],
   [128, 160, 200, 232, 250, 254], [128, 192, 232, 234, 252, 254], [128, 160, 232, 236, 250, 254]]

def missing : List Nat → List Nat → Nat
  | [], _ => 0
  | x :: tg, L => (if memN x L then 0 else 1) + missing tg L

def subsetB : List Nat → List Nat → Bool
  | [], _ => true
  | x :: l, F => memN x F && subsetB l F

def anyF : List (List Nat) → List Nat → Bool
  | [], _ => false
  | F :: Fs, L => (subsetB L F && subsetB F L) || anyF Fs L

def finalOK (L : List Nat) : Bool := Nat.beq L.length 6 && anyF Flist L


def loop (enumf : List Nat → List Nat → List Nat → Bool) (M : Nat) (V L X : List Nat) :
    List Nat → List Nat → Bool
  | [], _ => true
  | c :: rest, before =>
    let X' := before ++ X
    let L' := c :: L
    let C' := addGens M c (X' ++ L' ++ V) (V ++ L) rest
    enumf L' C' X' && loop enumf M V L X rest (c :: before)

def enum (M : Nat) (V : List Nat) : Nat → List Nat → List Nat → List Nat → Bool
  | f, L, C, X =>
    if Nat.beq (missing tgt3 L) 0 then finalOK L
    else if Nat.blt f (missing tgt3 L) then true
    else match f with
      | 0 => true
      | f + 1 => loop (enum M V f) M V L X C []


def initC (M : Nat) (V : List Nat) : List Nat → List Nat
  | [] => []
  | v :: vs => addGens M v V vs (initC M V vs)


def root := initC 255 V3 V3
def childState (k : Nat) : List Nat × List Nat × List Nat :=
  let c := root.getD k 0
  let before := root.take k
  let rest := root.drop (k+1)
  let X' := before
  let L' := [c]
  (L', addGens 255 c (X' ++ L' ++ V3) V3 rest, X')
#eval childState 5
#eval enum 255 V3 5 (childState 5).1 (childState 5).2.1 (childState 5).2.2
set_option maxRecDepth 100000 in
theorem t0 : enum 255 V3 5 (childState 0).1 (childState 0).2.1 (childState 0).2.2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem t1 : enum 255 V3 5 (childState 1).1 (childState 1).2.1 (childState 1).2.2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem t2 : enum 255 V3 5 (childState 2).1 (childState 2).2.1 (childState 2).2.2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem t3 : enum 255 V3 5 (childState 3).1 (childState 3).2.1 (childState 3).2.2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem t4 : enum 255 V3 5 (childState 4).1 (childState 4).2.1 (childState 4).2.2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem t5 : enum 255 V3 5 (childState 5).1 (childState 5).2.1 (childState 5).2.2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem t6 : enum 255 V3 5 (childState 6).1 (childState 6).2.1 (childState 6).2.2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem t7 : enum 255 V3 5 (childState 7).1 (childState 7).2.1 (childState 7).2.2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem t8 : enum 255 V3 5 (childState 8).1 (childState 8).2.1 (childState 8).2.2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem t9 : enum 255 V3 5 (childState 9).1 (childState 9).2.1 (childState 9).2.2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem t10 : enum 255 V3 5 (childState 10).1 (childState 10).2.1 (childState 10).2.2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem t11 : enum 255 V3 5 (childState 11).1 (childState 11).2.1 (childState 11).2.2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem t12 : enum 255 V3 5 (childState 12).1 (childState 12).2.1 (childState 12).2.2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem t13 : enum 255 V3 5 (childState 13).1 (childState 13).2.1 (childState 13).2.2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem t14 : enum 255 V3 5 (childState 14).1 (childState 14).2.1 (childState 14).2.2 = true := by decide +kernel

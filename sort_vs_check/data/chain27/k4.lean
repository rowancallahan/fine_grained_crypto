def memN (x : Nat) : List Nat → Bool
  | [] => false
  | y :: l => Nat.beq x y || memN x l

def nrm (M x : Nat) : Nat := bif Nat.beq (x % 2) 1 then x ^^^ M else x

def gen (M u v : Nat) : List Nat :=
  [nrm M (u &&& v), nrm M (u &&& (v ^^^ M)), nrm M ((u ^^^ M) &&& v),
   nrm M ((u ^^^ M) &&& (v ^^^ M)), nrm M (u ^^^ v)]

def addGens (M : Nat) (ok : Nat → Bool) (c : Nat) (blocked : List Nat) : List Nat → List Nat → List Nat
  | [], acc => acc
  | b :: bs, acc =>
    addGens M ok c blocked bs
      ((gen M c b).foldl
        (fun a g => bif Nat.beq g 0 || memN g blocked || memN g a || !(ok g) then a else g :: a) acc)

def initC (M : Nat) (ok : Nat → Bool) (V : List Nat) : List Nat → List Nat
  | [] => []
  | v :: vs => addGens M ok v V V (initC M ok V vs)

def kids (M : Nat) (ok : Nat → Bool) (V L X : List Nat) :
    List Nat → List Nat → List (List Nat × List Nat × List Nat)
  | [], _ => []
  | c :: rest, before =>
    bif memN c L || memN c before then kids M ok V L X rest before
    else (c :: L, addGens M ok c (before ++ X ++ (c :: L) ++ V) (c :: V ++ L) rest, before ++ X) ::
      kids M ok V L X rest (c :: before)

def enum (M : Nat) (ok : Nat → Bool) (V : List Nat) (chk : Nat → List Nat → Option Bool) :
    Nat → List Nat → List Nat → List Nat → Bool
  | f, L, C, X =>
    match chk f L with
    | some b => b
    | none =>
      match f with
      | 0 => true
      | f + 1 => (kids M ok V L X C []).all (fun s => enum M ok V chk f s.1 s.2.1 s.2.2)

/-- number of demands in `D` not present in `LI` -/
def missI (D LI : List Nat) : Nat := (D.filter (fun y => !(memN y LI))).length

/-- number of demands `y ∈ D` not met by an element of `L` under `φ` -/
def missD (φ : Nat → Nat) (D L : List Nat) : Nat := missI D (L.map φ)

def subsetB : List Nat → List Nat → Bool
  | [], _ => true
  | x :: l, F => memN x F && subsetB l F

def anyF : List (List Nat) → List Nat → Bool
  | [], _ => false
  | F :: Fs, L => (subsetB L F && subsetB F L) || anyF Fs L

def V3 : List Nat := [170, 204, 240]
def tgt3 : List Nat := [128, 232, 254]
def Flist : List (List Nat) :=
  [[128, 168, 192, 232, 252, 254], [128, 136, 224, 232, 238, 254], [128, 136, 232, 238, 248, 254],
   [128, 160, 200, 232, 250, 254], [128, 192, 232, 234, 252, 254], [128, 160, 232, 236, 250, 254]]

def chk3 (f : Nat) (L : List Nat) : Option Bool :=
  bif Nat.beq (missI tgt3 L) 0 then
    some (Nat.beq L.length 6 && anyF Flist L)
  else bif Nat.blt f (missI tgt3 L) then some true else none

def V4 : List Nat := [43690, 52428, 61680, 65280]
def O4 : List Nat := [34944, 61160, 61694]
def img (x : Nat) : Nat := nrm 255 (x &&& 255)
def triv3 : List Nat := 0 :: V3

def allowed (F : List Nat) (x : Nat) : Bool := memN (img x) F || memN (img x) triv3

def allB (p : Nat → Bool) : List Nat → Bool
  | [] => true
  | x :: l => p x && allB p l

def chk4 (F : List Nat) (f : Nat) (L : List Nat) : Option Bool :=
  bif Nat.blt f (missI O4 L) then some true
  else bif Nat.blt f (missI F (L.map img)) then some true
  else bif Nat.beq (missI O4 L) 0 && Nat.beq (missI F (L.map img)) 0 then some false
  else none

def okF (F : List Nat) (x : Nat) : Bool := allowed F x

set_option maxRecDepth 100000 in
theorem k4_0 : enum 65535 (okF (Flist.getD 0 [])) V4 (chk4 (Flist.getD 0 [])) 7 [] (initC 65535 (okF (Flist.getD 0 [])) V4 V4) [] = true := by decide +kernel

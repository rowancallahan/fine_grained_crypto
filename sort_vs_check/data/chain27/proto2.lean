def memN (x : Nat) (l : List Nat) : Bool := l.any (fun y => Nat.beq x y)

def nrm (M x : Nat) : Nat := if x % 2 = 1 then x ^^^ M else x

def gen (M u v : Nat) : List Nat :=
  [nrm M (u &&& v), nrm M (u &&& (v ^^^ M)), nrm M ((u ^^^ M) &&& v),
   nrm M ((u ^^^ M) &&& (v ^^^ M)), nrm M (u ^^^ v)]

def pairs : List Nat → List (Nat × Nat)
  | [] => []
  | u :: l => l.map (fun v => (u, v)) ++ pairs l

def cands (M : Nat) (V L : List Nat) : List Nat :=
  (((pairs (V ++ L)).flatMap (fun p => gen M p.1 p.2)).filter
    (fun c => !(Nat.beq c 0) && !(memN c V) && !(memN c L))).eraseDups

def V3 : List Nat := [170, 204, 240]
def tgt3 : List Nat := [128, 232, 254]
def Flist : List (List Nat) :=
  [[128, 168, 192, 232, 252, 254], [128, 136, 224, 232, 238, 254], [128, 136, 232, 238, 248, 254],
   [128, 160, 200, 232, 250, 254], [128, 192, 232, 234, 252, 254], [128, 160, 232, 236, 250, 254]]

def missing (tg L : List Nat) : Nat := (tg.filter (fun x => !(memN x L))).length

def finalOK (L : List Nat) : Bool :=
  L.length == 6 && Flist.any (fun F => L.all (fun x => memN x F) && F.all (fun y => memN y L))

def cls : Nat → List Nat → Bool
  | f, L =>
    if missing tgt3 L == 0 then finalOK L
    else if missing tgt3 L > f then true
    else match f with
      | 0 => true
      | f + 1 => (cands 255 V3 L).all (fun c => cls f (c :: L))


#eval (cands 255 V3 []).length
#eval (cands 255 V3 []) 
set_option maxRecDepth 100000 in
theorem t1 : cls 4 [136] = true := by decide +kernel

import SortVsCheck.Tiny.Sort22dSplitM
open SortVsCheck SortVsCheck.Sort22d SortVsCheck.Sort22b SortVsCheck.Sort22c

/-- Generator for the chunk files `SortVsCheck/Tiny/Chunk/*.lean` (see STATUS_atom.md). -/

def lstr (l : List ℕ) : String := "[" ++ ", ".intercalate (l.map toString) ++ "]"

def hdr (imports : List String) : String :=
  "module\n\n" ++ "\n".intercalate (imports.map fun i => s!"public import {i}") ++
  "\n\n@[expose] public section\n\nnamespace SortVsCheck\n\nnamespace Sort22d\n\nopen Sort22b Sort22c\n\nset_option maxRecDepth 100000\n\nset_option maxHeartbeats 0\n\n"

def ftr : String := "\nend Sort22d\nend SortVsCheck\n"

/-- Children given as (x, isSmall, proof term).  Small children are proved together by one `decide`. -/
def batchProof (info : List (ℕ × Bool × String)) : String :=
  let big := info.filter fun e => !e.2.1
  let sm := info.filter fun e => e.2.1
  let bigL := lstr (big.map (·.1))
  let smL := lstr (sm.map (·.1))
  let hb := if big.length == 0 then "(by intro x hx; simp at hx)" else
    let pats := " | ".intercalate (List.replicate big.length "rfl")
    s!"(by\n    intro x hx\n    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx\n    rcases hx with {pats}\n    exacts [{", ".intercalate (big.map fun e => e.2.2)}])"
  s!"(forall_split (big := {bigL}) (sm := {smL}) (by decide +kernel)\n  {hb}\n  (by decide +kernel))"

def childProof (names : List String) (m : Nat) : String :=
  let pats := " | ".intercalate (List.replicate m "rfl")
  s!"(by\n    intro x hx\n    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx\n    rcases hx with {pats}\n    exacts [{", ".intercalate names}])"

structure Gen where
  stmt : ℕ → List ℕ → String
  kids : ℕ → List ℕ → List ℕ
  cost : ℕ → List ℕ → ℕ        -- cost of this node alone (budget k)
  expanded : ℕ → List ℕ → Bool -- node has children
  split : String               -- split lemma name
  hu : ℕ → List ℕ → String     -- first split hypothesis
  batch : Bool
  T : ℕ

/-- Returns (size, lines, isInternal). Only internal nodes get a theorem named `pre`. -/
partial def build (g : Gen) (pre : String) : ℕ → List ℕ → ℕ × Array String × Bool
  | k, L =>
    if k = 0 || !g.expanded k L then (g.cost k L, #[], false) else
    let ks := g.kids (k - 1) L
    let rs := ((List.range ks.length).zip ks).map fun (i, x) => (x, build g s!"{pre}_{i}" (k - 1) (x :: L))
    let sz := rs.foldl (fun a r => a + r.2.1) (g.cost k L)
    if sz ≤ g.T then (sz, #[], false) else
    let lines := rs.foldl (fun a r => a ++ r.2.2.1) #[]
    let names := ((List.range ks.length).zip rs).map fun (i, r) => if r.2.2.2 then s!"{pre}_{i}" else "(by decide +kernel)"
    let info := ((List.range ks.length).zip rs).map fun (i, r) =>
      (r.1, decide (r.2.2.1.size = 0 && !r.2.2.2 && r.2.1 ≤ 2), if r.2.2.2 then s!"{pre}_{i}" else "(by decide +kernel)")
    let prf := if g.batch then batchProof info else childProof names ks.length
    let thm := s!"theorem {pre} : {g.stmt k L} :=\n  {g.split} (k := {k - 1}) {g.hu (k-1) L} {lstr ks} (by decide +kernel)\n  {prf}\n"
    (sz, lines.push thm, true)

def rigGen (p : ℕ) (c : Bool) (U : List ℕ) (un : String) (fn : String) (T : ℕ) : Gen :=
  let adm := indepAdm p c
  let tg := [Sort22c.rs p c 52800, Sort22c.rs p c 64908]
  { stmt := fun k L => s!"gsearchX (indepAdm {p} {c}) [Sort22c.rs {p} {c} 52800, Sort22c.rs {p} {c} 64908] (finM {un} {fn}) {k} {lstr L}"
    kids := fun k L => kidsX adm tg k L
    expanded := fun k L => match k with
      | 0 => false
      | k' + 1 => !((uncT tg L).length == 0 || decide (k' + 1 < (uncT tg L).length))
    cost := fun k L => match k with
      | 0 => 1
      | k' + 1 => if (uncT tg L).length == 0 then 5 else if decide (k' + 1 < (uncT tg L).length) then 1 else 20
    split := "gsearchX_split"
    hu := fun _ _ => "(by decide +kernel)"
    batch := false
    T := T }

def kidsG (tg : List ℕ) (k : ℕ) (L : List ℕ) : List ℕ :=
  ddM ((pairsFrom (ws L)).filter fun x =>
    ((uncT tg L).length != k + 1 || (uncT tg L).any (fun t => hit t x)) &&
      !((ws L).contains x) && (x != 0) && canonP 2 L (prevCands L) x) 0

def mainGen (p : ℕ) (U0 U1 : List ℕ) (FM0 FM1 : List (ℕ × ℕ)) (u0 u1 f0 f1 : String) (T : ℕ) : Gen :=
  let tg := tgM
  let ca := if p == 0 then "00" else "20"
  let cb := if p == 0 then "01" else "21"
  { stmt := fun k L => s!"gmS {p} {u0} {u1} {f0} {f1} CS{ca} CS{cb} ZS{ca} ZS{cb} tgM 8 {k} {lstr L} (stS {p} false {u0} {f0} CS{ca} FS{ca} {lstr L}) (stS {p} true {u1} {f1} CS{cb} FS{cb} {lstr L})"
    kids := fun k L => kidsG tg k L
    expanded := fun k L => match k with
      | 0 => false
      | k' + 1 => okS p 8 L (stF p false U0 FM0 L) (stF p true U1 FM1 L) &&
          !((uncT tg L).length == 0 || decide (k' + 1 < (uncT tg L).length))
    cost := fun k L =>
      if !(okS p 8 L (stF p false U0 FM0 L) (stF p true U1 FM1 L)) then 1 else
      match k with
      | 0 => 1
      | k' + 1 => if (uncT tg L).length == 0 then 1 else if decide (k' + 1 < (uncT tg L).length) then 1 else 20
    split := "gmS_split"
    hu := fun _ _ => "(by decide +kernel)"
    batch := true
    T := T }

def writeFile (path : String) (content : String) : IO Unit := do
  IO.FS.createDirAll "SortVsCheck/Tiny/Chunk"
  IO.FS.writeFile path content

/-- Generate chunk files for one search.  `tag` is the module/theorem prefix, `G` the file group size. -/
def genSearch (g : Gen) (tag : String) (k0 : ℕ) (L0 : List ℕ) (G : ℕ) (brk : List ℕ := []) (tmap : List (ℕ × ℕ) := []) : IO (List String) := do
  let ks := g.kids (k0 - 1) L0
  let rs := ((List.range ks.length).zip ks).map fun (i, x) => (i, x, build { g with T := (tmap.lookup i).getD g.T } s!"{tag}_{i}" (k0 - 1) (x :: L0))
  IO.println s!"{tag}: {ks.length} root kids, sizes {rs.map fun r => r.2.2.1}, total {rs.foldl (fun a r => a + r.2.2.1) 1}"
  -- group: the root children, each a theorem named tag_i (internal) or a one-line `decide` theorem
  let mut files : Array (Array (ℕ × String)) := #[]
  let mut cur : Array (ℕ × String) := #[]
  let mut cursz := 0
  for (i, x, (sz, lines, internal)) in rs do
    let body : String :=
      if internal then "\n".intercalate lines.toList ++ "\n"
      else s!"theorem {tag}_{i} : {g.stmt (k0 - 1) (x :: L0)} := by decide +kernel\n\n"
    if (cursz + sz > G || brk.contains i) && cur.size > 0 then
      files := files.push cur; cur := #[]; cursz := 0
    cur := cur.push (i, body); cursz := cursz + sz
  if cur.size > 0 then files := files.push cur
  let mut mods : List String := []
  let mut j := 0
  for f in files do
    let modn := s!"SortVsCheck.Tiny.Chunk.{tag}_f{j}"
    let body := f.foldl (fun a e => a ++ e.2) ""
    writeFile s!"SortVsCheck/Tiny/Chunk/{tag}_f{j}.lean" (hdr [if g.batch then "SortVsCheck.Tiny.Sort22dSplitSData" else "SortVsCheck.Tiny.Sort22dSplit"] ++ body ++ ftr)
    mods := mods ++ [modn]
    j := j + 1
  let names := (List.range ks.length).map fun i => s!"{tag}_{i}"
  let top := s!"theorem {tag} : {g.stmt k0 L0} :=\n  {g.split} (k := {k0 - 1}) {g.hu (k0-1) L0} {lstr ks} (by decide +kernel)\n  {childProof names ks.length}\n"
  writeFile s!"SortVsCheck/Tiny/Chunk/{tag}.lean" (hdr mods ++ top ++ ftr)
  return [s!"SortVsCheck.Tiny.Chunk.{tag}"]

def main (args : List String) : IO Unit := do
  let T := (args.getD 0 "500").toNat!
  let TR := (args.getD 1 "3000").toNat!
  let G := (args.getD 2 "20000").toNat!
  let brk0 : List ℕ := ((args.getD 3 "").splitOn ",").filterMap String.toNat?
  let G2 := (args.getD 4 "20000").toNat!
  let tmap0 : List (ℕ × ℕ) := ((args.getD 5 "").splitOn ",").filterMap fun s =>
    match s.splitOn ":" with | [a, b] => (match a.toNat?, b.toNat? with | some x, some y => some (x, y) | _, _ => none) | _ => none
  let T2 := (args.getD 6 "2000").toNat!
  let B : List ℕ := [41120, 64250]
  let mut tops : List String := []
  for (p, un0, un1, fm0, fm1, U0, U1, F0, F1) in
      [(0, "U9_00", "U9_01", "FM9_00", "FM9_01", U9_00, U9_01, FM9_00, FM9_01),
       (2, "U9_20", "U9_21", "FM9_20", "FM9_21", U9_20, U9_21, FM9_20, FM9_21)] do
    tops := tops ++ (← genSearch (rigGen p false U0 un0 fm0 TR) s!"Rig{p}f" 5 [] G)
    tops := tops ++ (← genSearch (rigGen p true U1 un1 fm1 TR) s!"Rig{p}t" 5 [] G)
    tops := tops ++ (← genSearch (mainGen p U0 U1 F0 F1 un0 un1 fm0 fm1 (if p == 0 then T else T2)) s!"MainS{p}" 6 B (if p == 0 then G else G2) (if p == 0 then brk0 else []) (if p == 0 then tmap0 else []))
  let fin9 := fun (p : ℕ) (u0 u1 f0 f1 : String) =>
    s!"theorem fin9_{p} : Fin9 {p} :=\n  ⟨{u0}, {u1}, {f0}, {f1}, Rig{p}f, Rig{p}t, gm_of_gmS_{p} MainS{p}⟩\n"
  writeFile "SortVsCheck/Tiny/Chunk/Fin9Proof.lean"
    (hdr (["SortVsCheck.Tiny.Sort22dBase9"] ++ tops) ++
      fin9 0 "U9_00" "U9_01" "FM9_00" "FM9_01" ++ "\n" ++ fin9 2 "U9_20" "U9_21" "FM9_20" "FM9_21" ++
      "\nend Sort22d\n\ntheorem twoKeyBase9 : TwoKeyBase9 := twoKeyBase9_of_fin9 Sort22d.fin9_0 Sort22d.fin9_2\n\nend SortVsCheck\n")

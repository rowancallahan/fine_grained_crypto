module

/-! Generators for long two-key sorters (`CircTest` layout): `stdCirc m` (7m − 4) and `chainCirc m`
(Astra's masked chain, 8m − 4, port of `data/astra/masked_chain.py`). -/

@[expose] public section
namespace SortVsCheck.CircTest

abbrev Gate := Nat × Nat × Nat

/-- Standard design, `7m − 4` gates (LSB-first carry `s = [a ≤ b]`, XOR swap; top outputs from `a∧¬b`). -/
def stdCirc (m : Nat) : List Gate := Id.run do
  assert! m ≥ 2
  let mut gs : Array Gate := #[]
  let n := 2 * m
  let mut d : Array Nat := #[]
  for l in [0:m] do
    gs := gs.push (2*l, 2*l+1, 6); d := d.push (n + gs.size - 1)
  gs := gs.push (2*(m-1)+1, d[m-2]!, 14)
  let mut r := n + gs.size - 1
  let mut t0 := 0
  for i in [0:m-1] do
    let l := m - 2 - i
    gs := gs.push (2*l, 2*l+1, 4); let t := n + gs.size - 1
    if l == 0 then t0 := t
    if l < m - 2 then
      gs := gs.push (d[l]!, r, 14); r := n + gs.size - 1
    gs := gs.push (t, r, 2); r := n + gs.size - 1
  gs := gs.push (0, t0, 6); gs := gs.push (1, t0, 6)
  for l in [1:m] do
    gs := gs.push (d[l]!, r, 4); let e := n + gs.size - 1
    gs := gs.push (2*l, e, 6); gs := gs.push (2*l+1, e, 6)
  return gs.toList

/-- Astra's masked chain, `8w − 4` gates: line-by-line port of `masked_chain.circuit`. -/
def chainCirc (w : Nat) : List Gate := Id.run do
  assert! w ≥ 3
  let mut gs : Array Gate := #[]
  let n := 2 * w
  let g := fun (gs : Array Gate) (i j op : Nat) => (gs.push (i, j, op), n + gs.size)
  let (gs1, top) := g gs 0 1 8; gs := gs1
  let (gs1, _) := g gs 0 1 14; gs := gs1
  let (gs1, x) := g gs 1 2 6; gs := gs1
  let (gs1, y) := g gs 3 top 6; gs := gs1
  let (gs1, mask) := g gs x y 6; gs := gs1
  let mut parity := mask
  let mut pairs : Array (Nat × Nat × Nat) := #[]
  let last := 2 * w - 2
  let mut ii := 4
  while ii < last do
    let (gs1, diff) := g gs ii (ii+1) 6; gs := gs1
    let (gs1, p) := g gs diff parity 6; gs := gs1; parity := p
    pairs := pairs.push (ii, diff, parity)
    ii := ii + 2
  let mut low := last + 1
  for (i, _, par) in pairs.reverse do
    let (gs1, delta) := g gs (i+1) low 6; gs := gs1
    if i == 4 then
      let (gs1, l2) := g gs low y 6; gs := gs1; low := l2
    let (gs1, q) := g gs par delta 8; gs := gs1
    let (gs1, l2) := g gs low q 6; gs := gs1; low := l2
  let mut z := low
  if pairs.isEmpty then
    let (gs1, z2) := g gs low y 6; gs := gs1; z := z2
  let (gs1, u) := g gs 1 z 6; gs := gs1
  let (gs1, v) := g gs u x 8; gs := gs1
  let (gs1, z0) := g gs z 0 6; gs := gs1
  let (gs1, p) := g gs v z0 2; gs := gs1
  let (gs1, uy) := g gs u y 14; gs := gs1
  let (gs1, puy) := g gs p uy 2; gs := gs1
  let (gs1, less) := g gs z puy 6; gs := gs1
  for (i, diff) in #[(2, mask)] ++ pairs.map (fun (i, d, _) => (i, d)) do
    let (gs1, swap) := g gs diff less 4; gs := gs1
    let (gs1, _) := g gs i swap 6; gs := gs1
    let (gs1, _) := g gs (i+1) swap 6; gs := gs1
  let (gs1, diff) := g gs last (last+1) 6; gs := gs1
  let (gs1, swap) := g gs diff less 8; gs := gs1
  let (gs1, _) := g gs last swap 6; gs := gs1
  let (gs1, _) := g gs (last+1) swap 6; gs := gs1
  return gs.toList

end SortVsCheck.CircTest

namespace SortVsCheck.CircTest

/-- Hidden-level design generalising `hid5` (HiddenRefute.lean): a selector chain from the bottom,
one 11-gate block per level `j ≤ w − 3` with readers `a_j ⊕ M_j`, `b_j ⊕ M_j` masked by a bottom
input `M_j` (cycled through `masks`, consecutive masks distinct) and a mask change `M_j ⊕ M_{j+1}`;
4 output gates per level `≥ 1`, top outputs `a_0 ∧ b_0`, `a_0 ∨ b_0`. Size `15w − 19`. -/
def hidCirc (w : Nat) (masks : List Nat) : List Gate := Id.run do
  assert! w ≥ 3
  let n := 2 * w
  let mut gs : Array Gate := #[]
  let g := fun (gs : Array Gate) (i j op : Nat) => (gs.push (i, j, op), n + gs.size)
  let L := w - 1; let P := w - 2
  let (g1, _) := g gs 0 1 8; gs := g1
  let (g1, _) := g gs 0 1 14; gs := g1
  let (g1, lt) := g gs (2*L) (2*L+1) 2; gs := g1
  let (g1, i3) := g gs lt (2*P) 6; gs := g1
  let (g1, d) := g gs (2*P) (2*P+1) 6; gs := g1
  let (g1, t0) := g gs d i3 14; gs := g1
  let mut t := t0
  let mut mp := 2 * P
  let mut k := 0
  for jj in [0:w-2] do
    let j := w - 3 - jj
    let mj := masks[k % masks.length]!
    k := k + 1
    assert! mj != mp
    let (g1, x) := g gs (2*j) mj 6; gs := g1
    let (g1, y) := g gs (2*j+1) mj 6; gs := g1
    let (g1, z) := g gs mj mp 6; gs := g1
    let (g1, i9) := g gs y t 8; gs := g1
    let (g1, i10) := g gs z y 8; gs := g1
    let (g1, i11) := g gs i9 i10 6; gs := g1
    let (g1, i12) := g gs y t 1; gs := g1
    let (g1, i13) := g gs z y 4; gs := g1
    let (g1, i14) := g gs i12 i13 6; gs := g1
    let (g1, i15) := g gs x i14 1; gs := g1
    let (g1, t') := g gs i15 i11 14; gs := g1
    t := t'; mp := mj
  let (g1, s) := g gs t mp 6; gs := g1
  for l in [1:w] do
    let (g1, dl) := g gs (2*l) (2*l+1) 6; gs := g1
    let (g1, sw) := g gs s dl 8; gs := g1
    let (g1, _) := g gs (2*l+1) sw 6; gs := g1
    let (g1, _) := g gs (2*l) sw 6; gs := g1
  return gs.toList

end SortVsCheck.CircTest

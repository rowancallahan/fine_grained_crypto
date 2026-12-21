module

public import SortVsCheck.CircTestBridge
public import SortVsCheck.TwoKeyReaderCount

/-!
# Bridge steps (b), (c): gate lists as derivations

Two-key inputs of width `m`: table variable `v = 2 l + i` is bit `l` of key `i`, i.e. `pos i l`.

* `zb`, `rowOf`, `zOf`: assignments `Fin (2 m) → Bool` ↔ rows `r < 2^(2m)`.
* `nodeF m gs v`: the function computed by node `v` (row evaluation `evalRow` at `rowOf z`).
-/

@[expose] public section
namespace SortVsCheck.CircTest
open SortVsCheck

/-- Bit `v` of an assignment (variable `2 l + i` is `pos i l`). -/
def zb (m : Nat) (z : Fin (2 * m) → Bool) (v : Nat) : Bool :=
  if h : v / 2 < m then z (pos ⟨v % 2, Nat.mod_lt _ (by omega)⟩ ⟨v / 2, h⟩) else false

def rowOf (m : Nat) (z : Fin (2 * m) → Bool) : Nat :=
  (List.range (2 * m)).foldl (fun t v => if zb m z v = true then t ||| (1 <<< v) else t) 0

def zOf (m r : Nat) : Fin (2 * m) → Bool := ofKeys fun i l => r.testBit (2 * l + i)

theorem testBit_rowOf (m : Nat) (z : Fin (2 * m) → Bool) (v : Nat) :
    (rowOf m z).testBit v = (decide (v < 2 * m) && zb m z v) := by
  unfold rowOf
  rw [testBit_foldl_set (fun v => zb m z v = true)]
  simp [List.mem_range]

theorem rowOf_lt (m : Nat) (z : Fin (2 * m) → Bool) : rowOf m z < 2 ^ (2 * m) :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by rw [testBit_rowOf]; simp; omega

theorem zb_pos (m : Nat) (z : Fin (2 * m) → Bool) (i : Fin 2) (l : Fin m) :
    zb m z (2 * l + i) = z (pos i l) := by
  unfold zb
  have h1 : (2 * (l : Nat) + i) / 2 = l := by omega
  have h2 : (2 * (l : Nat) + i) % 2 = i := by omega
  rw [dif_pos (by omega)]
  congr 1
  apply pos_eq_iff.mpr
  exact ⟨Fin.ext h2, Fin.ext h1⟩

theorem zOf_rowOf (m : Nat) (z : Fin (2 * m) → Bool) : zOf m (rowOf m z) = z := by
  funext p
  obtain ⟨i, l, rfl⟩ := pos_surjective p
  rw [zOf, ofKeys_pos, testBit_rowOf, zb_pos]
  simp; omega

theorem rowOf_zOf {m r : Nat} (hr : r < 2 ^ (2 * m)) : rowOf m (zOf m r) = r := by
  apply Nat.eq_of_testBit_eq
  intro v
  rw [testBit_rowOf]
  by_cases hv : v < 2 * m
  · have hl : v / 2 < m := by omega
    have := zb_pos m (zOf m r) ⟨v % 2, by omega⟩ ⟨v / 2, hl⟩
    simp only at this
    rw [show 2 * (v / 2) + v % 2 = v by omega] at this
    rw [this, zOf, ofKeys_pos]
    simp [hv, show 2 * (v / 2) + v % 2 = v by omega]
  · have hle : 2 ^ (2 * m) ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) (by omega)
    simp [hv, Nat.testBit_lt_two_pow (lt_of_lt_of_le hr hle)]

/-- Every gate reads earlier nodes only. -/
def WF (n : Nat) (gs : List (Nat × Nat × Nat)) : Prop :=
  ∀ i (h : i < gs.length), gs[i].1 < n + i ∧ gs[i].2.1 < n + i

theorem fold_push_prefix (gs : List (Nat × Nat × Nat)) :
    ∀ (acc : Array Bool), (∀ i (h : i < gs.length), gs[i].1 < acc.size + i ∧ gs[i].2.1 < acc.size + i) →
      let F := gs.foldl (fun acc g => acc.push (ttBit g.2.2 acc[g.1]! acc[g.2.1]!)) acc
      F.size = acc.size + gs.length ∧ (∀ v < acc.size, F[v]! = acc[v]!) ∧
        ∀ i (h : i < gs.length), F[acc.size + i]! = ttBit gs[i].2.2 F[gs[i].1]! F[gs[i].2.1]! := by
  induction gs with
  | nil => intro acc _; simp
  | cons g gs ih =>
    intro acc hwf
    simp only [List.foldl_cons]
    have hwf' : ∀ i (h : i < gs.length), gs[i].1 < (acc.push (ttBit g.2.2 acc[g.1]! acc[g.2.1]!)).size + i ∧
        gs[i].2.1 < (acc.push (ttBit g.2.2 acc[g.1]! acc[g.2.1]!)).size + i := by
      intro i h
      have := hwf (i + 1) (by simp; omega)
      simp at this ⊢; omega
    obtain ⟨hs, hpre, hg⟩ := ih _ hwf'
    simp only [Array.size_push] at hs hpre hg
    have h0 := hwf 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    refine ⟨by simp [hs]; omega, fun v hv => ?_, fun i h => ?_⟩
    · rw [hpre v (by omega), push_bool]; simp [hv]
    · rcases i with _ | i
      · simp only [List.getElem_cons_zero, Nat.add_zero]
        rw [hpre acc.size (by omega), hpre _ (by omega), hpre _ (by omega), push_bool, push_bool, push_bool]
        have a1 : g.1 < acc.size := by omega
        have a2 : g.2.1 < acc.size := by omega
        simp [a1, a2]
      · have := hg i (by simp at h; omega)
        simp only [List.getElem_cons_succ]
        rw [show acc.size + (i + 1) = acc.size + 1 + i by omega]
        exact this

/-- The function of node `v`. -/
def nodeF (m : Nat) (gs : List (Nat × Nat × Nat)) (v : Nat) : (Fin (2 * m) → Bool) → Bool :=
  fun z => (evalRow (2 * m) gs (rowOf m z))[v]!

theorem evalRow_props {n : Nat} {gs : List (Nat × Nat × Nat)} (hwf : WF n gs) (r : Nat) :
    (evalRow n gs r).size = n + gs.length ∧
      (∀ v < n, (evalRow n gs r)[v]! = decide ((r >>> v) % 2 = 1)) ∧
      ∀ i (h : i < gs.length), (evalRow n gs r)[n + i]! =
        ttBit gs[i].2.2 (evalRow n gs r)[gs[i].1]! (evalRow n gs r)[gs[i].2.1]! := by
  have hs : ((List.range n).toArray.map fun i => decide ((r >>> i) % 2 = 1)).size = n := by simp
  obtain ⟨h1, h2, h3⟩ := fold_push_prefix gs ((List.range n).toArray.map fun i => decide ((r >>> i) % 2 = 1))
    (by rw [hs]; exact hwf)
  rw [hs] at h1 h2 h3
  refine ⟨h1, fun v hv => ?_, h3⟩
  rw [evalRow, h2 v hv]
  simp only [getElem!_def, Array.getElem?_map, List.getElem?_toArray, List.getElem?_range, hv]
  simp

theorem testBit_eq_shift (x v : Nat) : x.testBit v = decide ((x >>> v) % 2 = 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]

theorem nodeF_input {m : Nat} {gs : List (Nat × Nat × Nat)} (hwf : WF (2 * m) gs) {v : Nat}
    (hv : v < 2 * m) : nodeF m gs v = fun z => zb m z v := by
  funext z
  rw [nodeF, (evalRow_props hwf _).2.1 v hv, ← testBit_eq_shift, testBit_rowOf]
  simp [hv]

theorem nodeF_gate {m : Nat} {gs : List (Nat × Nat × Nat)} (hwf : WF (2 * m) gs) {i : Nat}
    (h : i < gs.length) :
    nodeF m gs (2 * m + i) = fun z => ttBit gs[i].2.2 (nodeF m gs gs[i].1 z) (nodeF m gs gs[i].2.1 z) := by
  funext z
  exact (evalRow_props hwf _).2.2 i h

/-- Node functions agree with the `Nat` tables. -/
theorem nodeF_table {m : Nat} (gs : List (Nat × Nat × Nat)) (v : Nat) (z : Fin (2 * m) → Bool) :
    nodeF m gs v z = (evalC (2 * m) gs)[v]!.testBit (rowOf m z) :=
  (evalC_testBit (rowOf_lt m z) gs v).symm

/-- Computable check: gates read earlier nodes; every table lies below `2^(2^n)` and is not
constant; tables are pairwise distinct up to complement (inputs included). -/
def redChk (n : Nat) (gs : List (Nat × Nat × Nat)) : Bool :=
  let T := evalC n gs
  let N := n + gs.length
  let cls := fun v => min T[v]! (full n ^^^ T[v]!)
  ((List.range gs.length).all fun i => gs[i]!.1 < n + i && gs[i]!.2.1 < n + i) &&
  ((List.range N).all fun v => (T[v]! &&& full n == T[v]!) && cls v != 0) &&
  ((List.range N).all fun a => (List.range N).all fun b => a == b || cls a != cls b)

section Red
variable {m : Nat} {gs : List (Nat × Nat × Nat)}

/-- Class of node `v` up to complement, as a table. -/
def cls (m : Nat) (gs : List (Nat × Nat × Nat)) (v : Nat) : Nat :=
  min (evalC (2 * m) gs)[v]! (full (2 * m) ^^^ (evalC (2 * m) gs)[v]!)

theorem red_facts (hred : redChk (2 * m) gs = true) :
    WF (2 * m) gs ∧
    (∀ v < 2 * m + gs.length, (evalC (2 * m) gs)[v]! &&& full (2 * m) = (evalC (2 * m) gs)[v]! ∧
        cls m gs v ≠ 0) ∧
    ∀ a < 2 * m + gs.length, ∀ b < 2 * m + gs.length, cls m gs a = cls m gs b → a = b := by
  have H := hred
  simp [redChk] at H
  obtain ⟨⟨h1, h2⟩, h3⟩ := H
  refine ⟨fun i h => by simpa [getElem!_def, h] using h1 i h, fun v hv => ⟨(h2 v hv).1, ?_⟩,
    fun a ha b hb e => (h3 a ha b hb).resolve_right (by simpa [cls] using e)⟩
  simp only [cls]
  rcases Nat.le_total (evalC (2 * m) gs)[v]! (full (2 * m) ^^^ (evalC (2 * m) gs)[v]!) with hle | hle
  · rw [Nat.min_eq_left hle]; exact (h2 v hv).2.1
  · rw [Nat.min_eq_right hle]; exact (h2 v hv).2.2

theorem tab_bit {v r : Nat} (hb : (evalC (2 * m) gs)[v]! &&& full (2 * m) = (evalC (2 * m) gs)[v]!)
    (hr : ¬ r < 2 ^ (2 * m)) : (evalC (2 * m) gs)[v]!.testBit r = false := by
  rw [← hb, Nat.testBit_and, full_testBit]; simp [hr]

theorem cls_eq_of_fun (hred : redChk (2 * m) gs = true) {u v : Nat} (hu : u < 2 * m + gs.length)
    (hv : v < 2 * m + gs.length) (d : Bool) (h : ∀ z, nodeF m gs v z = xor d (nodeF m gs u z)) :
    cls m gs v = cls m gs u := by
  obtain ⟨-, hb, -⟩ := red_facts hred
  have bits : ∀ r, r < 2 ^ (2 * m) →
      (evalC (2 * m) gs)[v]!.testBit r = xor d ((evalC (2 * m) gs)[u]!.testBit r) := by
    intro r hr
    have := h (zOf m r)
    rwa [nodeF_table, nodeF_table, rowOf_zOf hr] at this
  cases d
  · have e : (evalC (2 * m) gs)[v]! = (evalC (2 * m) gs)[u]! := by
      apply Nat.eq_of_testBit_eq; intro r
      by_cases hr : r < 2 ^ (2 * m)
      · simpa using bits r hr
      · rw [tab_bit (hb v hv).1 hr, tab_bit (hb u hu).1 hr]
    simp [cls, e]
  · have e : (evalC (2 * m) gs)[v]! = full (2 * m) ^^^ (evalC (2 * m) gs)[u]! := by
      apply Nat.eq_of_testBit_eq; intro r
      rw [Nat.testBit_xor, full_testBit]
      by_cases hr : r < 2 ^ (2 * m)
      · simpa [hr] using bits r hr
      · rw [tab_bit (hb v hv).1 hr, tab_bit (hb u hu).1 hr]; simp [hr]
    have e2 : full (2 * m) ^^^ (evalC (2 * m) gs)[v]! = (evalC (2 * m) gs)[u]! := by
      rw [e, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    simp only [cls, e2]
    rw [e, Nat.min_comm]

theorem cls_zero_of_const (hred : redChk (2 * m) gs = true) {v : Nat}
    (hv : v < 2 * m + gs.length) (d : Bool) (h : ∀ z, nodeF m gs v z = d) : cls m gs v = 0 := by
  obtain ⟨-, hb, -⟩ := red_facts hred
  have bits : ∀ r, r < 2 ^ (2 * m) → (evalC (2 * m) gs)[v]!.testBit r = d := by
    intro r hr
    have := h (zOf m r)
    rwa [nodeF_table, rowOf_zOf hr] at this
  cases d
  · have e : (evalC (2 * m) gs)[v]! = 0 := by
      apply Nat.eq_of_testBit_eq; intro r
      by_cases hr : r < 2 ^ (2 * m)
      · simpa using bits r hr
      · rw [tab_bit (hb v hv).1 hr]; simp
    simp [cls, e]
  · have e : (evalC (2 * m) gs)[v]! = full (2 * m) := by
      apply Nat.eq_of_testBit_eq; intro r
      rw [full_testBit]
      by_cases hr : r < 2 ^ (2 * m)
      · simpa [hr] using bits r hr
      · rw [tab_bit (hb v hv).1 hr]; simp [hr]
    simp [cls, e]

/-- Complement flag of node `v` (its value at the all-zero input). -/
def cf (m : Nat) (gs : List (Nat × Nat × Nat)) (v : Nat) : Bool := nodeF m gs v (fun _ => false)

/-- Normalised gate functions. -/
def gD (m : Nat) (gs : List (Nat × Nat × Nat)) (i : Nat) : BF (2 * m) :=
  fun z => xor (cf m gs (2 * m + i)) (nodeF m gs (2 * m + i) z)

def flagOf (m : Nat) (gs : List (Nat × Nat × Nat)) (a : Nat) : Bool :=
  if a < 2 * m then false else cf m gs a

/-- The wire seen by a gate: an input literal or a normalised earlier gate. -/
def wireD (m : Nat) (gs : List (Nat × Nat × Nat)) (a : Nat) : BF (2 * m) :=
  if a < 2 * m then nodeF m gs a else gD m gs (a - 2 * m)

def UD (m : Nat) (gs : List (Nat × Nat × Nat)) (i : Nat) : BF (2 * m) := wireD m gs gs[i]!.1
def VD (m : Nat) (gs : List (Nat × Nat × Nat)) (i : Nat) : BF (2 * m) := wireD m gs gs[i]!.2.1

def opD (m : Nat) (gs : List (Nat × Nat × Nat)) (i : Nat) : Bool → Bool → Bool := fun x y =>
  xor (cf m gs (2 * m + i))
    (ttBit gs[i]!.2.2 (xor x (flagOf m gs gs[i]!.1)) (xor y (flagOf m gs gs[i]!.2.1)))

/-- The family of the circuit (raw gate functions). -/
def SD (m : Nat) (gs : List (Nat × Nat × Nat)) : Finset (BF (2 * m)) :=
  ((List.range gs.length).map fun i => nodeF m gs (2 * m + i)).toFinset

theorem nodeF_wire (m : Nat) (gs : List (Nat × Nat × Nat)) (a : Nat) (z : Fin (2 * m) → Bool) :
    nodeF m gs a z = xor (flagOf m gs a) (wireD m gs a z) := by
  unfold flagOf wireD gD
  split_ifs with h
  · simp
  · rw [show 2 * m + (a - 2 * m) = a by omega]; simp

theorem triv_input {m : Nat} {gs : List (Nat × Nat × Nat)} (hwf : WF (2 * m) gs) {a : Nat}
    (ha : a < 2 * m) : Triv (nodeF m gs a) := by
  rw [nodeF_input hwf ha]
  refine Or.inr ⟨pos ⟨a % 2, by omega⟩ ⟨a / 2, by omega⟩, false, ?_⟩
  funext z; simp [zb, show a / 2 < m by omega]

theorem norm_nodeF (m : Nat) (gs : List (Nat × Nat × Nat)) (i : Nat) :
    norm (nodeF m gs (2 * m + i)) = gD m gs i := by
  unfold norm gD cf
  split_ifs with h <;> funext z <;> simp [h]

theorem der_of_red (hred : redChk (2 * m) gs = true) :
    Theta.Der (SD m gs) gs.length (gD m gs) (opD m gs) (UD m gs) (VD m gs) := by
  obtain ⟨hwf, hb, hinj⟩ := red_facts hred
  have get : ∀ i (h : i < gs.length), gs[i]! = gs[i] := fun i h => by simp [h]
  -- a gate function equal to a literal or a constant contradicts reducedness
  have nt : ∀ i < gs.length, ¬Triv (gD m gs i) := by
    intro i hi hT
    rcases hT with ⟨b, hbz⟩ | ⟨p, b, hp⟩
    · have := cls_zero_of_const hred (v := 2 * m + i) (by omega) (xor (cf m gs (2 * m + i)) b)
        (fun z => by have := congrFun hbz z; simp only [gD] at this; rw [← this]; simp)
      exact (hb _ (by omega)).2 this
    · obtain ⟨i', l, rfl⟩ := pos_surjective p
      have hl : 2 * (l : Nat) + i' < 2 * m := by omega
      have e := cls_eq_of_fun hred (u := 2 * l + i') (v := 2 * m + i) (by omega) (by omega)
        (xor (cf m gs (2 * m + i)) b) (fun z => by
          have h1 := congrFun hp z
          simp only [gD] at h1
          have hz : nodeF m gs (2 * l + i') z = z (pos i' l) := by
            rw [nodeF_input hwf hl]; exact zb_pos m z i' l
          rw [hz]
          rw [show nodeF m gs (2 * m + i) z = xor (cf m gs (2 * m + i)) (xor b (z (pos i' l))) by
            rw [← h1]; simp]
          simp)
      have := hinj _ (by omega) _ (by omega) e
      omega
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, nt, fun i hi => ?_, fun i hi j hj e => ?_,
    fun f hf hfT => ?_, fun i hi => ?_⟩
  · -- gate
    funext z
    have hg := congrFun (nodeF_gate hwf hi) z
    simp only [gD, opD, UD, VD, get i hi]
    rw [hg, nodeF_wire m gs gs[i].1 z, nodeF_wire m gs gs[i].2.1 z]
    rw [Bool.xor_comm (flagOf m gs gs[i].1), Bool.xor_comm (flagOf m gs gs[i].2.1)]
  · -- left wire
    unfold UD wireD
    rw [get i hi]
    split_ifs with ha
    · exact Or.inl (triv_input hwf ha)
    · exact Or.inr ⟨gs[i].1 - 2 * m, by have := (hwf i hi).1; omega, rfl⟩
  · -- right wire
    unfold VD wireD
    rw [get i hi]
    split_ifs with ha
    · exact Or.inl (triv_input hwf ha)
    · exact Or.inr ⟨gs[i].2.1 - 2 * m, by have := (hwf i hi).2; omega, rfl⟩
  · -- normalised
    simp [gD, cf]
  · -- injective
    have e2 := cls_eq_of_fun hred (u := 2 * m + j) (v := 2 * m + i) (by omega) (by omega)
      (xor (cf m gs (2 * m + i)) (cf m gs (2 * m + j))) (fun z => by
        have h1 := congrFun e z
        simp only [gD] at h1
        rw [show nodeF m gs (2 * m + i) z =
            xor (cf m gs (2 * m + i)) (xor (cf m gs (2 * m + j)) (nodeF m gs (2 * m + j) z)) by
          rw [← h1]; simp]
        simp)
    have := hinj _ (by omega) _ (by omega) e2
    omega
  · -- cover
    simp only [SD, List.mem_toFinset, List.mem_map, List.mem_range] at hf
    obtain ⟨i, hi, rfl⟩ := hf
    exact ⟨i, hi, norm_nodeF m gs i⟩
  · -- mem
    exact ⟨nodeF m gs (2 * m + i), by simp [SD]; exact ⟨i, hi, rfl⟩, norm_nodeF m gs i⟩

theorem sl_SD (hwf : WF (2 * m) gs) : SL (SD m gs) := by
  have key : ∀ k ≤ gs.length, SL (((List.range k).map fun i => nodeF m gs (2 * m + i)).toFinset) := by
    intro k
    induction k with
    | zero => intro _; simpa using (SL.empty (n := 2 * m))
    | succ k ih =>
      intro hk
      have hk' : k < gs.length := by omega
      rw [List.range_succ, List.map_append, List.toFinset_append]
      simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
      rw [Finset.union_comm, ← Finset.insert_eq, nodeF_gate hwf hk']
      have wire : ∀ a, a < 2 * m + k → IsWire (((List.range k).map fun i => nodeF m gs (2 * m + i)).toFinset)
          (nodeF m gs a) := by
        intro a ha
        by_cases h : a < 2 * m
        · refine Or.inl (Or.inr ⟨pos ⟨a % 2, by omega⟩ ⟨a / 2, by omega⟩, ?_⟩)
          rw [nodeF_input hwf h]; funext z; simp [zb, show a / 2 < m by omega]
        · refine Or.inr ?_
          simp only [List.mem_toFinset, List.mem_map, List.mem_range]
          exact ⟨a - 2 * m, by omega, by rw [show 2 * m + (a - 2 * m) = a by omega]⟩
      exact SL.step _ _ _ (ih (by omega)) (wire _ (hwf k hk').1) (wire _ (hwf k hk').2)
  exact key _ le_rfl

end Red

/-- Table form of `LocalDegen` for gate `i` under the tie at pair `j`, constant `false`. -/
def degAtIdx (n : Nat) (gs : List (Nat × Nat × Nat)) (j i : Nat) : Bool :=
  let T := evalC n gs
  let M := tieMask n j false
  let x := T[gs[i]!.1]!
  let y := T[gs[i]!.2.1]!
  constOn M x || constOn M y || ((x ^^^ y) &&& M == 0) || ((x ^^^ y) &&& M == M)

theorem tieMask_testBit (n j r : Nat) :
    (tieMask n j false).testBit r =
      decide (r < 2 ^ n ∧ r.testBit (2 * j) = false ∧ r.testBit (2 * j + 1) = false) := by
  unfold tieMask
  rw [testBit_foldl_set (fun r => ((r >>> (2 * j)) % 2 = 1) = (false = true) ∧
    ((r >>> (2 * j + 1)) % 2 = 1) = (false = true))]
  rw [testBit_eq_shift r (2 * j), testBit_eq_shift r (2 * j + 1)]
  simp only [Nat.zero_testBit, Bool.false_or, List.mem_range]
  by_cases h1 : (r >>> (2 * j)) % 2 = 1 <;> by_cases h2 : (r >>> (2 * j + 1)) % 2 = 1 <;> simp [h1, h2]

theorem tie_rows {w : Nat} (j : Fin (w + 2)) {r : Nat} (h0 : r.testBit (2 * j) = false)
    (h1 : r.testBit (2 * j + 1) = false) : ∃ z', embAt w j z' = zOf (w + 2) r := by
  refine ⟨ofKeys fun i k => r.testBit (2 * (j.succAbove k : Nat) + i), ?_⟩
  funext p
  obtain ⟨i, l, rfl⟩ := pos_surjective p
  cases l using Fin.succAboveCases j with
  | x =>
    simp only [embAt, embIns_same, zOf, ofKeys_pos]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with h | h <;> subst h <;> simp_all
  | p k => simp [embAt, zOf]

theorem constOn_of_bits {M t : Nat} {d : Bool} (h : ∀ r, M.testBit r = true → t.testBit r = d) :
    constOn M t = true := by
  unfold constOn
  cases d
  · have : t &&& M = 0 := by
      apply Nat.eq_of_testBit_eq; intro r
      rw [Nat.testBit_and]
      by_cases hm : M.testBit r <;> simp [hm, h r]
    simp [this]
  · have : t &&& M = M := by
      apply Nat.eq_of_testBit_eq; intro r
      rw [Nat.testBit_and]
      by_cases hm : M.testBit r <;> simp [hm, h r]
    simp [this]

theorem wire_table {m : Nat} (gs : List (Nat × Nat × Nat)) (a : Nat) {r : Nat}
    (hr : r < 2 ^ (2 * m)) : wireD m gs a (zOf m r) = xor (flagOf m gs a) ((evalC (2 * m) gs)[a]!.testBit r) := by
  have := nodeF_wire m gs a (zOf m r)
  rw [nodeF_table, rowOf_zOf hr] at this
  rw [this]; simp

theorem const_wire_table {w : Nat} (gs : List (Nat × Nat × Nat)) (j : Fin (w + 2)) (a : Nat)
    (hc : ∃ c, precomp (embAt w j) (wireD (w + 2) gs a) = fun _ => c) :
    constOn (tieMask (2 * (w + 2)) j false) (evalC (2 * (w + 2)) gs)[a]! = true := by
  obtain ⟨c, hc⟩ := hc
  apply constOn_of_bits (d := xor (flagOf (w + 2) gs a) c)
  intro r hm
  rw [tieMask_testBit] at hm
  simp only [decide_eq_true_eq] at hm
  obtain ⟨hr, h0, h1⟩ := hm
  obtain ⟨z', hz⟩ := tie_rows j h0 h1
  have := congrFun hc z'
  simp only [precomp, hz] at this
  rw [wire_table gs a hr] at this
  rw [← this]; simp

theorem eq_wire_table {w : Nat} (gs : List (Nat × Nat × Nat)) (j : Fin (w + 2)) (a b : Nat)
    (he : norm (precomp (embAt w j) (wireD (w + 2) gs a)) = norm (precomp (embAt w j) (wireD (w + 2) gs b))) :
    constOn (tieMask (2 * (w + 2)) j false)
      ((evalC (2 * (w + 2)) gs)[a]! ^^^ (evalC (2 * (w + 2)) gs)[b]!) = true := by
  obtain ⟨d, hd⟩ : ∃ d, ∀ z', wireD (w + 2) gs a (embAt w j z') = xor d (wireD (w + 2) gs b (embAt w j z')) := by
    rcases norm_eq_cases he with h | h
    · exact ⟨false, fun z' => by have := congrFun h z'; simp only [precomp] at this; simp [this]⟩
    · exact ⟨true, fun z' => by have := congrFun h z'; simp only [precomp] at this; simp [this]⟩
  apply constOn_of_bits (d := xor (xor (flagOf (w + 2) gs a) d) (flagOf (w + 2) gs b))
  intro r hm
  rw [tieMask_testBit] at hm
  simp only [decide_eq_true_eq] at hm
  obtain ⟨hr, h0, h1⟩ := hm
  obtain ⟨z', hz⟩ := tie_rows j h0 h1
  have := hd z'
  rw [hz, wire_table gs a hr, wire_table gs b hr] at this
  rw [Nat.testBit_xor]
  revert this
  cases flagOf (w + 2) gs a <;> cases flagOf (w + 2) gs b <;> cases d <;>
    cases (evalC (2 * (w + 2)) gs)[a]!.testBit r <;> cases (evalC (2 * (w + 2)) gs)[b]!.testBit r <;> simp

/-- **Bridge step (c), one direction.** A `LocalDegen` gate of the derivation `der_of_red` is
counted by the table test `degAtIdx`. -/
theorem degAtIdx_of_local {w : Nat} {gs : List (Nat × Nat × Nat)} (j : Fin (w + 2)) {i : Nat}
    (h : LocalDegen j (gD (w + 2) gs) (UD (w + 2) gs) (VD (w + 2) gs) i) :
    degAtIdx (2 * (w + 2)) gs j i = true := by
  have lit : ∀ (X : BF (2 * (w + 2))) (r : Fin 2) (b : Bool), X = (fun z => xor b (z (pos r j))) →
      ∃ c, precomp (embAt w j) X = fun _ => c := by
    rintro X r b rfl
    exact ⟨xor b false, by funext z; simp [precomp, embAt]⟩
  unfold degAtIdx
  simp only [Bool.or_eq_true]
  rcases h with ⟨r, b, hU | hV⟩ | ⟨l, -, hU | hV, hc⟩ | hm
  · exact Or.inl (Or.inl (Or.inl (const_wire_table gs j _ (lit _ r b hU))))
  · exact Or.inl (Or.inl (Or.inr (const_wire_table gs j _ (lit _ r b hV))))
  · exact Or.inl (Or.inl (Or.inl (const_wire_table gs j _ (by unfold UD at hU; rw [hU]; exact hc))))
  · exact Or.inl (Or.inl (Or.inr (const_wire_table gs j _ (by unfold VD at hV; rw [hV]; exact hc))))
  · have := eq_wire_table gs j _ _ hm
    unfold constOn at this
    simp only [Bool.or_eq_true, beq_iff_eq] at this
    rcases this with h0 | h1
    · exact Or.inl (Or.inr (beq_iff_eq.mpr h0))
    · exact Or.inr (beq_iff_eq.mpr h1)

/-- The dual gate table: `(x, y) ↦ ¬ tt (¬x, ¬y)`. -/
def dualTT (tt : Nat) : Nat :=
  (if ttBit tt true true then 0 else 1) + 2 * (if ttBit tt true false then 0 else 1) +
    4 * (if ttBit tt false true then 0 else 1) + 8 * (if ttBit tt false false then 0 else 1)

theorem ttBit_dualTT (tt : Nat) (x y : Bool) : ttBit (dualTT tt) x y = !ttBit tt (!x) (!y) := by
  unfold dualTT
  cases h1 : ttBit tt true true <;> cases h2 : ttBit tt true false <;>
    cases h3 : ttBit tt false true <;> cases h4 : ttBit tt false false <;>
    cases x <;> cases y <;> simp_all [ttBit] <;> decide

def dualGates (gs : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) :=
  gs.map fun g => (g.1, g.2.1, dualTT g.2.2)

theorem getElem_dualGates (gs : List (Nat × Nat × Nat)) (i : Nat) (h : i < gs.length) :
    (dualGates gs)[i]'(by simpa [dualGates] using h) = (gs[i].1, gs[i].2.1, dualTT gs[i].2.2) := by
  simp [dualGates]

theorem wf_dualGates {n : Nat} {gs : List (Nat × Nat × Nat)} (h : WF n gs) : WF n (dualGates gs) := by
  intro i hi
  simp only [dualGates, List.length_map] at hi
  simpa [dualGates] using h i hi

/-- Every node of the dual circuit computes the dual function. -/
theorem nodeF_dual {m : Nat} {gs : List (Nat × Nat × Nat)} (hwf : WF (2 * m) gs) :
    ∀ v, v < 2 * m + gs.length → nodeF m (dualGates gs) v = dual (nodeF m gs v) := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hv
    by_cases hin : v < 2 * m
    · rw [nodeF_input (wf_dualGates hwf) hin, nodeF_input hwf hin]
      funext z
      simp [dual, negIn, zb, show v / 2 < m by omega]
    · obtain ⟨i, rfl⟩ : ∃ i, v = 2 * m + i := ⟨v - 2 * m, by omega⟩
      have hi : i < gs.length := by omega
      have hi' : i < (dualGates gs).length := by simp [dualGates]; exact hi
      rw [nodeF_gate (wf_dualGates hwf) hi', nodeF_gate hwf hi]
      have ha := (hwf i hi).1
      have hb := (hwf i hi).2
      rw [getElem_dualGates gs i hi]
      dsimp only
      rw [ih _ (by omega) (by omega), ih _ (by omega) (by omega)]
      funext z
      simp only [dual, ttBit_dualTT, Bool.not_not]

theorem SD_dual {m : Nat} {gs : List (Nat × Nat × Nat)} (hwf : WF (2 * m) gs) :
    (SD m gs).image dual = SD m (dualGates gs) := by
  ext f
  simp only [SD, Finset.mem_image, List.mem_toFinset, List.mem_map, List.mem_range, dualGates,
    List.length_map]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, by rw [← nodeF_dual (gs := gs) hwf _ (by omega)]; rfl⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨nodeF m gs (2 * m + i), ⟨i, hi, rfl⟩, ?_⟩
    have := nodeF_dual (gs := gs) hwf (2 * m + i) (by omega)
    simp only [dualGates] at this
    exact this.symm

end SortVsCheck.CircTest

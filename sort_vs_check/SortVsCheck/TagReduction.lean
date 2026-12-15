module

public import SortVsCheck.JobCosts
public import SortVsCheck.Monotone

/-!
# The TAG reduction: a sorter of width `w + 2` does order and move at width `w`

Fix the two lowest bits of key `i` of a three-key sorter of width `w + 2` to the tag `i`
(`00, 01, 10`). The tagged keys `4 v_i + i` are distinct, so the circuit sorts them stably. Its
output then carries, on fixed wires and with zero extra gates (`restrict_circuit`):

* the sorting permutation, as the tag bits of each output key (`order_of_tag`);
* the stably sorted `w`-bit keys, as the upper bits (`move_of_tag`).

`TagSorts w C` (a circuit on `3w` inputs that sorts the tagged keys) is therefore the joint job
"order + move" at width `w`, with the order wires fixed canonically. Consequences:

* `tag_restrict`: every sorter of width `w + 2` (`w ≥ 1`) gives a `TagSorts w` circuit of no larger size;
* `sorter_ge_order`: a 6-wire order circuit of size `≤ SORT(3, w+2)`;
* `sorter_ge_check`: a checker of size `≤ SORT(3, w+2) + 2`, hence any checker lower bound `L(w)`
  gives `L(w) ≤ SORT(3, w+2) + 2` (`sorter_lower_of_checker_lower`); with today's `L = 3w - 1`.
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits

namespace Tag
open JobCosts

/-- Tagged input: key `i` is `x_i` followed by the two bits of `i`. -/
def tagIn (w : ℕ) (x : Fin (3 * w) → Bool) : Fin (3 * (w + 2)) → Bool :=
  ofKeys fun i : Fin 3 => (Fin.append (key x i) (binTag 2 i) : Fin (w + 2) → Bool)

theorem key_tagIn (w : ℕ) (x : Fin (3 * w) → Bool) (i : Fin 3) :
    key (tagIn w x) i = Fin.append (key x i) (binTag 2 i) := by
  simp [tagIn]

/-- The value of a tagged key. -/
def V {w : ℕ} (x : Fin (3 * w) → Bool) (i : Fin 3) : ℕ := val (key x i) * 4 + i

theorem val_key_tagIn (w : ℕ) (x : Fin (3 * w) → Bool) (i : Fin 3) :
    val (key (tagIn w x) i) = V x i := by
  rw [key_tagIn, val_append, val_binTag, V]
  have := i.isLt
  rw [Nat.mod_eq_of_lt (by norm_num; omega)]
  norm_num

/-- Every coordinate of the tagged input is a constant or an input bit. -/
theorem tagIn_atom (w : ℕ) (p : Fin (3 * (w + 2))) : Atom (fun x => tagIn w x p) := by
  obtain ⟨i, j, rfl⟩ := pos_surjective p
  simp only [tagIn, ofKeys_pos]
  induction j using Fin.addCases with
  | left j =>
    simp only [Fin.append_left]
    exact Or.inr ⟨pos i j, rfl⟩
  | right c =>
    simp only [Fin.append_right]
    exact Or.inl ⟨_, rfl⟩

/-- The six permutations of three elements. -/
theorem perm3 (π : Equiv.Perm (Fin 3)) :
    (π 0 = 0 ∧ π 1 = 1 ∧ π 2 = 2) ∨ (π 0 = 0 ∧ π 1 = 2 ∧ π 2 = 1) ∨
    (π 0 = 1 ∧ π 1 = 0 ∧ π 2 = 2) ∨ (π 0 = 1 ∧ π 1 = 2 ∧ π 2 = 0) ∨
    (π 0 = 2 ∧ π 1 = 0 ∧ π 2 = 1) ∨ (π 0 = 2 ∧ π 1 = 1 ∧ π 2 = 0) := by
  revert π; decide

/-- `π` lists the tagged keys of `x` in increasing order. -/
def StableOrd {w : ℕ} (x : Fin (3 * w) → Bool) (π : Equiv.Perm (Fin 3)) : Prop :=
  V x (π 0) ≤ V x (π 1) ∧ V x (π 1) ≤ V x (π 2)

/-- A sorted rearrangement of the tagged input lists the tagged keys in stable order. -/
theorem tag_order {w : ℕ} {x : Fin (3 * w) → Bool} {y : Fin (3 * (w + 2)) → Bool}
    (hR : Rearrangement (tagIn w x) y) (hS : SortedKeys y) :
    ∃ π : Equiv.Perm (Fin 3), (∀ r, key y r = key (tagIn w x) (π r)) ∧ StableOrd x π := by
  obtain ⟨π, hπ⟩ := hR
  refine ⟨π, hπ, ?_, ?_⟩
  · have := hS 0 1 (by decide)
    rwa [hπ, hπ, val_key_tagIn, val_key_tagIn] at this
  · have := hS 1 2 (by decide)
    rwa [hπ, hπ, val_key_tagIn, val_key_tagIn] at this

/-- **The joint job (order + move) at width `w`.** `C` sorts the tagged keys of its input. -/
def TagSorts (w : ℕ) (C : Circuit (fullSignature 2 Bool) (3 * w) (3 * (w + 2))) : Prop :=
  ∀ x, Rearrangement (tagIn w x) (C.eval B2 x) ∧ SortedKeys (C.eval B2 x)

/-- The order type is a function of the stable permutation. -/
theorem order3_of_stable {w : ℕ} {x x' : Fin (3 * w) → Bool} {π : Equiv.Perm (Fin 3)}
    (h : StableOrd x π) (h' : StableOrd x' π) : Order3 w x = Order3 w x' := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  funext k
  rcases perm3 π with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
    simp only [a, b, c, V] at h1 h2 h1' h2' <;> norm_num at h1 h2 h1' h2' <;>
    fin_cases k <;> simp only [Order3, LE3] <;> norm_num <;>
    exact ⟨fun _ => by omega, fun _ => by omega⟩

/-- The tag bits of output key `r` are the tag of the key placed there. -/
theorem tag_bit {w : ℕ} {x : Fin (3 * w) → Bool} {y : Fin (3 * (w + 2)) → Bool}
    {π : Equiv.Perm (Fin 3)} (hπ : ∀ r, key y r = key (tagIn w x) (π r)) (r : Fin 3) (t : Fin 2) :
    y (pos r (Fin.natAdd w t)) = binTag 2 (π r) t := by
  have := congrFun (hπ r) (Fin.natAdd w t)
  rw [key_tagIn, Fin.append_right] at this
  exact this

/-- The upper bits of output key `r` are the key placed there. -/
theorem up_bit {w : ℕ} {x : Fin (3 * w) → Bool} {y : Fin (3 * (w + 2)) → Bool}
    {π : Equiv.Perm (Fin 3)} (hπ : ∀ r, key y r = key (tagIn w x) (π r)) (r : Fin 3) (c : Fin w) :
    y (pos r (Fin.castAdd 2 c)) = key x (π r) c := by
  have := congrFun (hπ r) (Fin.castAdd 2 c)
  rw [key_tagIn, Fin.append_left] at this
  exact this

/-- The six tag wires. -/
def tagSel (w : ℕ) : Fin (3 * 2) → Fin (3 * (w + 2)) := fun p =>
  pos (finProdFinEquiv.symm p).1 (Fin.natAdd w (finProdFinEquiv.symm p).2)

/-- The `3w` upper wires. -/
def upSel (w : ℕ) : Fin (3 * w) → Fin (3 * (w + 2)) := fun p =>
  pos (finProdFinEquiv.symm p).1 (Fin.castAdd 2 (finProdFinEquiv.symm p).2)

theorem tagSel_pos (w : ℕ) (r : Fin 3) (t : Fin 2) : tagSel w (pos r t) = pos r (Fin.natAdd w t) := by
  simp [tagSel, pos_eq]

theorem upSel_pos (w : ℕ) (r : Fin 3) (c : Fin w) : upSel w (pos r c) = pos r (Fin.castAdd 2 c) := by
  simp [upSel, pos_eq]

theorem binTag_two_inj {a b : Fin 3} (h : binTag 2 a = binTag 2 b) : a = b := by
  have e := congrArg val h
  rw [val_binTag, val_binTag] at e
  have := a.isLt; have := b.isLt
  exact Fin.ext (by rwa [Nat.mod_eq_of_lt (by norm_num; omega), Nat.mod_eq_of_lt (by norm_num; omega)] at e)

/-- **(1) Order.** The six tag wires of a `TagSorts` circuit determine the order type. -/
theorem order_of_tag {w : ℕ} {C : Circuit (fullSignature 2 Bool) (3 * w) (3 * (w + 2))}
    (hC : TagSorts w C) : DeterminesOrder w (C.comapOutputs (tagSel w)) := by
  intro x x' hxx
  obtain ⟨π, hπ, hs⟩ := tag_order (hC x).1 (hC x).2
  obtain ⟨π', hπ', hs'⟩ := tag_order (hC x').1 (hC x').2
  have e : π = π' := by
    refine Equiv.ext fun r => binTag_two_inj (funext fun t => ?_)
    have := congrFun hxx (pos r t)
    simp only [Circuit.eval_comapOutputs, Function.comp_apply, tagSel_pos] at this
    rw [← tag_bit hπ r t, ← tag_bit hπ' r t, this]
  subst e
  exact order3_of_stable hs hs'

/-- **(3) Move.** The upper wires of a `TagSorts` circuit sort the `w`-bit keys. -/
theorem move_of_tag {w : ℕ} {C : Circuit (fullSignature 2 Bool) (3 * w) (3 * (w + 2))}
    (hC : TagSorts w C) : Sorts B2 (C.comapOutputs (upSel w)) := by
  intro x
  obtain ⟨π, hπ, h1, h2⟩ := tag_order (hC x).1 (hC x).2
  have hk : ∀ r, key ((C.comapOutputs (upSel w)).eval B2 x) r = key x (π r) := by
    intro r; funext c
    simp only [key, Circuit.eval_comapOutputs, Function.comp_apply, upSel_pos]
    exact up_bit hπ r c
  refine ⟨⟨π, hk⟩, fun r s hrs => ?_⟩
  rw [hk, hk]
  simp only [V] at h1 h2
  have b0 := (π 0).isLt; have b1 := (π 1).isLt; have b2 := (π 2).isLt
  fin_cases r <;> fin_cases s <;> simp at hrs ⊢ <;> omega

/-! ### (2) The checker: two gates on three tag wires -/

/-- A `B₂` gate applying `f` to wires `a` and `b`. -/
def g2 {n s : ℕ} (f : Bool → Bool → Bool) (a b : Wire n s) : Line (fullSignature 2 Bool) n s :=
  ⟨.fn fun v => f (v 0) (v 1), fun k => if k.val = 0 then a else b⟩

/-- `¬u ∧ ¬v ∧ z`, two gates. -/
def dec3 : Circuit (fullSignature 2 Bool) 3 1 :=
  ⟨Program.empty
    |>.gate (g2 (fun a b => !a && !b) (.input 0) (.input 1))
    |>.gate (g2 (fun a b => a && b) (.gate 0) (.input 2)),
    fun _ => .gate 1⟩

theorem dec3_eval : ∀ v : Fin 3 → Bool, dec3.eval B2 v 0 = (!v 0 && !v 1 && v 2) := by
  decide +kernel

theorem dec3_size : dec3.size = 2 := rfl

/-- The tag wires read by the checker: both tag bits of rank 0, the low tag bit of rank 1. -/
def sel3 (w : ℕ) : Fin 3 → Fin (3 * (w + 2)) :=
  ![pos 0 (Fin.natAdd w 0), pos 0 (Fin.natAdd w 1), pos 1 (Fin.natAdd w 1)]

/-- The checker built from a `TagSorts` circuit. -/
def checkOfTag {w : ℕ} (C : Circuit (fullSignature 2 Bool) (3 * w) (3 * (w + 2))) :
    Circuit (fullSignature 2 Bool) (3 * w) 1 :=
  (dec3.mapInputs (sel3 w)).comp C

theorem checkOfTag_size {w : ℕ} (C : Circuit (fullSignature 2 Bool) (3 * w) (3 * (w + 2))) :
    (checkOfTag C).size = C.size + 2 := rfl

theorem sorted3_iff {w : ℕ} (x : Fin (3 * w) → Bool) :
    SortedKeys x ↔ val (key x 0) ≤ val (key x 1) ∧ val (key x 1) ≤ val (key x 2) := by
  constructor
  · intro h; exact ⟨h 0 1 (by decide), h 1 2 (by decide)⟩
  · rintro ⟨h1, h2⟩ i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega

theorem bt00 : binTag 2 0 0 = false := by decide
theorem bt01 : binTag 2 0 1 = false := by decide
theorem bt10 : binTag 2 1 0 = false := by decide
theorem bt11 : binTag 2 1 1 = true := by decide
theorem bt20 : binTag 2 2 0 = true := by decide
theorem bt21 : binTag 2 2 1 = false := by decide

/-- **(2) Check.** A `TagSorts` circuit plus two gates checks sortedness at width `w`. -/
theorem check_of_tag {w : ℕ} {C : Circuit (fullSignature 2 Bool) (3 * w) (3 * (w + 2))}
    (hC : TagSorts w C) : ChecksSorted B2 (checkOfTag C) := by
  intro x
  obtain ⟨π, hπ, h1, h2⟩ := tag_order (hC x).1 (hC x).2
  have e : (checkOfTag C).eval B2 x 0 =
      (!binTag 2 (π 0) 0 && !binTag 2 (π 0) 1 && binTag 2 (π 1) 1) := by
    rw [checkOfTag, Circuit.eval_comp, Circuit.eval_mapInputs, dec3_eval]
    simp only [Function.comp_apply, sel3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [tag_bit hπ, tag_bit hπ, tag_bit hπ]
  rw [e, sorted3_iff]
  rcases perm3 π with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
    simp [a, b, c, V, bt00, bt01, bt11, bt20, bt21, bt10] at h1 h2 ⊢ <;> first | omega | (constructor <;> omega)

/-! ### The restriction -/

/-- All-false input. -/
def y0 (w : ℕ) : Fin (3 * w) → Bool := fun _ => false
/-- Key 0 all ones, keys 1, 2 zero. -/
def yA (w : ℕ) : Fin (3 * w) → Bool := ofKeys fun i _ => decide (i = 0)
/-- Keys 0, 1 all ones, key 2 zero. -/
def yB (w : ℕ) : Fin (3 * w) → Bool := ofKeys fun i _ => decide (i ≠ 2)

theorem key_y0 (w : ℕ) (i : Fin 3) : val (key (y0 w) i) = 0 := val_const_false

theorem key_yA (w : ℕ) (i : Fin 3) : val (key (yA w) i) = if i = 0 then 2 ^ w - 1 else 0 := by
  have := val_const_true w
  simp only [yA, key_ofKeys]
  split_ifs with h <;> simp [h, val_const_false] <;> omega

theorem key_yB (w : ℕ) (i : Fin 3) : val (key (yB w) i) = if i ≠ 2 then 2 ^ w - 1 else 0 := by
  have := val_const_true w
  simp only [yB, key_ofKeys]
  split_ifs with h <;> simp [h, val_const_false] <;> omega

theorem stable_y0 {w : ℕ} {π : Equiv.Perm (Fin 3)} (h : StableOrd (y0 w) π) :
    π 0 = 0 ∧ π 1 = 1 ∧ π 2 = 2 := by
  obtain ⟨h1, h2⟩ := h
  rcases perm3 π with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
    simp [a, b, c, V, key_y0] at h1 h2 ⊢ <;> omega

theorem stable_yA {w : ℕ} (hw : 1 ≤ w) {π : Equiv.Perm (Fin 3)} (h : StableOrd (yA w) π) :
    π 0 = 1 ∧ π 1 = 2 ∧ π 2 = 0 := by
  obtain ⟨h1, h2⟩ := h
  have : 2 ≤ 2 ^ w := by calc 2 = 2 ^ 1 := rfl
                            _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  rcases perm3 π with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
    simp [a, b, c, V, key_yA] at h1 h2 ⊢ <;> omega

theorem stable_yB {w : ℕ} (hw : 1 ≤ w) {π : Equiv.Perm (Fin 3)} (h : StableOrd (yB w) π) :
    π 0 = 2 ∧ π 1 = 0 ∧ π 2 = 1 := by
  obtain ⟨h1, h2⟩ := h
  have : 2 ≤ 2 ^ w := by calc 2 = 2 ^ 1 := rfl
                            _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  rcases perm3 π with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
    simp [a, b, c, V, key_yB] at h1 h2 ⊢ <;> omega

theorem tag_distinct : ∀ (r : Fin 3) (t : Fin 2) (b : Bool),
    binTag 2 ((![0, 1, 2] : Fin 3 → Fin 3) r) t ≠ b ∨
    binTag 2 ((![1, 2, 0] : Fin 3 → Fin 3) r) t ≠ b ∨
    binTag 2 ((![2, 0, 1] : Fin 3 → Fin 3) r) t ≠ b := by
  decide

/-- Restricting a sorter of width `w + 2` to the tagged inputs: every output stays nonconstant. -/
theorem tag_nonconst {w : ℕ} (hw : 1 ≤ w)
    {C : Circuit (fullSignature 2 Bool) (3 * (w + 2)) (3 * (w + 2))} (hC : Sorts B2 C)
    (j : Fin (3 * (w + 2))) (b : Bool) : ∃ y, C.eval B2 (tagIn w y) j ≠ b := by
  have ord := fun y => tag_order (hC (tagIn w y)).1 (hC (tagIn w y)).2
  obtain ⟨r, c, rfl⟩ := pos_surjective j
  induction c using Fin.addCases with
  | left c =>
    refine ⟨fun _ => !b, ?_⟩
    obtain ⟨π, hπ, -⟩ := ord (fun _ => !b)
    rw [up_bit hπ]
    cases b <;> simp [key]
  | right t =>
    obtain ⟨π0, h0, s0⟩ := ord (y0 w)
    obtain ⟨πA, hA, sA⟩ := ord (yA w)
    obtain ⟨πB, hB, sB⟩ := ord (yB w)
    have e0 : ∀ r, π0 r = (![0, 1, 2] : Fin 3 → Fin 3) r := by
      obtain ⟨a, b, c⟩ := stable_y0 s0; intro r; fin_cases r <;> simp [a, b, c]
    have eA : ∀ r, πA r = (![1, 2, 0] : Fin 3 → Fin 3) r := by
      obtain ⟨a, b, c⟩ := stable_yA hw sA; intro r; fin_cases r <;> simp [a, b, c]
    have eB : ∀ r, πB r = (![2, 0, 1] : Fin 3 → Fin 3) r := by
      obtain ⟨a, b, c⟩ := stable_yB hw sB; intro r; fin_cases r <;> simp [a, b, c]
    rcases tag_distinct r t b with h | h | h
    · exact ⟨y0 w, by rw [tag_bit h0, e0]; exact h⟩
    · exact ⟨yA w, by rw [tag_bit hA, eA]; exact h⟩
    · exact ⟨yB w, by rw [tag_bit hB, eB]; exact h⟩

/-- **The TAG reduction.** Every sorter of width `w + 2` (`w ≥ 1`) restricts, with no extra gates,
to a circuit doing the joint job (order + move) at width `w`. -/
theorem tag_restrict {w : ℕ} (hw : 1 ≤ w)
    (C : Circuit (fullSignature 2 Bool) (3 * (w + 2)) (3 * (w + 2))) (hC : Sorts B2 C) :
    ∃ C' : Circuit (fullSignature 2 Bool) (3 * w) (3 * (w + 2)), C'.size ≤ C.size ∧ TagSorts w C' := by
  obtain ⟨C', hs, hev⟩ := restrict_circuit (tagIn w) (tagIn_atom w) C id
    (fun j b => tag_nonconst hw hC j b)
  refine ⟨C', hs, fun x => ?_⟩
  have e : C'.eval B2 x = C.eval B2 (tagIn w x) := funext fun j => hev x j
  rw [e]; exact hC _

/-- **(1)** SORT(3, w+2) ≥ a six-wire circuit determining the order type at width `w`. -/
theorem sorter_ge_order {w : ℕ} (hw : 1 ≤ w)
    (C : Circuit (fullSignature 2 Bool) (3 * (w + 2)) (3 * (w + 2))) (hC : Sorts B2 C) :
    ∃ D : Circuit (fullSignature 2 Bool) (3 * w) (3 * 2), DeterminesOrder w D ∧ D.size ≤ C.size := by
  obtain ⟨C', hs, hT⟩ := tag_restrict hw C hC
  exact ⟨C'.comapOutputs (tagSel w), order_of_tag hT, hs⟩

/-- **(2)** CHECK(3, w) ≤ SORT(3, w+2) + 2. -/
theorem sorter_ge_check {w : ℕ} (hw : 1 ≤ w)
    (C : Circuit (fullSignature 2 Bool) (3 * (w + 2)) (3 * (w + 2))) (hC : Sorts B2 C) :
    ∃ K : Circuit (fullSignature 2 Bool) (3 * w) 1, ChecksSorted B2 K ∧ K.size ≤ C.size + 2 := by
  obtain ⟨C', hs, hT⟩ := tag_restrict hw C hC
  exact ⟨checkOfTag C', check_of_tag hT, by rw [checkOfTag_size]; omega⟩

/-- **(3)** The restricted circuit does both jobs at once: its six tag wires determine the order
type and its upper wires sort the `w`-bit keys. -/
theorem sorter_ge_joint {w : ℕ} (hw : 1 ≤ w)
    (C : Circuit (fullSignature 2 Bool) (3 * (w + 2)) (3 * (w + 2))) (hC : Sorts B2 C) :
    ∃ C' : Circuit (fullSignature 2 Bool) (3 * w) (3 * (w + 2)), C'.size ≤ C.size ∧
      DeterminesOrder w (C'.comapOutputs (tagSel w)) ∧ Sorts B2 (C'.comapOutputs (upSel w)) := by
  obtain ⟨C', hs, hT⟩ := tag_restrict hw C hC
  exact ⟨C', hs, order_of_tag hT, move_of_tag hT⟩

/-- Any checker lower bound transfers to sorters two bits wider, minus two. -/
theorem sorter_lower_of_checker_lower {w L : ℕ} (hw : 1 ≤ w)
    (hL : ∀ K : Circuit (fullSignature 2 Bool) (3 * w) 1, ChecksSorted B2 K → L ≤ K.size)
    (C : Circuit (fullSignature 2 Bool) (3 * (w + 2)) (3 * (w + 2))) (hC : Sorts B2 C) :
    L ≤ C.size + 2 := by
  obtain ⟨K, hK, hs⟩ := sorter_ge_check hw C hC
  exact (hL K hK).trans hs

/-- Instance with today's checker bound `3w - 1` (numerically weaker than the `7w` sorter bound). -/
theorem sorter_ge_check_today {w : ℕ} (hw : 1 ≤ w)
    (C : Circuit (fullSignature 2 Bool) (3 * (w + 2)) (3 * (w + 2))) (hC : Sorts B2 C) :
    3 * w - 1 ≤ C.size + 2 :=
  sorter_lower_of_checker_lower hw (fun K hK => job3_lower K hK) C hC

end Tag
end SortVsCheck

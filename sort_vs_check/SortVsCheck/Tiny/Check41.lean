module

public import SortVsCheck.CheckerExact

/-!
# Four one-bit keys: a checker needs at least `5 = 2 * 4 - 3` gates

`oneBitCheckerTarget_four : OneBitCheckerTarget 4`.

Method: a verified exhaustive search.  Function tables on four variables are 16-bit numbers
(`D n` decodes a number into a Boolean function); a straight-line family with `N S` classes is
turned into a chain of at most `N S` numbers, each obtained from the earlier ones by one
two-input gate (`ChainFrom`).  A kernel-checked search (`decide +kernel`, no `native_decide`)
shows that the table of `srt_4` is not the last element of any chain of at most four gates.
-/

@[expose] public section

namespace SortVsCheck
namespace Check41

/-! ## Part 1: tables as numbers and the search -/

/-- Normal form of a 16-bit table under complement: the table with bit `0` clear. -/
def nrm (t : Nat) : Nat := cond (Nat.beq (t % 2) 1) (t ^^^ 65535) t

/-- The normalised table of `srt_4`. -/
def nf : Nat := 12030

/-- The tables of the four variables. -/
def vars : List Nat := [43690, 52428, 61680, 65280]

/-- The normalised functions obtained by one two-input gate on tables `u`, `v`. -/
def pairC (u v : Nat) : List Nat :=
  [nrm (u &&& v), nrm (u &&& (v ^^^ 65535)), nrm ((u ^^^ 65535) &&& v),
   nrm ((u ^^^ 65535) &&& (v ^^^ 65535)), nrm (u ^^^ v)]

def pairsU (u : Nat) : List Nat → List Nat
  | [] => []
  | v :: W => pairC u v ++ pairsU u W

/-- All gate outputs on pairs of distinct positions of `W`. -/
def allPairs : List Nat → List Nat
  | [] => []
  | u :: W => pairsU u W ++ allPairs W

def memb (c : Nat) : List Nat → Bool
  | [] => false
  | a :: l => Nat.beq a c || memb c l

def allB (p : Nat → Bool) : List Nat → Bool
  | [] => true
  | a :: l => p a && allB p l

theorem beq_iff {a b : Nat} : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl _⟩

theorem memb_iff (c : Nat) (l : List Nat) : memb c l = true ↔ c ∈ l := by
  induction l with
  | nil => simp [memb]
  | cons a l ih =>
    simp only [memb, Bool.or_eq_true, ih, beq_iff, List.mem_cons]
    constructor <;> rintro (h | h) <;> [exact Or.inl h.symm; exact Or.inr h; exact Or.inl h.symm; exact Or.inr h]

theorem allB_iff (p : Nat → Bool) (l : List Nat) : allB p l = true ↔ ∀ a ∈ l, p a = true := by
  induction l with
  | nil => simp [allB]
  | cons a l ih => simp [allB, ih]

theorem mem_pairsU {c u : Nat} {W : List Nat} :
    c ∈ pairsU u W ↔ ∃ v ∈ W, c ∈ pairC u v := by
  induction W with
  | nil => simp [pairsU]
  | cons v W ih => simp [pairsU, ih]

theorem mem_allPairs_cons {c u : Nat} {W : List Nat} :
    c ∈ allPairs (u :: W) ↔ (∃ v ∈ W, c ∈ pairC u v) ∨ c ∈ allPairs W := by
  simp [allPairs, mem_pairsU]

theorem mem_allPairs_snoc {c x : Nat} {W : List Nat} :
    c ∈ allPairs (W ++ [x]) ↔ c ∈ allPairs W ∨ ∃ w ∈ W, c ∈ pairC w x := by
  induction W with
  | nil => simp [allPairs, pairsU]
  | cons u W ih =>
    rw [List.cons_append, mem_allPairs_cons, ih, mem_allPairs_cons]
    constructor
    · rintro (⟨v, hv, h⟩ | h | ⟨w, hw, h⟩)
      · rcases List.mem_append.1 hv with hv | hv
        · exact Or.inl (Or.inl ⟨v, hv, h⟩)
        · rw [List.mem_singleton] at hv; subst hv
          exact Or.inr ⟨u, List.mem_cons_self .., h⟩
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw, h⟩
    · rintro ((⟨v, hv, h⟩ | h) | ⟨w, hw, h⟩)
      · exact Or.inl ⟨v, List.mem_append_left _ hv, h⟩
      · exact Or.inr (Or.inl h)
      · rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl ⟨x, by simp, h⟩
        · exact Or.inr (Or.inr ⟨w, hw, h⟩)


/-! ### Numeric facts -/

theorem M_eq : (65535 : Nat) = 2 ^ 16 - 1 := by norm_num

theorem M_lt : (65535 : Nat) < 2 ^ 16 := by norm_num

theorem testBit_M (i : Nat) : (65535 : Nat).testBit i = decide (i < 16) := by
  rw [M_eq, Nat.testBit_two_pow_sub_one]

theorem nrm_cases (t : Nat) : nrm t = t ∨ nrm t = t ^^^ 65535 := by
  unfold nrm; cases Nat.beq (t % 2) 1 <;> simp

theorem nrm_even (t : Nat) : nrm t % 2 = 0 := by
  unfold nrm
  by_cases h : t % 2 = 1
  · have hb : Nat.beq (t % 2) 1 = true := beq_iff.2 h
    rw [hb]; simp only [Bool.cond_true]
    have h0 : (t ^^^ 65535).testBit 0 = false := by
      rw [Nat.testBit_xor, testBit_M, Nat.testBit_zero]; simp [h]
    rw [Nat.testBit_zero] at h0
    have := Nat.mod_lt (t ^^^ 65535) (by norm_num : 0 < 2)
    have h1 : ¬ ((t ^^^ 65535) % 2 = 1) := by simpa using h0
    omega
  · have hb : Nat.beq (t % 2) 1 = false := by
      cases hb : Nat.beq (t % 2) 1
      · rfl
      · exact absurd (beq_iff.1 hb) h
    rw [hb]; simp only [Bool.cond_false]; omega

theorem nrm_of_even {t : Nat} (h : t % 2 = 0) : nrm t = t := by
  unfold nrm
  have hb : Nat.beq (t % 2) 1 = false := by
    cases hb : Nat.beq (t % 2) 1
    · rfl
    · have := beq_iff.1 hb; omega
  rw [hb]; rfl

theorem xor_M_lt {t : Nat} (h : t < 65536) : t ^^^ 65535 < 65536 :=
  Nat.xor_lt_two_pow (n := 16) (by simpa using h) M_lt

theorem nrm_lt {t : Nat} (h : t < 65536) : nrm t < 65536 := by
  rcases nrm_cases t with e | e <;> rw [e]
  · exact h
  · exact xor_M_lt h

theorem and_lt {u v : Nat} (hv : v < 65536) : u &&& v < 65536 :=
  Nat.and_lt_two_pow u (n := 16) (by simpa using hv)

theorem pairC_prop {u v : Nat} (hu : u < 65536) (hv : v < 65536) :
    ∀ c ∈ pairC u v, c % 2 = 0 ∧ c < 65536 := by
  intro c hc
  simp only [pairC, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> refine ⟨nrm_even _, nrm_lt ?_⟩
  · exact and_lt hv
  · exact and_lt (xor_M_lt hv)
  · exact and_lt hv
  · exact and_lt (xor_M_lt hv)
  · exact Nat.xor_lt_two_pow (n := 16) (by simpa using hu) (by simpa using hv)

theorem allPairs_prop : ∀ (W : List Nat), (∀ w ∈ W, w < 65536) →
    ∀ c ∈ allPairs W, c % 2 = 0 ∧ c < 65536
  | [], _, c, hc => by simp [allPairs] at hc
  | u :: W, hW, c, hc => by
    rcases mem_allPairs_cons.1 hc with ⟨v, hv, h⟩ | h
    · exact pairC_prop (hW u (List.mem_cons_self ..)) (hW v (List.mem_cons_of_mem _ hv)) c h
    · exact allPairs_prop W (fun w hw => hW w (List.mem_cons_of_mem _ hw)) c h

theorem pairC_comm {p q c : Nat} (h : c ∈ pairC p q) : c ∈ pairC q p := by
  simp only [pairC, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by rw [Nat.and_comm])
  · exact Or.inr (Or.inr (Or.inl (by rw [Nat.and_comm])))
  · exact Or.inr (Or.inl (by rw [Nat.and_comm]))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [Nat.and_comm]))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [Nat.xor_comm]))))

theorem mem_allPairs_of : ∀ (W : List Nat) {p q c : Nat}, p ∈ W → q ∈ W → p ≠ q →
    c ∈ pairC p q → c ∈ allPairs W
  | [], _, _, _, hp, _, _, _ => by simp at hp
  | u :: W, p, q, c, hp, hq, hpq, h => by
    rw [mem_allPairs_cons]
    rcases List.mem_cons.1 hp with hpu | hpW
    · rcases List.mem_cons.1 hq with hqu | hqW
      · exact absurd (hpu.trans hqu.symm) hpq
      · subst hpu; exact Or.inl ⟨q, hqW, h⟩
    · rcases List.mem_cons.1 hq with hqu | hqW
      · subst hqu; exact Or.inl ⟨p, hpW, pairC_comm h⟩
      · exact Or.inr (mem_allPairs_of W hpW hqW hpq h)


theorem memb_false_iff (c : Nat) (l : List Nat) : memb c l = false ↔ c ∉ l := by
  rw [← memb_iff]; simp

theorem even_of_testBit {x : Nat} (h : x.testBit 0 = false) : x % 2 = 0 := by
  rw [Nat.testBit_zero] at h
  have h1 : ¬ (x % 2 = 1) := by simpa using h
  omega

theorem xor_even {a b : Nat} (ha : a % 2 = 0) (hb : b % 2 = 0) : (a ^^^ b) % 2 = 0 := by
  apply even_of_testBit
  rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero]; simp [ha, hb]

/-! ### The search -/

def covBy (x F : Nat) : Bool := Nat.beq (F &&& (x ^^^ 65535)) 0

def cover (w : Nat) : Bool :=
  covBy w nf || covBy w (nf ^^^ 65535) || covBy (w ^^^ 65535) nf ||
    covBy (w ^^^ 65535) (nf ^^^ 65535)

/-- The check after two gates `W = vars ++ [a, b]`: `nf` is neither a third gate, nor the
fourth gate reading the third. -/
def bnode (W : List Nat) : Bool :=
  let C := allPairs W
  !memb nf C && allB (fun w => !memb (nf ^^^ w) C &&
     (!cover w || allB (fun c => !memb nf (pairC w c)) C)) W

theorem covBy_of {A B X F : Nat} (hA : A < 65536) (hX : X = A &&& B) (hF : X = F) :
    covBy A F = true := by
  unfold covBy
  apply beq_iff.2
  apply Nat.eq_of_testBit_eq
  intro i
  subst hF hX
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, testBit_M, Nat.zero_testBit]
  by_cases hi : i < 16
  · cases A.testBit i <;> simp [hi]
  · have : A.testBit i = false := by
      apply Nat.testBit_lt_two_pow
      calc A < 2 ^ 16 := by simpa using hA
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp [this]

theorem xor_xor_M {x y : Nat} (h : x ^^^ 65535 = y) : x = y ^^^ 65535 := by
  rw [← h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem and_cover {w A B : Nat} (hA : A < 65536) (hAw : A = w ∨ A = w ^^^ 65535)
    (h : nrm (A &&& B) = nf) : cover w = true := by
  have key : (covBy A nf = true) ∨ (covBy A (nf ^^^ 65535) = true) := by
    rcases nrm_cases (A &&& B) with e | e
    · exact Or.inl (covBy_of hA rfl (e.symm.trans h))
    · exact Or.inr (covBy_of hA rfl (xor_xor_M (e.symm.trans h)))
  unfold cover
  rcases hAw with rfl | rfl <;> rcases key with k | k <;> simp [k]


theorem bnode_sound (W : List Nat) (hW : ∀ w ∈ W, w % 2 = 0 ∧ w < 65536) (h : bnode W = true) :
    nf ∉ allPairs W ∧ ∀ c ∈ allPairs W, ∀ w ∈ W, nf ∉ pairC w c := by
  simp only [bnode, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, allB_iff,
    memb_false_iff] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun c hc w hw hmem => ?_⟩
  obtain ⟨hw2, hw3⟩ := hW w hw
  obtain ⟨hc2, hc3⟩ := allPairs_prop W (fun x hx => (hW x hx).2) c hc
  obtain ⟨hx1, hx2⟩ := h2 w hw
  rcases hx2 with hcov | hall
  · -- `cover w` fails
    have hcov' : cover w = false := by simpa using hcov
    simp only [pairC, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with e | e | e | e | e
    · exact absurd (and_cover (A := w) (B := c) hw3 (Or.inl rfl) e.symm) (by simp [hcov'])
    · exact absurd (and_cover (A := w) (B := c ^^^ 65535) hw3 (Or.inl rfl) e.symm)
        (by simp [hcov'])
    · exact absurd (and_cover (A := w ^^^ 65535) (B := c) (xor_M_lt hw3) (Or.inr rfl) e.symm)
        (by simp [hcov'])
    · exact absurd (and_cover (A := w ^^^ 65535) (B := c ^^^ 65535) (xor_M_lt hw3) (Or.inr rfl)
        e.symm) (by simp [hcov'])
    · have hev : (w ^^^ c) % 2 = 0 := xor_even hw2 hc2
      rw [nrm_of_even hev] at e
      apply hx1
      have : nf ^^^ w = c := by
        rw [e, Nat.xor_comm w c, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      rw [this]; exact hc
  · exact hall c hc hmem

/-- The chain of gates: each new number is the output of a gate on two earlier ones. -/
def ChainFrom : List Nat → List Nat → Prop
  | _, [] => True
  | pre, c :: rest => c ∈ allPairs (vars ++ pre) ∧ ChainFrom (pre ++ [c]) rest

theorem vars_prop : ∀ w ∈ vars, w % 2 = 0 ∧ w < 65536 := by decide

/-- Fully expanded check for one first gate `a`. -/
def goodA (a : Nat) : Bool :=
  !memb nf (allPairs (vars ++ [a])) &&
    allB (fun b => bnode (vars ++ [a, b])) (allPairs (vars ++ [a]))

theorem search_sound (h0 : memb nf (allPairs vars) = false)
    (hA : ∀ a ∈ allPairs vars, goodA a = true) :
    ∀ Q : List Nat, ChainFrom [] Q → Q.length ≤ 4 → nf ∉ Q := by
  have hv : ∀ w ∈ vars, w < 65536 := fun w hw => (vars_prop w hw).2
  have hn0 : nf ∉ allPairs vars := (memb_false_iff _ _).1 h0
  have hd : ∀ a ∈ allPairs vars, nf ∉ allPairs (vars ++ [a]) ∧
      ∀ b ∈ allPairs (vars ++ [a]), bnode (vars ++ [a, b]) = true := by
    intro a ha
    have := hA a ha
    simp only [goodA, Bool.and_eq_true, Bool.not_eq_true', allB_iff, memb_false_iff] at this
    exact this
  -- the bounds on `vars ++ [a, b]`
  have hW : ∀ a ∈ allPairs vars, ∀ b ∈ allPairs (vars ++ [a]),
      ∀ w ∈ vars ++ [a, b], w % 2 = 0 ∧ w < 65536 := by
    intro a ha b hb w hw
    have ha' := allPairs_prop vars hv a ha
    have hb' := allPairs_prop (vars ++ [a]) (by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hv x hx
      · rw [List.mem_singleton] at hx; rw [hx]; exact ha'.2) b hb
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hw | rfl | rfl
    · exact vars_prop w hw
    · exact ha'
    · exact hb'
  intro Q
  match Q with
  | [] => intro _ _; simp
  | [a] =>
    rintro ⟨ha, -⟩ _ hmem
    simp only [List.append_nil] at ha
    rw [List.mem_singleton] at hmem
    exact hn0 (hmem ▸ ha)
  | [a, b] =>
    rintro ⟨ha, hb, -⟩ _ hmem
    simp only [List.append_nil, List.nil_append] at ha hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with e | e
    · exact hn0 (e ▸ ha)
    · exact (hd a ha).1 (e ▸ hb)
  | [a, b, c] =>
    rintro ⟨ha, hb, hc, -⟩ _ hmem
    simp only [List.append_nil, List.nil_append] at ha hb hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    have hbn := bnode_sound _ (hW a ha b hb) ((hd a ha).2 b hb)
    rcases hmem with e | e | e
    · exact hn0 (e ▸ ha)
    · exact (hd a ha).1 (e ▸ hb)
    · exact hbn.1 (e ▸ hc)
  | [a, b, c, d] =>
    rintro ⟨ha, hb, hc, hd', -⟩ _ hmem
    simp only [List.append_nil, List.nil_append] at ha hb hc hd'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    have hbn := bnode_sound _ (hW a ha b hb) ((hd a ha).2 b hb)
    rcases hmem with e | e | e | e
    · exact hn0 (e ▸ ha)
    · exact (hd a ha).1 (e ▸ hb)
    · exact hbn.1 (e ▸ hc)
    · have hd'' : d ∈ allPairs ((vars ++ [a, b]) ++ [c]) := by simpa using hd'
      rcases mem_allPairs_snoc.1 hd'' with h | ⟨w, hw, h⟩
      · exact hbn.1 (e ▸ h)
      · exact hbn.2 c hc w hw (e ▸ h)
  | _ :: _ :: _ :: _ :: _ :: _ => intro _ hl; exfalso; simp only [List.length_cons] at hl; omega


/-! ### The kernel-checked search -/

theorem allPairs_vars : allPairs vars = [34952, 8738, 17476, 61166, 26214, 41120, 2570, 20560, 64250, 23130, 43520, 170, 21760, 65450, 21930, 49344, 3084, 12336, 64764, 15420, 52224, 204, 13056, 65484, 13260, 61440, 240, 3840, 65520, 4080] := by decide +kernel

theorem search_h0 : memb nf (allPairs vars) = false := by decide +kernel

theorem good_0 : goodA 34952 = true := sorry
theorem good_1 : goodA 8738 = true := sorry
theorem good_2 : goodA 17476 = true := sorry
theorem good_3 : goodA 61166 = true := sorry
theorem good_4 : goodA 26214 = true := sorry
theorem good_5 : goodA 41120 = true := sorry
theorem good_6 : goodA 2570 = true := sorry
theorem good_7 : goodA 20560 = true := sorry
theorem good_8 : goodA 64250 = true := sorry
theorem good_9 : goodA 23130 = true := sorry
theorem good_10 : goodA 43520 = true := sorry
theorem good_11 : goodA 170 = true := sorry
theorem good_12 : goodA 21760 = true := sorry
theorem good_13 : goodA 65450 = true := sorry
theorem good_14 : goodA 21930 = true := sorry
theorem good_15 : goodA 49344 = true := sorry
theorem good_16 : goodA 3084 = true := sorry
theorem good_17 : goodA 12336 = true := sorry
theorem good_18 : goodA 64764 = true := sorry
theorem good_19 : goodA 15420 = true := sorry
theorem good_20 : goodA 52224 = true := sorry
theorem good_21 : goodA 204 = true := sorry
theorem good_22 : goodA 13056 = true := sorry
theorem good_23 : goodA 65484 = true := sorry
theorem good_24 : goodA 13260 = true := sorry
theorem good_25 : goodA 61440 = true := sorry
theorem good_26 : goodA 240 = true := sorry
theorem good_27 : goodA 3840 = true := sorry
theorem good_28 : goodA 65520 = true := sorry
theorem good_29 : goodA 4080 = true := sorry

theorem goodA_all : ∀ a ∈ allPairs vars, goodA a = true := by
  rw [allPairs_vars]
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact good_0
  · exact good_1
  · exact good_2
  · exact good_3
  · exact good_4
  · exact good_5
  · exact good_6
  · exact good_7
  · exact good_8
  · exact good_9
  · exact good_10
  · exact good_11
  · exact good_12
  · exact good_13
  · exact good_14
  · exact good_15
  · exact good_16
  · exact good_17
  · exact good_18
  · exact good_19
  · exact good_20
  · exact good_21
  · exact good_22
  · exact good_23
  · exact good_24
  · exact good_25
  · exact good_26
  · exact good_27
  · exact good_28
  · exact good_29

/-- **The search.** No chain of at most four gates over the four variables ends in `srt_4`. -/
theorem no_short_chain : ∀ Q : List Nat, ChainFrom [] Q → Q.length ≤ 4 → nf ∉ Q :=
  search_sound search_h0 goodA_all


/-! ## Part 2: decoding tables -/

/-- The index of an assignment in a 16-bit table. -/
def idx (z : Fin 4 → Bool) : Nat :=
  (z 0).toNat + 2 * (z 1).toNat + 4 * (z 2).toNat + 8 * (z 3).toNat

/-- Decode a number into a Boolean function of four variables. -/
def D (n : Nat) : BF 4 := fun z => n.testBit (idx z)

theorem idx_lt (z : Fin 4 → Bool) : idx z < 16 := by
  have h0 := Bool.toNat_le (z 0)
  have h1 := Bool.toNat_le (z 1)
  have h2 := Bool.toNat_le (z 2)
  have h3 := Bool.toNat_le (z 3)
  unfold idx; omega

theorem D_and (a b : Nat) : D (a &&& b) = fun z => D a z && D b z := by
  funext z; simp [D, Nat.testBit_and]

theorem D_xor (a b : Nat) : D (a ^^^ b) = fun z => xor (D a z) (D b z) := by
  funext z; simp [D, Nat.testBit_xor]

theorem D_compl (a : Nat) : D (a ^^^ 65535) = fun z => !(D a z) := by
  funext z
  have := idx_lt z
  simp [D, Nat.testBit_xor, testBit_M, this]

theorem D_zero : D 0 = fun _ => false := by
  funext z; simp [D]

theorem D_cond (s : Bool) (p : Nat) : D (cond s (p ^^^ 65535) p) = fun z => xor s (D p z) := by
  cases s
  · funext z; simp
  · rw [Bool.cond_true, D_compl]; funext z; simp

theorem idx_false : idx (fun _ => false) = 0 := by simp [idx]

theorem D_nrm (t : Nat) : D (nrm t) = norm (D t) := by
  funext z
  unfold nrm norm
  have h0 : D t (fun _ => false) = decide (t % 2 = 1) := by
    simp [D, idx_false, Nat.testBit_zero]
  rw [h0]
  by_cases h : t % 2 = 1
  · have hb : Nat.beq (t % 2) 1 = true := beq_iff.2 h
    rw [hb]; simp [h, D_compl]
  · have hb : Nat.beq (t % 2) 1 = false := by
      cases hb : Nat.beq (t % 2) 1
      · rfl
      · exact absurd (beq_iff.1 hb) h
    rw [hb]; simp [h]

theorem D_var0 : D 43690 = fun z => z 0 := by
  funext z; simp only [D, idx]
  cases z 0 <;> cases z 1 <;> cases z 2 <;> cases z 3 <;> decide

theorem D_var1 : D 52428 = fun z => z 1 := by
  funext z; simp only [D, idx]
  cases z 0 <;> cases z 1 <;> cases z 2 <;> cases z 3 <;> decide

theorem D_var2 : D 61680 = fun z => z 2 := by
  funext z; simp only [D, idx]
  cases z 0 <;> cases z 1 <;> cases z 2 <;> cases z 3 <;> decide

theorem D_var3 : D 65280 = fun z => z 3 := by
  funext z; simp only [D, idx]
  cases z 0 <;> cases z 1 <;> cases z 2 <;> cases z 3 <;> decide

theorem idx_surj : ∀ i < 16, idx (fun k : Fin 4 => i.testBit k) = i := by decide

theorem D_inj {n m : Nat} (hn : n < 65536) (hm : m < 65536) (h : D n = D m) : n = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 16
  · have := congrFun h (fun k : Fin 4 => i.testBit k)
    simpa [D, idx_surj i hi] using this
  · have hp : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]


theorem norm_D {p : Nat} (hp : p % 2 = 0) : norm (D p) = D p := by
  rw [← D_nrm, nrm_of_even hp]

/-- `u` is a constant, or a (possibly negated) decoded table from `W`. -/
def Rep (W : List Nat) (u : BF 4) : Prop :=
  (∃ b : Bool, u = fun _ => b) ∨ ∃ p ∈ W, ∃ s : Bool, u = fun z => xor s (D p z)

theorem op_cases : ∀ f : Bool → Bool → Bool,
    (∃ b, ∀ x y, f x y = b) ∨ (∃ s, ∀ x y, f x y = xor s x) ∨ (∃ s, ∀ x y, f x y = xor s y) ∨
    (∃ sa sb sc, ∀ x y, f x y = xor sc (xor sa x && xor sb y)) ∨
    (∃ s, ∀ x y, f x y = xor s (xor x y)) := by decide

theorem unary_step {p : Nat} (hp : p % 2 = 0) (φ : Bool → Bool) :
    Triv (fun z => φ (D p z)) ∨ norm (fun z => φ (D p z)) = D p := by
  rcases comp_bool φ (D p) with h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr (h.trans (norm_D hp))

theorem step_cases {W : List Nat} (hW : ∀ w ∈ W, w % 2 = 0 ∧ w < 65536) {u v : BF 4}
    (op : Bool → Bool → Bool) (hu : Rep W u) (hv : Rep W v) :
    Triv (fun z => op (u z) (v z)) ∨
      ∃ c, (c ∈ W ∨ c ∈ allPairs W) ∧ norm (fun z => op (u z) (v z)) = D c := by
  rcases hu with ⟨b, rfl⟩ | ⟨p, hp, s, rfl⟩ <;> rcases hv with ⟨b', rfl⟩ | ⟨q, hq, t, rfl⟩
  · exact Or.inl (Or.inl ⟨op b b', rfl⟩)
  · rcases unary_step (hW q hq).1 (fun y => op b (xor t y)) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨q, Or.inl hq, h⟩
  · rcases unary_step (hW p hp).1 (fun y => op (xor s y) b') with h | h
    · exact Or.inl h
    · exact Or.inr ⟨p, Or.inl hp, h⟩
  · by_cases hpq : p = q
    · subst hpq
      rcases unary_step (hW p hp).1 (fun y => op (xor s y) (xor t y)) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨p, Or.inl hp, h⟩
    · have hmem : ∀ c ∈ pairC p q, c ∈ allPairs W := fun c hc => mem_allPairs_of W hp hq hpq hc
      rcases op_cases (fun x y => op (xor s x) (xor t y)) with
        ⟨b, hb⟩ | ⟨s', hs'⟩ | ⟨s', hs'⟩ | ⟨sa, sb, sc, hs'⟩ | ⟨s', hs'⟩
      · exact Or.inl (Or.inl ⟨b, funext fun z => hb _ _⟩)
      · have e : (fun z => op (xor s (D p z)) (xor t (D q z))) = fun z => xor s' (D p z) :=
          funext fun z => hs' _ _
        show Triv (fun z => op (xor s (D p z)) (xor t (D q z))) ∨ _
        rw [e]
        rcases unary_step (hW p hp).1 (fun y => xor s' y) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨p, Or.inl hp, h⟩
      · have e : (fun z => op (xor s (D p z)) (xor t (D q z))) = fun z => xor s' (D q z) :=
          funext fun z => hs' _ _
        show Triv (fun z => op (xor s (D p z)) (xor t (D q z))) ∨ _
        rw [e]
        rcases unary_step (hW q hq).1 (fun y => xor s' y) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨q, Or.inl hq, h⟩
      · set c0 : Nat := cond sa (p ^^^ 65535) p &&& cond sb (q ^^^ 65535) q with hc0
        have e : (fun z => op (xor s (D p z)) (xor t (D q z))) = fun z => xor sc (D c0 z) := by
          funext z
          rw [hs']
          have h1 := congrFun (D_cond sa p) z
          have h2 := congrFun (D_cond sb q) z
          rw [hc0, D_and]
          simp only [h1, h2]
        show Triv (fun z => op (xor s (D p z)) (xor t (D q z))) ∨ _
        rw [e]
        rcases comp_bool (fun y => xor sc y) (D c0) with h | h
        · exact Or.inl (Or.inl h)
        · refine Or.inr ⟨nrm c0, Or.inr (hmem _ ?_), ?_⟩
          · rw [hc0]
            cases sa <;> cases sb <;> simp [pairC]
          · rw [D_nrm]; exact h
      · have e : (fun z => op (xor s (D p z)) (xor t (D q z))) =
            fun z => xor s' (D (p ^^^ q) z) := by
          funext z
          rw [hs', D_xor]
        show Triv (fun z => op (xor s (D p z)) (xor t (D q z))) ∨ _
        rw [e]
        rcases comp_bool (fun y => xor s' y) (D (p ^^^ q)) with h | h
        · exact Or.inl (Or.inl h)
        · refine Or.inr ⟨nrm (p ^^^ q), Or.inr (hmem _ ?_), ?_⟩
          · simp [pairC]
          · rw [D_nrm]; exact h

end Check41
end SortVsCheck

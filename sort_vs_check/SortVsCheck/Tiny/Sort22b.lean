module

public import SortVsCheck.TwoKeyLift
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.FinCases

/-!
# Two 2-bit keys: at least nine classes (kernel-checked gate-list search)

Every straight-line family containing the four outputs of the 2-key 2-bit sorter has at least
nine non-trivial classes.  The proof is a pruned exhaustive search over gate lists on four
variables with truth tables coded as `ℕ`, checked by `decide +kernel` (standard axioms only).
-/

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits

open scoped Classical

namespace Sort22b

/-! ### Truth tables on four variables -/

def idx (x : Fin 4 → Bool) : ℕ :=
  (x 0).toNat + 2 * (x 1).toNat + 4 * (x 2).toNat + 8 * (x 3).toNat

theorem idx_lt (x : Fin 4 → Bool) : idx x < 16 := by
  unfold idx
  have h0 := Bool.toNat_le (x 0)
  have h1 := Bool.toNat_le (x 1)
  have h2 := Bool.toNat_le (x 2)
  have h3 := Bool.toNat_le (x 3)
  omega

/-- The function with truth table `n`. -/
def tbl (n : ℕ) : BF 4 := fun x => n.testBit (idx x)

def F16 : ℕ := 65535

theorem F16_testBit {i : ℕ} (h : i < 16) : F16.testBit i = true := by
  unfold F16; interval_cases i <;> decide

theorem F16_testBit_ge {i : ℕ} (h : 16 ≤ i) : F16.testBit i = false := by
  apply Nat.testBit_lt_two_pow
  calc F16 < 2 ^ 16 := by unfold F16; decide
    _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) h

def lit (s : Bool) (a : ℕ) : ℕ := if s then F16 ^^^ a else a

theorem tbl_lit (s : Bool) (a : ℕ) : tbl (lit s a) = fun x => xor s (tbl a x) := by
  funext x
  have h := idx_lt x
  cases s
  · simp [lit]
  · simp only [lit, tbl, ite_true, Nat.testBit_xor]
    rw [F16_testBit h]

theorem tbl_and (a b : ℕ) : tbl (a &&& b) = fun x => tbl a x && tbl b x := by
  funext x; simp [tbl, Nat.testBit_and]

theorem tbl_xor (a b : ℕ) : tbl (a ^^^ b) = fun x => xor (tbl a x) (tbl b x) := by
  funext x; simp [tbl, Nat.testBit_xor]

def nrm (c : ℕ) : ℕ := if c.testBit 0 then F16 ^^^ c else c

theorem tbl_nrm (c : ℕ) : ∃ b : Bool, tbl (nrm c) = fun x => xor b (tbl c x) := by
  unfold nrm
  by_cases h : c.testBit 0 = true
  · simp only [h, ite_true]
    exact ⟨true, by simpa [lit] using tbl_lit true c⟩
  · simp only [h, ite_false]; exact ⟨false, by funext x; simp⟩

theorem tbl_atom0 : ∀ x : Fin 4 → Bool, tbl 43690 x = x 0 := by decide +kernel
theorem tbl_atom1 : ∀ x : Fin 4 → Bool, tbl 52428 x = x 1 := by decide +kernel
theorem tbl_atom2 : ∀ x : Fin 4 → Bool, tbl 61680 x = x 2 := by decide +kernel
theorem tbl_atom3 : ∀ x : Fin 4 → Bool, tbl 65280 x = x 3 := by decide +kernel

theorem tbl_masked (m : ℕ) (x : Fin 4 → Bool) : tbl m x = (m &&& F16).testBit (idx x) := by
  have h := idx_lt x
  unfold tbl
  rw [Nat.testBit_and, F16_testBit h]
  simp

theorem tbl_zero_of_masked {c : ℕ} (h : (c &&& F16) = 0) : tbl c = fun _ => false := by
  funext x
  rw [tbl_masked, h]
  simp

theorem exists_idx : ∀ i, i < 16 → ∃ x : Fin 4 → Bool, idx x = i := by
  intro i hi
  interval_cases i
  · exact ⟨![false, false, false, false], by decide⟩
  · exact ⟨![true, false, false, false], by decide⟩
  · exact ⟨![false, true, false, false], by decide⟩
  · exact ⟨![true, true, false, false], by decide⟩
  · exact ⟨![false, false, true, false], by decide⟩
  · exact ⟨![true, false, true, false], by decide⟩
  · exact ⟨![false, true, true, false], by decide⟩
  · exact ⟨![true, true, true, false], by decide⟩
  · exact ⟨![false, false, false, true], by decide⟩
  · exact ⟨![true, false, false, true], by decide⟩
  · exact ⟨![false, true, false, true], by decide⟩
  · exact ⟨![true, true, false, true], by decide⟩
  · exact ⟨![false, false, true, true], by decide⟩
  · exact ⟨![true, false, true, true], by decide⟩
  · exact ⟨![false, true, true, true], by decide⟩
  · exact ⟨![true, true, true, true], by decide⟩

/-! ### Class membership test -/

/-- `m` and `n` are equal or complementary as 16-bit truth tables. -/
def hit (m n : ℕ) : Bool := (m &&& F16) == (n &&& F16) || ((m ^^^ n) &&& F16) == F16

theorem hit_imp {m n : ℕ} (h : hit m n = true) :
    ∃ r : Bool, tbl m = fun x => xor r (tbl n x) := by
  unfold hit at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · refine ⟨false, funext fun x => ?_⟩
    have := beq_iff_eq.1 h
    rw [tbl_masked, tbl_masked n, this]; simp
  · refine ⟨true, funext fun x => ?_⟩
    have := beq_iff_eq.1 h
    have h2 := congrArg (fun k => Nat.testBit k (idx x)) this
    simp only [Nat.testBit_and, Nat.testBit_xor, F16_testBit (idx_lt x), Bool.and_true] at h2
    unfold tbl
    cases hm : m.testBit (idx x) <;> cases hn : n.testBit (idx x) <;> simp_all

theorem hit_of_eq {m n : ℕ} {r : Bool} (h : tbl m = fun x => xor r (tbl n x)) :
    hit m n = true := by
  have h' : ∀ i, i < 16 → m.testBit i = xor r (n.testBit i) := by
    intro i hi
    obtain ⟨x, rfl⟩ := exists_idx i hi
    exact congrFun h x
  unfold hit
  cases r
  · simp only [Bool.or_eq_true, beq_iff_eq]
    left
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    by_cases hi : i < 16
    · rw [F16_testBit hi]; simpa using h' i hi
    · rw [F16_testBit_ge (by omega)]; simp
  · simp only [Bool.or_eq_true, beq_iff_eq]
    right
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_xor]
    by_cases hi : i < 16
    · rw [F16_testBit hi, h' i hi]; simp
    · rw [F16_testBit_ge (by omega)]; simp

theorem hit_two {a b c : ℕ} (hab : hit a b = false) (h1 : hit a c = true) (h2 : hit b c = true) :
    False := by
  obtain ⟨r1, e1⟩ := hit_imp h1
  obtain ⟨r2, e2⟩ := hit_imp h2
  have : hit a b = true := by
    apply hit_of_eq (r := xor r1 r2)
    funext x
    have e1x := congrFun e1 x
    have e2x := congrFun e2 x
    rw [e1x, e2x]
    cases r1 <;> cases r2 <;> cases tbl c x <;> rfl
  rw [hab] at this
  exact absurd this (by decide)

/-! ### Candidate gates -/

def pairCands (a b : ℕ) : List ℕ :=
  [nrm (lit false a &&& lit false b), nrm (lit false a &&& lit true b),
    nrm (lit true a &&& lit false b), nrm (lit true a &&& lit true b), nrm (a ^^^ b)]

def pairsFrom : List ℕ → List ℕ
  | [] => []
  | a :: rest => (a :: rest).flatMap (pairCands a) ++ pairsFrom rest

def atoms : List ℕ := [43690, 52428, 61680, 65280]

def ws (L : List ℕ) : List ℕ := atoms ++ L

def newc (L : List ℕ) (c : ℕ) : Bool :=
  (c &&& F16) != 0 && !((ws L).any (hit c))

def cands (L : List ℕ) : List ℕ := (pairsFrom (ws L)).filter (newc L)

theorem and_mem_pairCands (a b : ℕ) (s t : Bool) :
    nrm (lit s a &&& lit t b) ∈ pairCands a b := by
  cases s <;> cases t <;> simp [pairCands]

theorem and_mem_pairsFrom : ∀ (W : List ℕ) (a b : ℕ), a ∈ W → b ∈ W → ∀ s t : Bool,
    nrm (lit s a &&& lit t b) ∈ pairsFrom W ∧ nrm (a ^^^ b) ∈ pairsFrom W
  | [], a, b, ha, _ => by simp at ha
  | x :: xs, a, b, ha, hb => by
    intro s t
    simp only [pairsFrom, List.mem_append, List.mem_flatMap]
    by_cases hax : a = x
    · subst hax
      refine ⟨Or.inl ⟨b, hb, and_mem_pairCands _ _ _ _⟩, Or.inl ⟨b, hb, ?_⟩⟩
      simp [pairCands]
    · by_cases hbx : b = x
      · subst hbx
        have ha' : a ∈ b :: xs := ha
        refine ⟨Or.inl ⟨a, ha', ?_⟩, Or.inl ⟨a, ha', ?_⟩⟩
        · rw [Nat.and_comm]; exact and_mem_pairCands _ _ _ _
        · rw [Nat.xor_comm]; simp [pairCands]
      · have ha' : a ∈ xs := by simpa [hax] using ha
        have hb' : b ∈ xs := by simpa [hbx] using hb
        have := and_mem_pairsFrom xs a b ha' hb' s t
        exact ⟨Or.inr this.1, Or.inr this.2⟩

theorem ws_cases {L : List ℕ} {a : ℕ} (h : a ∈ ws L) :
    a = 43690 ∨ a = 52428 ∨ a = 61680 ∨ a = 65280 ∨ a ∈ L := by
  simp only [ws, atoms, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  tauto

/-! ### Bool-level normal forms of binary operations -/

def mk4 (a b c d : Bool) (p q : Bool) : Bool :=
  if p then (if q then d else c) else (if q then b else a)

theorem op_cases (op : Bool → Bool → Bool) : ∃ r : Bool,
    (∃ c, ∀ p q, op p q = c) ∨ (∀ p q, op p q = xor r p) ∨ (∀ p q, op p q = xor r q) ∨
    (∃ s t : Bool, ∀ p q, op p q = xor r (xor s p && xor t q)) ∨
    (∀ p q, op p q = xor r (xor p q)) := by
  have key : ∀ a b c d : Bool, ∃ r : Bool,
      (∃ c' : Bool, ∀ p q : Bool, mk4 a b c d p q = c') ∨
      (∀ p q : Bool, mk4 a b c d p q = xor r p) ∨
      (∀ p q : Bool, mk4 a b c d p q = xor r q) ∨
      (∃ s t : Bool, ∀ p q : Bool, mk4 a b c d p q = xor r (xor s p && xor t q)) ∨
      (∀ p q : Bool, mk4 a b c d p q = xor r (xor p q)) := by decide
  have e : op = mk4 (op false false) (op false true) (op true false) (op true true) := by
    funext p q; cases p <;> cases q <;> rfl
  have := key (op false false) (op false true) (op true false) (op true true)
  rw [← e] at this
  exact this

theorem unary_cases (φ : Bool → Bool) :
    (∃ c, ∀ q, φ q = c) ∨ ∃ r : Bool, ∀ q, φ q = xor r q := by
  cases h0 : φ false <;> cases h1 : φ true
  · left; exact ⟨false, fun q => by cases q <;> simp [h0, h1]⟩
  · right; exact ⟨false, fun q => by cases q <;> simp [h0, h1]⟩
  · right; exact ⟨true, fun q => by cases q <;> simp [h0, h1]⟩
  · left; exact ⟨true, fun q => by cases q <;> simp [h0, h1]⟩

/-! ### Class lists -/

/-- Every non-trivial member of `S` is a literal of one of the codes in `L`. -/
def Cover (S : Finset (BF 4)) (L : List ℕ) : Prop :=
  ∀ g ∈ S, ¬Triv g → ∃ n ∈ L, ∃ r : Bool, g = fun x => xor r (tbl n x)

/-- Lists of gate codes, starting with AND and OR of the two top bits. -/
inductive Gen : List ℕ → Prop
  | base : Gen [41120, 64250]
  | step {L : List ℕ} {c : ℕ} : Gen L → c ∈ cands L → Gen (c :: L)

theorem gen_mem {L : List ℕ} (h : Gen L) : 41120 ∈ L ∧ 64250 ∈ L := by
  induction h with
  | base => simp
  | step _ _ ih => exact ⟨List.mem_cons_of_mem _ ih.1, List.mem_cons_of_mem _ ih.2⟩

theorem gen_len {L : List ℕ} (h : Gen L) : 2 ≤ L.length := by
  induction h with
  | base => simp
  | step _ _ ih => simp; omega

theorem N_mono {n : ℕ} {S T : Finset (BF n)} (h : S ⊆ T) : N S ≤ N T := by
  unfold N
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_image] at hx ⊢
  obtain ⟨⟨g, hg, rfl⟩, hT⟩ := hx
  exact ⟨⟨g, h hg, rfl⟩, hT⟩

theorem N_insert_new {n : ℕ} (S : Finset (BF n)) (T : BF n) (hT : ¬Triv T)
    (hnew : ∀ g ∈ S, ¬Triv g → norm g ≠ norm T) : N S + 1 ≤ N (insert T S) := by
  unfold N
  have hsub : ((S.image norm).filter (fun f => ¬Triv f)) ⊆
      (((insert T S).image norm).filter (fun f => ¬Triv f)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_insert] at hx ⊢
    obtain ⟨⟨g, hg, rfl⟩, hT'⟩ := hx
    exact ⟨⟨g, Or.inr hg, rfl⟩, hT'⟩
  have hss : ((S.image norm).filter (fun f => ¬Triv f)) ⊂
      (((insert T S).image norm).filter (fun f => ¬Triv f)) := by
    rw [Finset.ssubset_iff_of_subset hsub]
    refine ⟨norm T, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_insert]
      exact ⟨⟨T, Or.inl rfl, rfl⟩, by rwa [triv_norm]⟩
    · simp only [Finset.mem_filter, Finset.mem_image, not_and, not_not]
      rintro ⟨g, hg, hgn⟩
      by_cases hgT : Triv g
      · exact absurd (triv_norm.2 hgT) (by rw [hgn]; rwa [triv_norm])
      · exact absurd hgn (hnew g hg hgT)
  exact Finset.card_lt_card hss

theorem norm_eq_of_lit {h g T : BF 4} {r3 r4 : Bool} (hg : g = fun x => xor r3 (h x))
    (hT : T = fun x => xor r4 (h x)) : norm g = norm T := by
  subst hg hT
  unfold norm
  cases r3 <;> cases r4 <;> cases hz : h (fun _ => false) <;> simp [hz]

theorem lit_of_norm {g T : BF 4} {n : ℕ} {r' : Bool} (hg : g = fun x => xor r' (tbl n x))
    (h : norm g = norm T) : ∃ r : Bool, T = fun x => xor r (tbl n x) := by
  rcases norm_eq_cases h with h | h
  · exact ⟨r', by rw [← h, hg]⟩
  · refine ⟨!r', ?_⟩
    have : T = fun x => !g x := by
      funext x; have := congrFun h x; show T x = !g x; rw [this]; simp
    rw [this, hg]
    funext x; cases r' <;> simp


theorem via_nrm {c0 : ℕ} {T : BF 4} {r : Bool} (h : T = fun x => xor r (tbl c0 x)) :
    ∃ r' : Bool, T = fun x => xor r' (tbl (nrm c0) x) := by
  obtain ⟨b, hb⟩ := tbl_nrm c0
  refine ⟨xor r b, ?_⟩
  rw [h]
  funext x
  have hbx := congrFun hb x
  rw [hbx]
  cases r <;> cases b <;> cases tbl c0 x <;> rfl

theorem wire_code {S : Finset (BF 4)} {L : List ℕ} (hC : Cover S L) {u : BF 4}
    (hu : IsWire S u) :
    (∃ b, u = fun _ => b) ∨ ∃ a ∈ ws L, ∃ r : Bool, u = fun x => xor r (tbl a x) := by
  have triv_case : Triv u → (∃ b, u = fun _ => b) ∨ ∃ a ∈ ws L, ∃ r : Bool,
      u = fun x => xor r (tbl a x) := by
    rintro (⟨b, rfl⟩ | ⟨i, b, rfl⟩)
    · exact Or.inl ⟨b, rfl⟩
    · right
      fin_cases i
      · exact ⟨43690, by simp [ws, atoms], b, by funext x; rw [tbl_atom0 x]; rfl⟩
      · exact ⟨52428, by simp [ws, atoms], b, by funext x; rw [tbl_atom1 x]; rfl⟩
      · exact ⟨61680, by simp [ws, atoms], b, by funext x; rw [tbl_atom2 x]; rfl⟩
      · exact ⟨65280, by simp [ws, atoms], b, by funext x; rw [tbl_atom3 x]; rfl⟩
  rcases hu with hu | hu
  · exact triv_case (atom_triv hu)
  · by_cases hT : Triv u
    · exact triv_case hT
    · obtain ⟨n, hn, r, hr⟩ := hC u hu hT
      exact Or.inr ⟨n, by simp [ws, hn], r, hr⟩

theorem step_aux {S : Finset (BF 4)} {L : List ℕ} (hC : Cover S L) (op : Bool → Bool → Bool)
    {u v : BF 4} (hu : IsWire S u) (hv : IsWire S v) :
    Triv (fun x => op (u x) (v x)) ∨
    (∃ n ∈ L, ∃ r : Bool, (fun x => op (u x) (v x)) = fun x => xor r (tbl n x)) ∨
    (∃ c ∈ pairsFrom (ws L), ∃ r : Bool, (fun x => op (u x) (v x)) = fun x => xor r (tbl c x)) := by
  have pm : ∀ (T : BF 4) (a : ℕ) (r : Bool), a ∈ ws L → T = (fun x => xor r (tbl a x)) →
      Triv T ∨ ∃ n ∈ L, ∃ r : Bool, T = fun x => xor r (tbl n x) := by
    intro T a r ha hT
    subst hT
    rcases ws_cases ha with rfl | rfl | rfl | rfl | h
    · left; exact Or.inr ⟨0, r, by funext x; rw [tbl_atom0 x]⟩
    · left; exact Or.inr ⟨1, r, by funext x; rw [tbl_atom1 x]⟩
    · left; exact Or.inr ⟨2, r, by funext x; rw [tbl_atom2 x]⟩
    · left; exact Or.inr ⟨3, r, by funext x; rw [tbl_atom3 x]⟩
    · right; exact ⟨a, h, r, rfl⟩
  have pm' : ∀ (T : BF 4) (a : ℕ) (r : Bool), a ∈ ws L → T = (fun x => xor r (tbl a x)) →
      Triv T ∨ (∃ n ∈ L, ∃ r : Bool, T = fun x => xor r (tbl n x)) ∨
        (∃ c ∈ pairsFrom (ws L), ∃ r : Bool, T = fun x => xor r (tbl c x)) := by
    intro T a r ha hT
    rcases pm T a r ha hT with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  rcases wire_code hC hu with ⟨b1, rfl⟩ | ⟨a, ha, r1, rfl⟩ <;>
    rcases wire_code hC hv with ⟨b2, rfl⟩ | ⟨b, hb, r2, rfl⟩
  · exact Or.inl (Or.inl ⟨op b1 b2, rfl⟩)
  · rcases unary_cases (fun q => op b1 (xor r2 q)) with ⟨c, hc⟩ | ⟨r, hr⟩
    · exact Or.inl (Or.inl ⟨c, funext fun x => hc _⟩)
    · exact pm' _ b r hb (funext fun x => hr _)
  · rcases unary_cases (fun q => op (xor r1 q) b2) with ⟨c, hc⟩ | ⟨r, hr⟩
    · exact Or.inl (Or.inl ⟨c, funext fun x => hc _⟩)
    · exact pm' _ a r ha (funext fun x => hr _)
  · obtain ⟨r, h⟩ := op_cases (fun p q => op (xor r1 p) (xor r2 q))
    rcases h with ⟨c, hc⟩ | h | h | ⟨s, t, h⟩ | h
    · exact Or.inl (Or.inl ⟨c, funext fun x => hc _ _⟩)
    · exact pm' _ a r ha (funext fun x => h _ _)
    · exact pm' _ b r hb (funext fun x => h _ _)
    · right; right
      refine ⟨nrm (lit s a &&& lit t b), (and_mem_pairsFrom _ a b ha hb s t).1, ?_⟩
      exact via_nrm (c0 := lit s a &&& lit t b) (r := r) (by
        funext x
        rw [tbl_and, tbl_lit, tbl_lit]
        exact h _ _)
    · right; right
      refine ⟨nrm (a ^^^ b), (and_mem_pairsFrom _ a b ha hb false false).2, ?_⟩
      exact via_nrm (c0 := a ^^^ b) (r := r) (by
        funext x
        rw [tbl_xor]
        exact h _ _)


/-! ### AND and OR of the two top bits -/

def fA : BF 4 := fun x => x 0 && x 2
def fO : BF 4 := fun x => x 0 || x 2

theorem fA_tbl : ∀ x : Fin 4 → Bool, fA x = tbl 41120 x := by unfold fA; decide +kernel
theorem fO_tbl : ∀ x : Fin 4 → Bool, fO x = tbl 64250 x := by unfold fO; decide +kernel

theorem not_triv_tbl (n : ℕ) (h1 : ∀ b : Bool, ∃ x, tbl n x ≠ b)
    (h2 : ∀ (i : Fin 4) (b : Bool), ∃ x, tbl n x ≠ xor b (x i)) : ¬Triv (tbl n) := by
  rintro (⟨b, hb⟩ | ⟨i, b, hb⟩)
  · obtain ⟨x, hx⟩ := h1 b; exact hx (congrFun hb x)
  · obtain ⟨x, hx⟩ := h2 i b; exact hx (congrFun hb x)

theorem nt_41120 : ¬Triv (tbl 41120) :=
  not_triv_tbl _ (by decide +kernel) (by decide +kernel)
theorem nt_64250 : ¬Triv (tbl 64250) :=
  not_triv_tbl _ (by decide +kernel) (by decide +kernel)

theorem fA_eq : fA = tbl 41120 := funext fA_tbl
theorem fO_eq : fO = tbl 64250 := funext fO_tbl

theorem norm_ne_of_hit {m n : ℕ} (h : hit m n = false) : norm (tbl m) ≠ norm (tbl n) := by
  intro e
  rcases norm_eq_cases e with e | e
  · have := hit_of_eq (m := m) (n := n) (r := false) (by rw [e]; funext x; simp)
    rw [h] at this; exact absurd this (by decide)
  · have := hit_of_eq (m := m) (n := n) (r := true) (by rw [e]; funext x; simp)
    rw [h] at this; exact absurd this (by decide)

theorem two_le_N_AO : 2 ≤ N ({fA, fO} : Finset (BF 4)) := by
  rw [fA_eq, fO_eq]
  have hne : norm (tbl 41120) ≠ norm (tbl 64250) := norm_ne_of_hit (by decide)
  have sub : ({norm (tbl 41120), norm (tbl 64250)} : Finset (BF 4)) ⊆
      (({tbl 41120, tbl 64250} : Finset (BF 4)).image norm).filter (fun f => ¬Triv f) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    rcases hk with rfl | rfl
    · exact ⟨⟨_, Or.inl rfl, rfl⟩, by rw [triv_norm]; exact nt_41120⟩
    · exact ⟨⟨_, Or.inr rfl, rfl⟩, by rw [triv_norm]; exact nt_64250⟩
  have := Finset.card_le_card sub
  rw [Finset.card_pair hne] at this
  exact this

/-! ### Every straight-line family is covered by a generated list -/

theorem cover_exists : ∀ {S : Finset (BF 4)}, SL S →
    ∃ L, Gen L ∧ Cover S L ∧
      (∀ n ∈ L, ∃ g ∈ insert fA (insert fO S), ¬Triv g ∧
        ∃ r : Bool, g = fun x => xor r (tbl n x)) ∧
      L.length ≤ N (insert fA (insert fO S)) := by
  intro S hS
  induction hS with
  | empty =>
    refine ⟨[41120, 64250], Gen.base, fun g hg => by simp at hg, ?_, ?_⟩
    · intro n hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl
      · exact ⟨fA, by simp, by rw [fA_eq]; exact nt_41120, false, by rw [fA_eq]; funext x; simp⟩
      · exact ⟨fO, by simp, by rw [fO_eq]; exact nt_64250, false, by rw [fO_eq]; funext x; simp⟩
    · have := two_le_N_AO
      simpa using this
  | @step S op u v hS hu hv ih =>
    obtain ⟨L, hG, hC, hI, hlen⟩ := ih
    have hstep := step_aux hC op hu hv
    set T : BF 4 := fun x => op (u x) (v x) with hTdef
    have hsubS : insert fA (insert fO S) ⊆ insert fA (insert fO (insert T S)) :=
      Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (Finset.subset_insert _ _))
    have hmono : N (insert fA (insert fO S)) ≤ N (insert fA (insert fO (insert T S))) :=
      N_mono hsubS
    have keepL : (Triv T ∨ ∃ n ∈ L, ∃ r : Bool, T = fun x => xor r (tbl n x)) →
        ∃ L, Gen L ∧ Cover (insert T S) L ∧
          (∀ n ∈ L, ∃ g ∈ insert fA (insert fO (insert T S)), ¬Triv g ∧
            ∃ r : Bool, g = fun x => xor r (tbl n x)) ∧
          L.length ≤ N (insert fA (insert fO (insert T S))) := by
      intro hT
      refine ⟨L, hG, ?_, ?_, hlen.trans hmono⟩
      · intro g hg hgT
        rcases Finset.mem_insert.1 hg with rfl | hg
        · rcases hT with h | h
          · exact absurd h hgT
          · exact h
        · exact hC g hg hgT
      · intro n hn
        obtain ⟨g, hg, h⟩ := hI n hn
        exact ⟨g, hsubS hg, h⟩
    rcases hstep with hTr | hold | ⟨c, hc, r, hcr⟩
    · exact keepL (Or.inl hTr)
    · exact keepL (Or.inr hold)
    · by_cases hTr : Triv T
      · exact keepL (Or.inl hTr)
      by_cases hex : ∃ g ∈ insert fA (insert fO S), ¬Triv g ∧ norm g = norm T
      · obtain ⟨g, hg, hgT, hgn⟩ := hex
        have hcode : ∃ n ∈ L, ∃ r' : Bool, g = fun x => xor r' (tbl n x) := by
          rcases Finset.mem_insert.1 hg with rfl | hg
          · exact ⟨41120, (gen_mem hG).1, false, by rw [fA_eq]; funext x; simp⟩
          · rcases Finset.mem_insert.1 hg with rfl | hg
            · exact ⟨64250, (gen_mem hG).2, false, by rw [fO_eq]; funext x; simp⟩
            · exact hC g hg hgT
        obtain ⟨n, hn, r', hr'⟩ := hcode
        obtain ⟨r2, hr2⟩ := lit_of_norm hr' hgn
        exact keepL (Or.inr ⟨n, hn, r2, hr2⟩)
      · push Not at hex
        have hnew := N_insert_new (insert fA (insert fO S)) T hTr hex
        have hins : insert fA (insert fO (insert T S)) = insert T (insert fA (insert fO S)) := by
          ext x; simp only [Finset.mem_insert]; tauto
        have hnc : newc L c = true := by
          have h1 : (c &&& F16) ≠ 0 := by
            intro h0
            apply hTr
            have := tbl_zero_of_masked h0
            exact Or.inl ⟨r, by rw [hcr, this]; funext x; simp⟩
          have h2 : ∀ w ∈ ws L, hit c w = false := by
            intro w hw
            by_contra hh
            have hh' : hit c w = true := by simpa using hh
            obtain ⟨r2, hr2⟩ := hit_imp hh'
            have hTw : T = fun x => xor (xor r r2) (tbl w x) := by
              rw [hcr, hr2]
              funext x
              simp only
              cases r <;> cases r2 <;> cases tbl w x <;> rfl
            rcases ws_cases hw with rfl | rfl | rfl | rfl | hwL
            · exact hTr (Or.inr ⟨0, xor r r2, by rw [hTw]; funext x; rw [tbl_atom0 x]⟩)
            · exact hTr (Or.inr ⟨1, xor r r2, by rw [hTw]; funext x; rw [tbl_atom1 x]⟩)
            · exact hTr (Or.inr ⟨2, xor r r2, by rw [hTw]; funext x; rw [tbl_atom2 x]⟩)
            · exact hTr (Or.inr ⟨3, xor r r2, by rw [hTw]; funext x; rw [tbl_atom3 x]⟩)
            · obtain ⟨g, hg, hgT, r3, hr3⟩ := hI w hwL
              exact hex g hg hgT (norm_eq_of_lit hr3 hTw)
          unfold newc
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
          refine ⟨h1, ?_⟩
          rw [List.any_eq_false]
          intro w hw
          simp [h2 w hw]
        have hcc : c ∈ cands L := by
          unfold cands
          exact List.mem_filter.2 ⟨hc, hnc⟩
        refine ⟨c :: L, Gen.step hG hcc, ?_, ?_, ?_⟩
        · intro g hg hgT
          rcases Finset.mem_insert.1 hg with rfl | hg
          · exact ⟨c, by simp, r, hcr⟩
          · obtain ⟨n, hn, r', hr'⟩ := hC g hg hgT
            exact ⟨n, List.mem_cons_of_mem _ hn, r', hr'⟩
        · intro n hn
          rcases List.mem_cons.1 hn with rfl | hn
          · exact ⟨T, by simp, hTr, r, hcr⟩
          · obtain ⟨g, hg, h⟩ := hI n hn
            exact ⟨g, hsubS hg, h⟩
        · rw [hins]
          simp only [List.length_cons]
          omega

/-! ### The pruned search -/

/-- The four outputs of the sorter: min bit 0, min bit 1, max bit 0, max bit 1. -/
def tg : List ℕ := [41120, 52800, 64250, 64908]

/-- Targets not yet covered by the list `L`. -/
def unc (L : List ℕ) : List ℕ := tg.filter fun t => !(L.any (hit t))

/-- `search k L = true` means: no extension of `L` by at most `k` further gates covers all
targets (extensions that cannot cover all targets are pruned). -/
def search : ℕ → List ℕ → Bool
  | 0, L => (unc L).length != 0
  | k + 1, L =>
    let U := unc L
    U.length != 0 && (decide (k + 1 < U.length) ||
      (cands L).all fun c =>
        !((U.length != k + 1) || U.any (fun t => hit t c)) || search k (c :: L))

theorem search_ne {k : ℕ} {L : List ℕ} (h : search k L = true) : (unc L).length ≠ 0 := by
  cases k with
  | zero => simpa [search] using h
  | succ k =>
    simp only [search, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact h.1

theorem tg_pairwise : tg.Pairwise (fun a b => hit a b = false) := by
  unfold tg; decide +kernel

theorem countP_le_one {α : Type} (l : List α) (h : α → Bool)
    (hp : l.Pairwise (fun a b => h a = true → h b = true → False)) : l.countP h ≤ 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons] at hp
    by_cases ha : h a = true
    · have : l.countP h = 0 := List.countP_eq_zero.2 fun b hb hb' => hp.1 b hb ha hb'
      simp [List.countP_cons, ha, this]
    · have := ih hp.2
      simp [List.countP_cons, ha, this]

theorem countP_split {α : Type} (l : List α) (p h : α → Bool) :
    l.countP p ≤ l.countP (fun a => p a && !h a) + l.countP h := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons]
    cases hp : p a <;> cases hh : h a <;> simp <;> omega

theorem unc_len (L : List ℕ) (c : ℕ) :
    (unc L).length ≤ (unc (c :: L)).length + 1 := by
  have e1 : (unc L).length = tg.countP (fun t => !(L.any (hit t))) := by
    unfold unc; rw [List.countP_eq_length_filter]
  have e2 : (unc (c :: L)).length =
      tg.countP (fun t => !(L.any (hit t)) && !(hit t c)) := by
    unfold unc; rw [List.countP_eq_length_filter]
    congr 1
    apply List.filter_congr
    intro t _
    simp only [List.any_cons]
    cases hit t c <;> cases L.any (hit t) <;> rfl
  have e3 : tg.countP (fun t => hit t c) ≤ 1 := by
    apply countP_le_one
    exact tg_pairwise.imp (fun hab h1 h2 => hit_two hab h1 h2)
  have := countP_split tg (fun t => !(L.any (hit t))) (fun t => hit t c)
  omega

theorem unc_keep (L : List ℕ) (c : ℕ) (hk : ∀ t ∈ unc L, hit t c = false) :
    (unc L).length ≤ (unc (c :: L)).length := by
  unfold unc
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro t ht hp
  have : hit t c = false := hk t (by unfold unc; exact List.mem_filter.2 ⟨ht, hp⟩)
  simp only [List.any_cons, this] at hp ⊢
  simpa using hp

theorem ext_claim (K : ℕ) (hK : 2 ≤ K) (hs : search (K - 2) [41120, 64250] = true) :
    ∀ {L : List ℕ}, Gen L → L.length ≤ K →
      (K - L.length < (unc L).length ∨ search (K - L.length) L = true) := by
  intro L hG
  induction hG with
  | base => intro _; right; simpa using hs
  | @step L c hG hc ih =>
    intro hlen
    simp only [List.length_cons] at hlen ⊢
    have hL := gen_len hG
    obtain ⟨k, hk1, hk2⟩ : ∃ k, K - L.length = k + 1 ∧ K - (L.length + 1) = k :=
      ⟨K - (L.length + 1), by omega, rfl⟩
    rw [hk2]
    have ih' := ih (by omega)
    rw [hk1] at ih'
    have hu := unc_len L c
    rcases ih' with h | h
    · left; omega
    · simp only [search] at h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq,
        List.all_eq_true] at h
      rcases h.2 with h | h
      · left; omega
      · have := h c (by exact hc)
        simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at this
        rcases this with h' | h'
        · left
          simp only [Bool.or_eq_false_iff] at h'
          have h1 : (unc L).length = k + 1 := by simpa using h'.1
          have h2 : ∀ t ∈ unc L, hit t c = false := by
            have := List.any_eq_false.1 h'.2
            intro t ht
            simpa using this t ht
          have := unc_keep L c h2
          omega
        · right; exact h'

theorem nt_52800 : ¬Triv (tbl 52800) :=
  not_triv_tbl _ (by decide +kernel) (by decide +kernel)
theorem nt_64908 : ¬Triv (tbl 64908) :=
  not_triv_tbl _ (by decide +kernel) (by decide +kernel)

/-- If the search succeeds, every straight-line family containing the four targets has more than
`K` classes. -/
theorem no_small (K : ℕ) (hK : 2 ≤ K) (hs : search (K - 2) [41120, 64250] = true)
    {S : Finset (BF 4)} (hS : SL S) (h1 : tbl 41120 ∈ S) (h2 : tbl 52800 ∈ S)
    (h3 : tbl 64250 ∈ S) (h4 : tbl 64908 ∈ S) : K + 1 ≤ N S := by
  by_contra hlt
  obtain ⟨L, hG, hC, hI, hlen⟩ := cover_exists hS
  have hS' : insert fA (insert fO S) = S := by
    rw [fA_eq, fO_eq, Finset.insert_eq_of_mem h3, Finset.insert_eq_of_mem h1]
  rw [hS'] at hlen
  have hLK : L.length ≤ K := by omega
  have hcl := ext_claim K hK hs hG hLK
  have hcov : ∀ t, tbl t ∈ S → ¬Triv (tbl t) → (L.any (hit t)) = true := by
    intro t ht hnt
    obtain ⟨n, hn, r, hr⟩ := hC _ ht hnt
    exact List.any_eq_true.2 ⟨n, hn, hit_of_eq hr⟩
  have hnil : unc L = [] := by
    unfold unc
    rw [List.filter_eq_nil_iff]
    intro t ht
    have : L.any (hit t) = true := by
      unfold tg at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact hcov _ h1 nt_41120
      · exact hcov _ h2 nt_52800
      · exact hcov _ h3 nt_64250
      · exact hcov _ h4 nt_64908
    simp [this]
  rcases hcl with h | h
  · rw [hnil] at h; simp at h
  · exact search_ne h (by rw [hnil]; rfl)

theorem out00 : ∀ z : Fin (2 * 2) → Bool, sort2 2 z (pos 0 0) = tbl 41120 z := by decide +kernel
theorem out01 : ∀ z : Fin (2 * 2) → Bool, sort2 2 z (pos 0 1) = tbl 52800 z := by decide +kernel
theorem out10 : ∀ z : Fin (2 * 2) → Bool, sort2 2 z (pos 1 0) = tbl 64250 z := by decide +kernel
theorem out11 : ∀ z : Fin (2 * 2) → Bool, sort2 2 z (pos 1 1) = tbl 64908 z := by decide +kernel

theorem no_small_sorter (K : ℕ) (hK : 2 ≤ K) (hs : search (K - 2) [41120, 64250] = true)
    {S : Finset (BF (2 * 2))} (hS : SL S) (hW : ∀ p, IsWire S (fun z => sort2 2 z p)) :
    K + 1 ≤ N S := by
  have hmem : ∀ (p : Fin (2 * 2)) (n : ℕ), (fun z => sort2 2 z p) = tbl n → ¬Triv (tbl n) →
      tbl n ∈ S := by
    intro p n he hn
    have := hW p
    rw [he] at this
    exact this.resolve_left fun h => hn (atom_triv h)
  exact no_small K hK hs hS (hmem _ _ (funext out00) nt_41120) (hmem _ _ (funext out01) nt_52800)
    (hmem _ _ (funext out10) nt_64250) (hmem _ _ (funext out11) nt_64908)

/-- The search statement for `K` gates in total (`K - 2` gates after AND and OR). -/
def SearchOK (K : ℕ) : Prop := search (K - 2) [41120, 64250] = true

end Sort22b

/-- **Conditional:** if the gate-list search `search (K - 2)` succeeds, two 2-bit keys need
more than `K` classes.  The search itself is a finite computation (see
`SortVsCheck/Native/Sort22Native.lean`, checked there with `native_decide` only). -/
theorem twoKeyN_two_of_search {K : ℕ} (hK : 2 ≤ K) (h : Sort22b.SearchOK K) :
    TwoKeyN 2 (K + 1) := fun S hS hW => Sort22b.no_small_sorter K hK h hS hW

/-- Conditional lower bound `4 * w` (from the search for `K = 7`). -/
theorem two_key_lower_bound_4w_of_search (h : Sort22b.SearchOK 7) {w : ℕ} (hw : 2 ≤ w)
    (C : Circuit (fullSignature 2 Bool) (2 * w) (2 * w)) (hC : Sorts B2 C) :
    4 * w ≤ C.size := by
  have := two_key_lower_bound_of_base (w₀ := 2) (B := 8) (by omega)
    (twoKeyN_two_of_search (K := 7) (by norm_num) h) hw C hC
  omega

/-- Conditional lower bound `4 * w + 1` (from the search for `K = 8`). -/
theorem two_key_lower_bound_4w_succ_of_search (h : Sort22b.SearchOK 8) {w : ℕ} (hw : 2 ≤ w)
    (C : Circuit (fullSignature 2 Bool) (2 * w) (2 * w)) (hC : Sorts B2 C) :
    4 * w + 1 ≤ C.size := by
  have := two_key_lower_bound_of_base (w₀ := 2) (B := 9) (by omega)
    (twoKeyN_two_of_search (K := 8) (by norm_num) h) hw C hC
  omega

end SortVsCheck

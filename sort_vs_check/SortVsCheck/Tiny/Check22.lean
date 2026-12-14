module

public import SortVsCheck.CheckerExact
public import Mathlib.Tactic.IntervalCases

/-!
# Two 2-bit keys: a `B₂` checker needs 5 gates (WIP)
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

namespace Chk22

/-- Index of a point of `{0,1}^3`. -/
def idx (x : Fin 3 → Bool) : ℕ := (x 0).toNat + 2 * (x 1).toNat + 4 * (x 2).toNat

theorem idx_lt (x : Fin 3 → Bool) : idx x < 8 := by
  unfold idx
  have h0 := Bool.toNat_le (x 0)
  have h1 := Bool.toNat_le (x 1)
  have h2 := Bool.toNat_le (x 2)
  omega

/-- The function with truth table `n`. -/
def tbl (n : ℕ) : BF 3 := fun x => n.testBit (idx x)

def lit (s : Bool) (a : ℕ) : ℕ := if s then 255 ^^^ a else a

theorem tbl_lit (s : Bool) (a : ℕ) : tbl (lit s a) = fun x => xor s (tbl a x) := by
  funext x
  have h := idx_lt x
  cases s
  · simp [lit]
  · simp only [lit, tbl, ite_true, Nat.testBit_xor]
    generalize idx x = i at h
    have : (255 : ℕ).testBit i = true := by interval_cases i <;> decide
    rw [this]

theorem tbl_and (a b : ℕ) : tbl (a &&& b) = fun x => tbl a x && tbl b x := by
  funext x; simp [tbl, Nat.testBit_and]

theorem tbl_xor (a b : ℕ) : tbl (a ^^^ b) = fun x => xor (tbl a x) (tbl b x) := by
  funext x; simp [tbl, Nat.testBit_xor]

theorem tbl_zero : tbl 0 = fun _ => false := by funext x; simp [tbl]

theorem tbl_x0 : tbl 170 = fun x => x 0 := by
  funext x
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> simp [tbl, idx, h0, h1, h2] <;> decide

theorem tbl_x1 : tbl 204 = fun x => x 1 := by
  funext x
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> simp [tbl, idx, h0, h1, h2] <;> decide

theorem tbl_x2 : tbl 240 = fun x => x 2 := by
  funext x
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> simp [tbl, idx, h0, h1, h2] <;> decide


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

/-! ### Candidate gates -/

def pairCands (a b : ℕ) : List ℕ :=
  [lit false a &&& lit false b, lit false a &&& lit true b, lit true a &&& lit false b,
    lit true a &&& lit true b, a ^^^ b]

def pairsFrom : List ℕ → List ℕ
  | [] => []
  | a :: rest => (a :: rest).flatMap (pairCands a) ++ pairsFrom rest

def ws (L : List ℕ) : List ℕ := 170 :: 204 :: 240 :: L

def cands (L : List ℕ) : List ℕ := pairsFrom (ws L)

theorem and_mem_pairCands (a b : ℕ) (s t : Bool) : lit s a &&& lit t b ∈ pairCands a b := by
  cases s <;> cases t <;> simp [pairCands]

theorem and_mem_pairsFrom : ∀ (W : List ℕ) (a b : ℕ), a ∈ W → b ∈ W → ∀ s t : Bool,
    lit s a &&& lit t b ∈ pairsFrom W ∧ a ^^^ b ∈ pairsFrom W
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

theorem ws_cases {L : List ℕ} {a : ℕ} (h : a ∈ ws L) : a = 170 ∨ a = 204 ∨ a = 240 ∨ a ∈ L := by
  simp only [ws, List.mem_cons] at h
  tauto


/-! ### Class lists -/

/-- Every non-trivial member of `S` is a literal of one of the codes in `L`. -/
def Cover (S : Finset (BF 3)) (L : List ℕ) : Prop :=
  ∀ g ∈ S, ¬Triv g → ∃ n ∈ L, ∃ r : Bool, g = fun x => xor r (tbl n x)

/-- Lists of gate codes built one candidate gate at a time. -/
inductive Gen : List ℕ → Prop
  | nil : Gen []
  | step {L : List ℕ} {c : ℕ} : Gen L → c ∈ cands L → Gen (c :: L)

theorem N_insert_ge (S : Finset (BF 3)) (T : BF 3) : N S ≤ N (insert T S) := by
  unfold N
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_insert] at hx ⊢
  obtain ⟨⟨g, hg, rfl⟩, hT⟩ := hx
  exact ⟨⟨g, Or.inr hg, rfl⟩, hT⟩

theorem N_insert_new (S : Finset (BF 3)) (T : BF 3) (hT : ¬Triv T)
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

theorem wire_code {S : Finset (BF 3)} {L : List ℕ} (hC : Cover S L) {u : BF 3}
    (hu : IsWire S u) :
    (∃ b, u = fun _ => b) ∨ ∃ a ∈ ws L, ∃ r : Bool, u = fun x => xor r (tbl a x) := by
  have triv_case : Triv u → (∃ b, u = fun _ => b) ∨ ∃ a ∈ ws L, ∃ r : Bool,
      u = fun x => xor r (tbl a x) := by
    rintro (⟨b, rfl⟩ | ⟨i, b, rfl⟩)
    · exact Or.inl ⟨b, rfl⟩
    · right
      fin_cases i
      · exact ⟨170, by simp [ws], b, by rw [tbl_x0]; rfl⟩
      · exact ⟨204, by simp [ws], b, by rw [tbl_x1]; rfl⟩
      · exact ⟨240, by simp [ws], b, by rw [tbl_x2]; rfl⟩
  rcases hu with hu | hu
  · exact triv_case (atom_triv hu)
  · by_cases hT : Triv u
    · exact triv_case hT
    · obtain ⟨n, hn, r, hr⟩ := hC u hu hT
      exact Or.inr ⟨n, by simp [ws, hn], r, hr⟩

theorem step_aux {S : Finset (BF 3)} {L : List ℕ} (hC : Cover S L) (op : Bool → Bool → Bool)
    {u v : BF 3} (hu : IsWire S u) (hv : IsWire S v) :
    Triv (fun x => op (u x) (v x)) ∨
    (∃ n ∈ L, ∃ r : Bool, (fun x => op (u x) (v x)) = fun x => xor r (tbl n x)) ∨
    (∃ c ∈ cands L, ∃ r : Bool, (fun x => op (u x) (v x)) = fun x => xor r (tbl c x)) := by
  have pm : ∀ (T : BF 3) (a : ℕ) (r : Bool), a ∈ ws L → T = (fun x => xor r (tbl a x)) →
      Triv T ∨ ∃ n ∈ L, ∃ r : Bool, T = fun x => xor r (tbl n x) := by
    intro T a r ha hT
    subst hT
    rcases ws_cases ha with rfl | rfl | rfl | h
    · left; exact Or.inr ⟨0, r, by rw [tbl_x0]⟩
    · left; exact Or.inr ⟨1, r, by rw [tbl_x1]⟩
    · left; exact Or.inr ⟨2, r, by rw [tbl_x2]⟩
    · right; exact ⟨a, h, r, rfl⟩
  have pm' : ∀ (T : BF 3) (a : ℕ) (r : Bool), a ∈ ws L → T = (fun x => xor r (tbl a x)) →
      Triv T ∨ (∃ n ∈ L, ∃ r : Bool, T = fun x => xor r (tbl n x)) ∨
        (∃ c ∈ cands L, ∃ r : Bool, T = fun x => xor r (tbl c x)) := by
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
      refine ⟨lit s a &&& lit t b, (and_mem_pairsFrom _ a b ha hb s t).1, r, ?_⟩
      funext x
      rw [tbl_and, tbl_lit, tbl_lit]
      exact h _ _
    · right; right
      refine ⟨a ^^^ b, (and_mem_pairsFrom _ a b ha hb false false).2, r, ?_⟩
      funext x
      rw [tbl_xor]
      exact h _ _

theorem cover_exists : ∀ {S : Finset (BF 3)}, SL S →
    ∃ L, Gen L ∧ Cover S L ∧ L.length ≤ N S := by
  intro S hS
  induction hS with
  | empty => exact ⟨[], Gen.nil, fun g hg => by simp at hg, by simp⟩
  | @step S op u v hS hu hv ih =>
    obtain ⟨L, hG, hC, hlen⟩ := ih
    have hN0 := N_insert_ge S (fun x => op (u x) (v x))
    have coverIns : ∀ L', (∀ g ∈ S, ¬Triv g → ∃ n ∈ L', ∃ r : Bool, g = fun x => xor r (tbl n x)) →
        (¬Triv (fun x => op (u x) (v x)) →
          ∃ n ∈ L', ∃ r : Bool, (fun x => op (u x) (v x)) = fun x => xor r (tbl n x)) →
        Cover (insert (fun x => op (u x) (v x)) S) L' := by
      intro L' h1 h2 g hg hgT
      rcases Finset.mem_insert.1 hg with rfl | hg
      · exact h2 hgT
      · exact h1 g hg hgT
    rcases step_aux hC op hu hv with hTr | hold | ⟨c, hc, r, hcr⟩
    · exact ⟨L, hG, coverIns L hC (fun h => absurd hTr h), hlen.trans hN0⟩
    · exact ⟨L, hG, coverIns L hC (fun _ => hold), hlen.trans hN0⟩
    · by_cases hTr : Triv (fun x => op (u x) (v x))
      · exact ⟨L, hG, coverIns L hC (fun h => absurd hTr h), hlen.trans hN0⟩
      · by_cases hex : ∃ g ∈ S, ¬Triv g ∧ norm g = norm (fun x => op (u x) (v x))
        · obtain ⟨g, hg, hgT, hgn⟩ := hex
          obtain ⟨n, hn, r', hr'⟩ := hC g hg hgT
          refine ⟨L, hG, coverIns L hC (fun _ => ⟨n, hn, ?_⟩), hlen.trans hN0⟩
          rcases norm_eq_cases hgn with h | h
          · exact ⟨r', by rw [← h, hr']⟩
          · refine ⟨!r', ?_⟩
            have : (fun x => op (u x) (v x)) = fun x => !g x := by
              funext x; have := congrFun h x; show op (u x) (v x) = !g x; rw [this]; simp
            rw [this, hr']
            funext x; cases r' <;> simp
        · push Not at hex
          have hnew := N_insert_new S (fun x => op (u x) (v x)) hTr
            (fun g hg hgT => hex g hg hgT)
          refine ⟨c :: L, Gen.step hG hc, ?_, by simp; omega⟩
          refine coverIns (c :: L) (fun g hg hgT => ?_) (fun _ => ⟨c, by simp, r, hcr⟩)
          obtain ⟨n, hn, r', hr'⟩ := hC g hg hgT
          exact ⟨n, List.mem_cons_of_mem _ hn, r', hr'⟩


/-! ### The search -/

def hit (m n : ℕ) : Bool :=
  (List.range 8).all (fun i => m.testBit i == n.testBit i) ||
    (List.range 8).all (fun i => m.testBit i != n.testBit i)

def good (m : ℕ) (L : List ℕ) : Bool := L.all fun n => !hit m n

def search (m : ℕ) : ℕ → List ℕ → Bool
  | 0, L => good m L
  | k + 1, L => good m L && (cands L).all fun c => search m k (c :: L)

theorem exists_idx : ∀ i, i < 8 → ∃ x : Fin 3 → Bool, idx x = i := by
  intro i hi
  interval_cases i
  · exact ⟨![false, false, false], by decide⟩
  · exact ⟨![true, false, false], by decide⟩
  · exact ⟨![false, true, false], by decide⟩
  · exact ⟨![true, true, false], by decide⟩
  · exact ⟨![false, false, true], by decide⟩
  · exact ⟨![true, false, true], by decide⟩
  · exact ⟨![false, true, true], by decide⟩
  · exact ⟨![true, true, true], by decide⟩

theorem hit_of_eq {m n : ℕ} {r : Bool} (h : tbl m = fun x => xor r (tbl n x)) : hit m n = true := by
  have h' : ∀ i, i < 8 → m.testBit i = xor r (n.testBit i) := by
    intro i hi
    obtain ⟨x, rfl⟩ := exists_idx i hi
    exact congrFun h x
  unfold hit
  cases r
  · simp only [Bool.or_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq]
    left
    intro i hi
    simpa using h' i hi
  · simp only [Bool.or_eq_true, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq]
    right
    intro i hi
    rw [h' i hi]; simp

theorem search_sound (m : ℕ) : ∀ {L : List ℕ}, Gen L → ∀ K, L.length ≤ K →
    search m K [] = true → search m (K - L.length) L = true := by
  intro L hG
  induction hG with
  | nil => intro K _ h; simpa using h
  | @step L c hG hc ih =>
    intro K hK h
    have ih' := ih K (by simp at hK; omega) h
    have e : K - L.length = (K - (c :: L).length) + 1 := by simp at hK ⊢; omega
    rw [e] at ih'
    simp only [search, Bool.and_eq_true, List.all_eq_true] at ih'
    exact ih'.2 c hc

theorem search_good {m : ℕ} {L : List ℕ} (hG : Gen L) {K : ℕ} (hK : L.length ≤ K)
    (h : search m K [] = true) : good m L = true := by
  have := search_sound m hG K hK h
  cases hk : K - L.length
  · rw [hk] at this; simpa [search] using this
  · rw [hk] at this; simp only [search, Bool.and_eq_true] at this; exact this.1

theorem search3 : search 212 3 [] = true := by decide +kernel


theorem tbl212_not_triv : ¬Triv (tbl 212) := fun hT =>
  triv_dep_unique hT (i := 0) (j := 1) (by decide) (z := ![false, true, false]) (c := true)
    (z' := ![false, false, false]) (c' := true) (by decide +kernel) (by decide +kernel)

/-- Majority-like function `[y₀ → (y₁ ∧ y₂)] ∧ ...` needs four classes. -/
theorem maj_N {S : Finset (BF 3)} (hS : SL S) (hM : tbl 212 ∈ S) : 4 ≤ N S := by
  by_contra hlt
  push Not at hlt
  obtain ⟨L, hG, hC, hlen⟩ := cover_exists hS
  obtain ⟨n, hn, r, hr⟩ := hC _ hM tbl212_not_triv
  have h1 := hit_of_eq (m := 212) (n := n) (r := r) (by rw [← hr])
  have h2 := search_good hG (K := 3) (by omega) search3
  unfold good at h2
  have := (List.all_eq_true.1 h2) n hn
  simp [h1] at this


/-! ### The two-key comparison on 2 + 2 bits -/

/-- Sortedness of two 2-bit keys. -/
def F : BF (2 * 2) := fun x => decide (SortedKeys x)

/-- Embedding of three free variables into the four, with the second variable of key 0 set to `1`. -/
def E (y : Fin 3 → Bool) : Fin (2 * 2) → Bool := fun p =>
  if p.val = 0 then y 0 else if p.val = 1 then true else if p.val = 2 then y 1 else y 2

theorem E_atom (p : Fin (2 * 2)) : Atom (fun y => E y p) := by
  unfold E
  by_cases h0 : p.val = 0
  · exact Or.inr ⟨0, by funext y; simp [h0]⟩
  · by_cases h1 : p.val = 1
    · exact Or.inl ⟨true, by funext y; simp [h1]⟩
    · by_cases h2 : p.val = 2
      · exact Or.inr ⟨1, by funext y; simp [h0, h1, h2]⟩
      · exact Or.inr ⟨2, by funext y; simp [h0, h1, h2]⟩

theorem F_restrict : precomp E (precomp (upd (1 : Fin (2 * 2)) true) F) = tbl 212 := by
  have key : ∀ y0 y1 y2 : Bool,
      precomp E (precomp (upd (1 : Fin (2 * 2)) true) F) ![y0, y1, y2] = tbl 212 ![y0, y1, y2] := by
    decide +kernel
  funext y
  have hy : y = ![y 0, y 1, y 2] := by
    funext i; fin_cases i <;> rfl
  rw [hy]
  exact key _ _ _

theorem F_not_triv : ¬Triv F := fun hT =>
  triv_dep_unique hT (i := (1 : Fin (2 * 2))) (j := 0) (by decide)
    (z := fun p => decide (p.val = 0 ∨ p.val = 2)) (c := true)
    (z' := fun _ => false) (c' := true) (by decide +kernel) (by decide +kernel)

theorem F_dep : ¬IndepOf (1 : Fin (2 * 2)) F := fun h => by
  have := h (fun p => decide (p.val = 0 ∨ p.val = 2)) true
  revert this
  decide +kernel

theorem five_N {S : Finset (BF (2 * 2))} (hS : SL S) (hF : F ∈ S) : 5 ≤ N S := by
  have h1 := Mask.drop_one hS (1 : Fin (2 * 2)) true ⟨F, hF, F_not_triv, F_dep⟩
  have hS1 := sl_cmp (upd (1 : Fin (2 * 2)) true) (upd_atom _ _) hS
  have hS2 := sl_cmp E E_atom hS1
  have h2 := N_cmp_le E E_atom (S.image (precomp (upd (1 : Fin (2 * 2)) true)))
  have hM : tbl 212 ∈ (S.image (precomp (upd (1 : Fin (2 * 2)) true))).image (precomp E) := by
    rw [← F_restrict]
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hF)
  have h3 := maj_N hS2 hM
  omega

end Chk22

theorem twoKeyCheckerTarget_two : TwoKeyCheckerTarget 2 := by
  intro C h
  have hw : Chk22.F = C.program.wireFunction B2 (C.outputs 0) := by
    funext x
    rw [Bool.eq_iff_iff]
    simp only [Chk22.F, decide_eq_true_eq]
    exact (h x).symm
  have hmem : Chk22.F ∈ gateSet C.program B2 := by
    have := isWire_wireFunction C.program B2 (C.outputs 0)
    rw [← hw] at this
    exact this.resolve_left fun ha => Chk22.F_not_triv (atom_triv ha)
  have hb := Chk22.five_N (sl_gateSet C.program B2 (fanInAtMost_two_full C.program)) hmem
  have hc : (gateSet C.program B2).card ≤ C.size := by
    simpa [gateSet] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin C.size)))
      (f := fun j => C.program.gateFunction B2 j))
  have := (N_le_card _).trans hc
  show 4 * 2 - 3 ≤ C.size
  omega

theorem two_key_checker_two_ge_five (C : Circuit (fullSignature 2 Bool) (2 * 2) 1)
    (h : ChecksSorted B2 C) : 5 ≤ C.size := by
  have := twoKeyCheckerTarget_two C h
  simpa using this

end SortVsCheck

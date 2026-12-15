module

public import SortVsCheck.Cell33ThetaF

/-!
# Lemma TS-A (two-sided layer lemma, per-side kill bound)

Paper source: `data/twokey/theory/twosided.md`, Lemma TS-A.  Let `S` have derivation `Der S n g op U V`
(members `g 0, …, g (n-1)`, one per non-trivial class), `Tt` the set of top variables and `Zc Tt c`
the substitution sending them to the constant `c`.  Three kinds of member indices die under `Zc Tt c`
(become trivial or repeat the class of an earlier member):

* `R` : readers, `g i = op (± z t) w` with `t ∈ Tt` (`reader_nonnew`);
* `X` : given outputs constant on `Q_c` (`ConstOn Tt c`);
* `P` : Lemma-O inputs (`LemOInput`): for an output `o' = g i`, either both inputs are members
  constant on `Q_c` (AND-type, conclusion `LemOA`) or the later input `u` is non-new (XOR-type,
  conclusion `LemOB`).

`kill_of_nonnew` (Cell33ThetaA, k8 lead) then gives `N (S|Zc) + |R ∪ X ∪ P| ≤ N S`.
Note on the reuse: `readers_drop` (TwoKeyCore) works with class lists; here the reader step is
re-proved directly in the index framework of `Der` (a reader's image is a function of the image
of its other input, hence non-new), which is what `kill_of_nonnew` consumes.  The Lemma-O
conclusions are used as the hypotheses `LemOInput` (they are exactly `LemOA`/`LemOB` of
`Cell33ThetaF.lemmaO`; `lemOInput_of_A`, `lemOInput_of_B` convert them for a `Tc`).
No axioms; the open parts (TS-C, TS-D) are not touched.
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits
open scoped Classical

namespace Theta
open BlockZero

section
variable {m : ℕ}

/-- Index `i` is a reader of a top variable: one input is a literal `± z t`, `t ∈ Tt`. -/
def ReadIdx (Tt : Finset (Fin m)) (U V : ℕ → BF m) (i : ℕ) : Prop :=
  ∃ t ∈ Tt, ∃ b, U i = lit t b ∨ V i = lit t b

/-- Lemma-O input `p` of output `g i` on side `c` (the two conclusions of `lemmaO`):
AND-type (`LemOA`): both inputs are members constant on `Q_c`, `p` one of them;
XOR-type (`LemOB`): `p = u` is the later member input, non-new under `Zc Tt c`. -/
def LemOInput (Tt : Finset (Fin m)) (g : ℕ → BF m) (U V : ℕ → BF m) (c : Bool) (i p : ℕ) : Prop :=
  (∃ ju jv, ju < i ∧ jv < i ∧ ju ≠ jv ∧ U i = g ju ∧ V i = g jv ∧
      ConstOn Tt c (g ju) ∧ ConstOn Tt c (g jv) ∧ (p = ju ∨ p = jv)) ∨
  (∃ u, u < i ∧ p = u ∧ NonNew g (Zc Tt c) u)

/-- A reader is non-new under any substitution fixing the tops to constants. -/
theorem reader_nonnew {S : Finset (BF m)} {n : ℕ} {g : ℕ → BF m}
    {op : ℕ → Bool → Bool → Bool} {U V : ℕ → BF m} (D : Der S n g op U V)
    (Tt : Finset (Fin m)) (c : Bool) {i : ℕ} (hi : i < n) (hr : ReadIdx Tt U V i) :
    NonNew g (Zc Tt c) i := by
  have he := Zc_atom Tt c
  obtain ⟨t, ht, b, hl⟩ := hr
  have hlit : ∀ z : Fin m → Bool, lit t b (Zc Tt c z) = xor b c := by
    intro z; simp [lit, Zc, ht]
  -- the other input `W`, with the gate written as `φ (W ·)`
  have key : ∀ W : BF m, (Triv W ∨ ∃ j < i, W = g j) →
      (∀ z, g i (Zc Tt c z) = (fun a => op i (xor b c) a) (W (Zc Tt c z)) ∨
            g i (Zc Tt c z) = (fun a => op i a (xor b c)) (W (Zc Tt c z))) →
      (∀ φ : Bool → Bool, (∀ z, g i (Zc Tt c z) = φ (W (Zc Tt c z))) → NonNew g (Zc Tt c) i) := by
    intro W hW _ φ hφ
    have eq : precomp (Zc Tt c) (g i) = fun y => φ (precomp (Zc Tt c) W y) := funext hφ
    rcases hW with hT | ⟨j, hj, rfl⟩
    · left; rw [eq]; exact triv_comp φ (triv_cmp _ he hT)
    · rcases comp_bool φ (precomp (Zc Tt c) (g j)) with h | h
      · left; rw [eq]; exact Or.inl h
      · by_cases hT : Triv (precomp (Zc Tt c) (g j))
        · left; rw [eq]; exact (triv_congr h).2 hT
        · right; exact ⟨j, hj, hT, by rw [eq]; exact h.symm⟩
  have hg := D.gate i hi
  rcases hl with hl | hl
  · refine key (V i) (D.wV i hi) (fun z => Or.inl ?_) (fun a => op i (xor b c) a) (fun z => ?_)
    · rw [hg]; simp only [hl, hlit]
    · rw [hg]; simp only [hl, hlit]
  · refine key (U i) (D.wU i hi) (fun z => Or.inr ?_) (fun a => op i a (xor b c)) (fun z => ?_)
    · rw [hg]; simp only [hl, hlit]
    · rw [hg]; simp only [hl, hlit]

/-- A member constant on `Q_c` is non-new under `Zc Tt c`. -/
theorem constOn_nonnew {g : ℕ → BF m} {Tt : Finset (Fin m)} {c : Bool} {i : ℕ}
    (h : ConstOn Tt c (g i)) : NonNew g (Zc Tt c) i :=
  Or.inl (triv_of_constOn h)

/-- **Lemma TS-A, per side.**  For the substitution `Zc Tt c` (all tops to `c`), with `R` readers,
`X` members constant on `Q_c` (outputs) and `P` Lemma-O inputs of non-reader outputs `O`:
`N(S|Z_c) + |R ∪ X ∪ P| ≤ N(S)`. -/
theorem ts_a_side {S : Finset (BF m)} {n : ℕ} {g : ℕ → BF m}
    {op : ℕ → Bool → Bool → Bool} {U V : ℕ → BF m} (D : Der S n g op U V)
    (Tt : Finset (Fin m)) (c : Bool) (R X P O : Finset ℕ)
    (hR : ∀ i ∈ R, i < n ∧ ReadIdx Tt U V i)
    (hX : ∀ i ∈ X, i < n ∧ ConstOn Tt c (g i))
    (_hO : ∀ i ∈ O, i < n ∧ i ∉ R)
    (hP : ∀ p ∈ P, p < n ∧ ∃ i ∈ O, LemOInput Tt g U V c i p) :
    N (S.image (precomp (Zc Tt c))) + (R ∪ X ∪ P).card ≤ N S := by
  refine kill_of_nonnew D (Zc Tt c) (Zc_atom Tt c) _ ?_
  intro i hi
  rcases Finset.mem_union.1 hi with hi | hi
  · rcases Finset.mem_union.1 hi with hi | hi
    · exact ⟨(hR i hi).1, reader_nonnew D Tt c (hR i hi).1 (hR i hi).2⟩
    · exact ⟨(hX i hi).1, constOn_nonnew (hX i hi).2⟩
  · obtain ⟨hpn, o, _, hin⟩ := hP i hi
    refine ⟨hpn, ?_⟩
    rcases hin with ⟨ju, jv, _, _, _, _, _, hu, hv, rfl | rfl⟩ | ⟨u, _, rfl, hnn⟩
    · exact constOn_nonnew hu
    · exact constOn_nonnew hv
    · exact hnn

/-- Kill count of the substitution `Zc Tt c`. -/
noncomputable def kill (S : Finset (BF m)) (Tt : Finset (Fin m)) (c : Bool) : ℕ :=
  N S - N (S.image (precomp (Zc Tt c)))

/-- **Lemma TS-A (per-side kill bound).**  `kill_c ≥ |R ∪ X ∪ P_c|`. -/
theorem ts_a_kill {S : Finset (BF m)} {n : ℕ} {g : ℕ → BF m}
    {op : ℕ → Bool → Bool → Bool} {U V : ℕ → BF m} (D : Der S n g op U V)
    (Tt : Finset (Fin m)) (c : Bool) (R X P O : Finset ℕ)
    (hR : ∀ i ∈ R, i < n ∧ ReadIdx Tt U V i)
    (hX : ∀ i ∈ X, i < n ∧ ConstOn Tt c (g i))
    (hO : ∀ i ∈ O, i < n ∧ i ∉ R)
    (hP : ∀ p ∈ P, p < n ∧ ∃ i ∈ O, LemOInput Tt g U V c i p) :
    (R ∪ X ∪ P).card ≤ kill S Tt c := by
  have := ts_a_side D Tt c R X P O hR hX hO hP
  unfold kill; omega

/-- **TS-sum.**  `kill_0 + kill_1 ≥ 2|R ∪ X| + |P_0 \ (R ∪ X)| + |P_1 \ (R ∪ X)|`
(outputs `X` constant on both `Q_0` and `Q_1`). -/
theorem ts_a_sum {S : Finset (BF m)} {n : ℕ} {g : ℕ → BF m}
    {op : ℕ → Bool → Bool → Bool} {U V : ℕ → BF m} (D : Der S n g op U V)
    (Tt : Finset (Fin m)) (R X P0 P1 O : Finset ℕ)
    (hR : ∀ i ∈ R, i < n ∧ ReadIdx Tt U V i)
    (hX : ∀ i ∈ X, i < n ∧ ConstOn Tt false (g i) ∧ ConstOn Tt true (g i))
    (hO : ∀ i ∈ O, i < n ∧ i ∉ R)
    (hP0 : ∀ p ∈ P0, p < n ∧ ∃ i ∈ O, LemOInput Tt g U V false i p)
    (hP1 : ∀ p ∈ P1, p < n ∧ ∃ i ∈ O, LemOInput Tt g U V true i p) :
    2 * (R ∪ X).card + (P0 \ (R ∪ X)).card + (P1 \ (R ∪ X)).card ≤
      kill S Tt false + kill S Tt true := by
  have h0 := ts_a_kill D Tt false R X P0 O hR (fun i hi => ⟨(hX i hi).1, (hX i hi).2.1⟩) hO hP0
  have h1 := ts_a_kill D Tt true R X P1 O hR (fun i hi => ⟨(hX i hi).1, (hX i hi).2.2⟩) hO hP1
  have e0 : (R ∪ X ∪ P0).card = (R ∪ X).card + (P0 \ (R ∪ X)).card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
  have e1 : (R ∪ X ∪ P1).card = (R ∪ X).card + (P1 \ (R ∪ X)).card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
  omega

/-- Consequence: `max (kill_0, kill_1) ≥ |R ∪ X| + (|P_0 \ RX| + |P_1 \ RX|)/2`, in the doubled form. -/
theorem ts_a_max {S : Finset (BF m)} {n : ℕ} {g : ℕ → BF m}
    {op : ℕ → Bool → Bool → Bool} {U V : ℕ → BF m} (D : Der S n g op U V)
    (Tt : Finset (Fin m)) (R X P0 P1 O : Finset ℕ)
    (hR : ∀ i ∈ R, i < n ∧ ReadIdx Tt U V i)
    (hX : ∀ i ∈ X, i < n ∧ ConstOn Tt false (g i) ∧ ConstOn Tt true (g i))
    (hO : ∀ i ∈ O, i < n ∧ i ∉ R)
    (hP0 : ∀ p ∈ P0, p < n ∧ ∃ i ∈ O, LemOInput Tt g U V false i p)
    (hP1 : ∀ p ∈ P1, p < n ∧ ∃ i ∈ O, LemOInput Tt g U V true i p) :
    2 * (R ∪ X).card + (P0 \ (R ∪ X)).card + (P1 \ (R ∪ X)).card ≤
      2 * max (kill S Tt false) (kill S Tt true) := by
  have := ts_a_sum D Tt R X P0 P1 O hR hX hO hP0 hP1
  omega

end

/-! ### Bridge to `lemmaO` (three-top case) -/

section
variable {m : ℕ} (T : Tc m)

theorem lemOInput_of_A {i : ℕ} (h : LemOA T i) :
    ∃ c ju jv, LemOInput T.Tt T.g T.U T.V c i ju ∧ LemOInput T.Tt T.g T.U T.V c i jv := by
  obtain ⟨c, ju, jv, hju, hjv, hne, hU, hV, hcu, hcv⟩ := h
  exact ⟨c, ju, jv, Or.inl ⟨ju, jv, hju, hjv, hne, hU, hV, hcu, hcv, Or.inl rfl⟩,
    Or.inl ⟨ju, jv, hju, hjv, hne, hU, hV, hcu, hcv, Or.inr rfl⟩⟩

theorem lemOInput_of_B {i : ℕ} (h : LemOB T i) :
    ∃ u, u < i ∧ ∀ c, LemOInput T.Tt T.g T.U T.V c i u := by
  obtain ⟨u, hu, _, _, _, _, hnn, _⟩ := h
  exact ⟨u, hu, fun c => Or.inr ⟨u, hu, rfl, hnn c⟩⟩

end

end Theta
end SortVsCheck


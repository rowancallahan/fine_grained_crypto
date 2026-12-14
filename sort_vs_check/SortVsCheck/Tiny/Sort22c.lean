module

public import SortVsCheck.Tiny.Sort22b
public import SortVsCheck.TwoKeyFive

/-!
# Two 2-bit keys: at least eight classes, kernel-checked

Forced shape: fixing the variable `t ∈ {a0, b0}` read by the first non-symmetric gate loses three
classes, so a family with at most seven classes restricts to a family with at most four classes.
Such a restricted family is rigid (all its classes lie in a short explicit list, found by an
exhaustive gate-list search), and this prunes the gate-list search for the whole family.
-/

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits
open scoped Classical

namespace Sort22c

open Sort22b

/-! ### Restriction on truth tables -/

/-- Truth table of `f` with the variable at bit position `p` (`0` or `2`) fixed to `c`. -/
def rs (p : ℕ) (c : Bool) (n : ℕ) : ℕ :=
  let m := (if c then n >>> (2 ^ p) else n) &&& (if p == 0 then 0x5555 else 0x0F0F)
  m ||| (m <<< (2 ^ p))

def tv (p : ℕ) (h : p = 0 ∨ p = 2) : Fin 4 := ⟨p, by omega⟩

@[simp] theorem tbm_a0 : Nat.testBit 21845 0 = true := by decide
@[simp] theorem tbm_a1 : Nat.testBit 21845 1 = false := by decide
@[simp] theorem tbm_a2 : Nat.testBit 21845 2 = true := by decide
@[simp] theorem tbm_a3 : Nat.testBit 21845 3 = false := by decide
@[simp] theorem tbm_a4 : Nat.testBit 21845 4 = true := by decide
@[simp] theorem tbm_a5 : Nat.testBit 21845 5 = false := by decide
@[simp] theorem tbm_a6 : Nat.testBit 21845 6 = true := by decide
@[simp] theorem tbm_a7 : Nat.testBit 21845 7 = false := by decide
@[simp] theorem tbm_a8 : Nat.testBit 21845 8 = true := by decide
@[simp] theorem tbm_a9 : Nat.testBit 21845 9 = false := by decide
@[simp] theorem tbm_a10 : Nat.testBit 21845 10 = true := by decide
@[simp] theorem tbm_a11 : Nat.testBit 21845 11 = false := by decide
@[simp] theorem tbm_a12 : Nat.testBit 21845 12 = true := by decide
@[simp] theorem tbm_a13 : Nat.testBit 21845 13 = false := by decide
@[simp] theorem tbm_a14 : Nat.testBit 21845 14 = true := by decide
@[simp] theorem tbm_a15 : Nat.testBit 21845 15 = false := by decide
@[simp] theorem tbm_b0 : Nat.testBit 3855 0 = true := by decide
@[simp] theorem tbm_b1 : Nat.testBit 3855 1 = true := by decide
@[simp] theorem tbm_b2 : Nat.testBit 3855 2 = true := by decide
@[simp] theorem tbm_b3 : Nat.testBit 3855 3 = true := by decide
@[simp] theorem tbm_b4 : Nat.testBit 3855 4 = false := by decide
@[simp] theorem tbm_b5 : Nat.testBit 3855 5 = false := by decide
@[simp] theorem tbm_b6 : Nat.testBit 3855 6 = false := by decide
@[simp] theorem tbm_b7 : Nat.testBit 3855 7 = false := by decide
@[simp] theorem tbm_b8 : Nat.testBit 3855 8 = true := by decide
@[simp] theorem tbm_b9 : Nat.testBit 3855 9 = true := by decide
@[simp] theorem tbm_b10 : Nat.testBit 3855 10 = true := by decide
@[simp] theorem tbm_b11 : Nat.testBit 3855 11 = true := by decide
@[simp] theorem tbm_b12 : Nat.testBit 3855 12 = false := by decide
@[simp] theorem tbm_b13 : Nat.testBit 3855 13 = false := by decide
@[simp] theorem tbm_b14 : Nat.testBit 3855 14 = false := by decide
@[simp] theorem tbm_b15 : Nat.testBit 3855 15 = false := by decide

theorem tbl_rs0 (c : Bool) (n : ℕ) :
    precomp (upd (0 : Fin 4) c) (tbl n) = tbl (rs 0 c n) := by
  funext z
  have hz : z = ![z 0, z 1, z 2, z 3] := by funext i; fin_cases i <;> rfl
  rw [hz]
  cases z 0 <;> cases z 1 <;> cases z 2 <;> cases c <;> cases z 3 <;>
    simp [precomp, tbl, rs, idx, upd, Function.update, Nat.testBit_or, Nat.testBit_and,
      Nat.testBit_shiftLeft, Nat.testBit_shiftRight]

theorem tbl_rs2 (c : Bool) (n : ℕ) :
    precomp (upd (2 : Fin 4) c) (tbl n) = tbl (rs 2 c n) := by
  funext z
  have hz : z = ![z 0, z 1, z 2, z 3] := by funext i; fin_cases i <;> rfl
  rw [hz]
  cases z 0 <;> cases z 1 <;> cases z 2 <;> cases c <;> cases z 3 <;>
    simp [precomp, tbl, rs, idx, upd, Function.update, Nat.testBit_or, Nat.testBit_and,
      Nat.testBit_shiftLeft, Nat.testBit_shiftRight]

theorem tbl_rs {p : ℕ} (hp : p = 0 ∨ p = 2) (c : Bool) (n : ℕ) :
    precomp (upd (tv p hp) c) (tbl n) = tbl (rs p c n) := by
  rcases hp with rfl | rfl
  · exact tbl_rs0 c n
  · exact tbl_rs2 c n

/-! ### Generated lists with a base and an admissibility filter -/

inductive GenA (B : List ℕ) (adm : ℕ → Bool) : List ℕ → Prop
  | base : GenA B adm B
  | step {L : List ℕ} {c : ℕ} : GenA B adm L → c ∈ pairsFrom (ws L) → adm c = true →
      newc L c = true → GenA B adm (c :: L)

theorem genA_sub {B : List ℕ} {adm : ℕ → Bool} {L : List ℕ} (h : GenA B adm L) :
    ∀ n ∈ B, n ∈ L := by
  induction h with
  | base => intro n hn; exact hn
  | step _ _ _ _ ih => intro n hn; exact List.mem_cons_of_mem _ (ih n hn)

theorem genA_len {B : List ℕ} {adm : ℕ → Bool} {L : List ℕ} (h : GenA B adm L) :
    B.length ≤ L.length := by
  induction h with
  | base => exact le_refl _
  | step _ _ _ _ ih => simp; omega

theorem cover_exists_gen (X : Finset (BF 4)) (B : List ℕ) (adm : ℕ → Bool)
    (hBX : ∀ n ∈ B, ∃ g ∈ X, ¬Triv g ∧ ∃ r : Bool, g = fun x => xor r (tbl n x))
    (hXB : ∀ g ∈ X, ¬Triv g → ∃ n ∈ B, ∃ r : Bool, g = fun x => xor r (tbl n x))
    (hB : B.length ≤ N X) :
    ∀ {S : Finset (BF 4)}, SL S →
      (∀ f ∈ S, ¬Triv f → ∀ n r, f = (fun x => xor r (tbl n x)) → adm n = true) →
      ∃ L, GenA B adm L ∧ Cover S L ∧
        (∀ n ∈ L, ∃ g ∈ S ∪ X, ¬Triv g ∧ ∃ r : Bool, g = fun x => xor r (tbl n x)) ∧
        L.length ≤ N (S ∪ X) := by
  intro S hS
  induction hS with
  | empty =>
    intro _
    refine ⟨B, GenA.base, fun g hg => by simp at hg, ?_, by simpa using hB⟩
    intro n hn
    obtain ⟨g, hg, h⟩ := hBX n hn
    exact ⟨g, by simpa using hg, h⟩
  | @step S op u v hS hu hv ih =>
    intro hadm
    obtain ⟨L, hG, hC, hI, hlen⟩ := ih (fun f hf => hadm f (Finset.mem_insert_of_mem hf))
    have hstep := step_aux hC op hu hv
    set T : BF 4 := fun x => op (u x) (v x) with hTdef
    have hsubS : S ∪ X ⊆ insert T S ∪ X :=
      Finset.union_subset_union (Finset.subset_insert _ _) (le_refl _)
    have hmono : N (S ∪ X) ≤ N (insert T S ∪ X) := N_mono hsubS
    have keepL : (Triv T ∨ ∃ n ∈ L, ∃ r : Bool, T = fun x => xor r (tbl n x)) →
        ∃ L, GenA B adm L ∧ Cover (insert T S) L ∧
          (∀ n ∈ L, ∃ g ∈ insert T S ∪ X, ¬Triv g ∧
            ∃ r : Bool, g = fun x => xor r (tbl n x)) ∧
          L.length ≤ N (insert T S ∪ X) := by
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
      by_cases hex : ∃ g ∈ S ∪ X, ¬Triv g ∧ norm g = norm T
      · obtain ⟨g, hg, hgT, hgn⟩ := hex
        have hcode : ∃ n ∈ L, ∃ r' : Bool, g = fun x => xor r' (tbl n x) := by
          rcases Finset.mem_union.1 hg with hg | hg
          · exact hC g hg hgT
          · obtain ⟨n, hn, r', hr'⟩ := hXB g hg hgT
            exact ⟨n, genA_sub hG n hn, r', hr'⟩
        obtain ⟨n, hn, r', hr'⟩ := hcode
        obtain ⟨r2, hr2⟩ := lit_of_norm hr' hgn
        exact keepL (Or.inr ⟨n, hn, r2, hr2⟩)
      · push Not at hex
        have hnew := N_insert_new (S ∪ X) T hTr hex
        have hins : insert T S ∪ X = insert T (S ∪ X) := by
          ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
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
        have hadmc : adm c = true := hadm T (Finset.mem_insert_self _ _) hTr c r hcr
        refine ⟨c :: L, GenA.step hG hc hadmc hnc, ?_, ?_, ?_⟩
        · intro g hg hgT
          rcases Finset.mem_insert.1 hg with rfl | hg
          · exact ⟨c, by simp, r, hcr⟩
          · obtain ⟨n, hn, r', hr'⟩ := hC g hg hgT
            exact ⟨n, List.mem_cons_of_mem _ hn, r', hr'⟩
        · intro n hn
          rcases List.mem_cons.1 hn with rfl | hn
          · exact ⟨T, by rw [hins]; exact Finset.mem_insert_self _ _, hTr, r, hcr⟩
          · obtain ⟨g, hg, h⟩ := hI n hn
            exact ⟨g, hsubS hg, h⟩
        · rw [hins]
          simp only [List.length_cons]
          omega

/-! ### The generic pruned search -/

def uncT (tg L : List ℕ) : List ℕ := tg.filter fun t => !(L.any (hit t))

/-- `gsearch k L = true`: no extension of `L` by at most `k` admissible gates covers all the
targets `tg` unless `fin` holds of the covering list. -/
def gsearch (adm : ℕ → Bool) (tg : List ℕ) (fin : List ℕ → Bool) : ℕ → List ℕ → Bool
  | 0, L => if (uncT tg L).length == 0 then fin L else true
  | k + 1, L =>
    let u := uncT tg L
    if u.length == 0 then fin L else
      decide (k + 1 < u.length) ||
        (pairsFrom (ws L)).all fun x =>
          !(adm x && (u.length != k + 1 || u.any (fun t => hit t x)) && newc L x) ||
            gsearch adm tg fin k (x :: L)

theorem countP_le_one' {α : Type} (l : List α) (h : α → Bool)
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

theorem countP_split' {α : Type} (l : List α) (p h : α → Bool) :
    l.countP p ≤ l.countP (fun a => p a && !h a) + l.countP h := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons]
    cases hp : p a <;> cases hh : h a <;> simp <;> omega

theorem uncT_len (tg : List ℕ) (htg : tg.Pairwise (fun a b => hit a b = false)) (L : List ℕ)
    (c : ℕ) : (uncT tg L).length ≤ (uncT tg (c :: L)).length + 1 := by
  have e1 : (uncT tg L).length = tg.countP (fun t => !(L.any (hit t))) := by
    unfold uncT; rw [List.countP_eq_length_filter]
  have e2 : (uncT tg (c :: L)).length =
      tg.countP (fun t => !(L.any (hit t)) && !(hit t c)) := by
    unfold uncT; rw [List.countP_eq_length_filter]
    congr 1
    apply List.filter_congr
    intro t _
    simp only [List.any_cons]
    cases hit t c <;> cases L.any (hit t) <;> rfl
  have e3 : tg.countP (fun t => hit t c) ≤ 1 := by
    apply countP_le_one'
    exact htg.imp (fun hab h1 h2 => hit_two hab h1 h2)
  have := countP_split' tg (fun t => !(L.any (hit t))) (fun t => hit t c)
  omega

theorem uncT_keep (tg : List ℕ) (L : List ℕ) (c : ℕ) (hk : ∀ t ∈ uncT tg L, hit t c = false) :
    (uncT tg L).length ≤ (uncT tg (c :: L)).length := by
  unfold uncT
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro t ht hp
  have : hit t c = false := hk t (by unfold uncT; exact List.mem_filter.2 ⟨ht, hp⟩)
  simp only [List.any_cons, this] at hp ⊢
  simpa using hp

theorem gsearch_sound (adm : ℕ → Bool) (tg : List ℕ) (fin : List ℕ → Bool)
    (htg : tg.Pairwise (fun a b => hit a b = false)) (B : List ℕ) (K : ℕ)
    (hfin : ∀ L, fin L = true → K ≤ L.length)
    (hK : B.length ≤ K) (hs : gsearch adm tg fin (K - B.length) B = true) :
    ∀ {L : List ℕ}, GenA B adm L → L.length ≤ K →
      (K - L.length < (uncT tg L).length ∨ gsearch adm tg fin (K - L.length) L = true) := by
  intro L hG
  induction hG with
  | base => intro _; right; exact hs
  | @step L c hG hc hadmc hnc ih =>
    intro hlen
    simp only [List.length_cons] at hlen ⊢
    have hL := genA_len hG
    obtain ⟨k, hk1, hk2⟩ : ∃ k, K - L.length = k + 1 ∧ K - (L.length + 1) = k :=
      ⟨K - (L.length + 1), by omega, rfl⟩
    rw [hk2]
    have ih' := ih (by omega)
    rw [hk1] at ih'
    have hu := uncT_len tg htg L c
    rcases ih' with h | h
    · left; omega
    · simp only [gsearch] at h
      by_cases h0 : (uncT tg L).length = 0
      · exfalso
        simp only [h0, beq_self_eq_true, if_true] at h
        have := hfin L h
        omega
      · have h0' : ((uncT tg L).length == 0) = false := by simpa using h0
        simp only [h0', Bool.false_eq_true, if_false, Bool.or_eq_true, decide_eq_true_eq,
          List.all_eq_true] at h
        rcases h with h | h
        · left; omega
        · have := h c hc
          rw [hadmc, hnc, Bool.true_and, Bool.and_true] at this
          by_cases hcond : (((uncT tg L).length != k + 1) ||
              (uncT tg L).any (fun t => hit t c)) = true
          · right
            rw [hcond] at this
            simpa using this
          · left
            simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcond
            have h2 : ∀ t ∈ uncT tg L, hit t c = false := by
              have := List.any_eq_false.1 hcond.2
              intro t ht
              simpa using this t ht
            have := uncT_keep tg L c h2
            omega

theorem gsearch_cover (adm : ℕ → Bool) (tg : List ℕ) (fin : List ℕ → Bool)
    (htg : tg.Pairwise (fun a b => hit a b = false)) (B : List ℕ) (K : ℕ)
    (hfin : ∀ L, fin L = true → K ≤ L.length)
    (hK : B.length ≤ K) (hs : gsearch adm tg fin (K - B.length) B = true)
    {L : List ℕ} (hG : GenA B adm L) (hlen : L.length ≤ K) (hu : uncT tg L = []) :
    fin L = true := by
  rcases gsearch_sound adm tg fin htg B K hfin hK hs hG hlen with h | h
  · rw [hu] at h; simp at h
  · cases hm : K - L.length with
    | zero => rw [hm] at h; simpa [gsearch, hu] using h
    | succ k => rw [hm] at h; simpa [gsearch, hu] using h

/-! ### Lemma K for an arbitrary constant -/

theorem triv_upd_two_c {m : ℕ} {x y t : Fin m} (hxy : x ≠ y) (ht : t = x ∨ t = y) (c : Bool)
    (φ : Bool → Bool → Bool) :
    Triv (precomp (upd t c) (fun z : Fin m → Bool => φ (z x) (z y))) := by
  rcases ht with rfl | rfl
  · have e : precomp (upd t c) (fun z : Fin m → Bool => φ (z t) (z y)) =
        fun z => (fun b => φ c b) (z y) := by
      funext z; simp [precomp, upd_ne hxy.symm]
    rw [e]; exact triv_one (fun b => φ c b) y
  · have e : precomp (upd t c) (fun z : Fin m → Bool => φ (z x) (z t)) =
        fun z => (fun b => φ b c) (z x) := by
      funext z; simp [precomp, upd_ne hxy]
    rw [e]; exact triv_one (fun b => φ b c) x

theorem stepAc {m : ℕ} {S : Finset (BF m)} {x y t : Fin m} (hxy : x ≠ y) (ht : t = x ∨ t = y)
    (c : Bool)
    (hm : (fun z : Fin m → Bool => z x && z y) ∈ S)
    (hM : (fun z : Fin m → Bool => z x || z y) ∈ S)
    {g : BF m} (hg : g ∈ S) (hgT : ¬Triv g) (hgP : ¬Sym2 x y g)
    (hgc : Triv (precomp (upd t c) g) ∨ ∃ h ∈ S, ¬Triv h ∧ Sym2 x y h ∧
      norm (precomp (upd t c) h) = norm (precomp (upd t c) g)) :
    N (S.image (precomp (upd t c))) + 3 ≤ N S := by
  set a : BF m := fun z => z x && z y with ha
  set o : BF m := fun z => z x || z y with ho
  have sa : Sym2 x y a := fun z => by simp [ha, Bool.and_comm]
  have so : Sym2 x y o := fun z => by simp [ho, Bool.or_comm]
  have hag : norm a ≠ norm g := fun e => hgP (closed_norm sym2_op e sa)
  have hog : norm o ≠ norm g := fun e => hgP (closed_norm sym2_op e so)
  have hao : norm a ≠ norm o := and_or_norm_ne hxy
  have ta : Triv (precomp (upd t c) a) := triv_upd_two_c hxy ht c (fun b d => b && d)
  have tO : Triv (precomp (upd t c) o) := triv_upd_two_c hxy ht c (fun b d => b || d)
  have key := drop_set (upd t c) (upd_atom t c) (S := S) {norm a, norm o, norm g} ?_ ?_
  · have hc : ({norm a, norm o, norm g} : Finset (BF m)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hao, hag]), Finset.card_pair hog]
    rwa [hc] at key
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact ⟨a, hm, and_not_triv' hxy, rfl⟩
    · exact ⟨o, hM, or_not_triv' hxy, rfl⟩
    · exact ⟨g, hg, hgT, rfl⟩
  · intro f hf hfK
    simp only [Finset.mem_insert, Finset.mem_singleton] at hfK
    rcases hfK with e | e | e
    · exact Or.inl ((triv_congr (cmp_congr _ e)).2 ta)
    · exact Or.inl ((triv_congr (cmp_congr _ e)).2 tO)
    · rcases hgc with hT | ⟨h, hh, hhT, hhP, heq⟩
      · exact Or.inl ((triv_congr (cmp_congr _ e)).2 hT)
      · by_cases e1 : norm h = norm a
        · exact Or.inl ((triv_congr (cmp_congr _ e)).2 ((triv_congr heq).1
            ((triv_congr (cmp_congr _ e1)).2 ta)))
        by_cases e2 : norm h = norm o
        · exact Or.inl ((triv_congr (cmp_congr _ e)).2 ((triv_congr heq).1
            ((triv_congr (cmp_congr _ e2)).2 tO)))
        refine Or.inr ⟨h, hh, hhT, ?_, heq.trans (cmp_congr _ e).symm⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨e1, e2, fun e3 => hgP (closed_norm sym2_op e3 hhP)⟩

end Sort22c
end SortVsCheck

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
def gsearch (adm : ℕ → Bool) (bud : List ℕ → Bool) (tg : List ℕ) (fin : List ℕ → Bool) :
    ℕ → List ℕ → Bool
  | 0, L => if (uncT tg L).length == 0 then fin L else true
  | k + 1, L =>
    let u := uncT tg L
    if u.length == 0 then fin L else
      decide (k + 1 < u.length) ||
        (pairsFrom (ws L)).all fun x =>
          !((u.length != k + 1 || u.any (fun t => hit t x)) && adm x && newc L x &&
              bud (x :: L)) || gsearch adm bud tg fin k (x :: L)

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

theorem gsearch_sound (adm : ℕ → Bool) (bud : List ℕ → Bool) (tg : List ℕ) (fin : List ℕ → Bool)
    (htg : tg.Pairwise (fun a b => hit a b = false)) (B : List ℕ) (K : ℕ)
    (hbud : ∀ (L : List ℕ) (c : ℕ), B.length ≤ L.length → bud (c :: L) = true → bud L = true)
    (hfin : ∀ L, fin L = true → K ≤ L.length)
    (hK : B.length ≤ K) (hs : gsearch adm bud tg fin (K - B.length) B = true) :
    ∀ {L : List ℕ}, GenA B adm L → bud L = true → L.length ≤ K →
      (K - L.length < (uncT tg L).length ∨ gsearch adm bud tg fin (K - L.length) L = true) := by
  intro L hG
  induction hG with
  | base => intro _ _; right; exact hs
  | @step L c hG hc hadmc hnc ih =>
    intro hbc hlen
    simp only [List.length_cons] at hlen ⊢
    have hL := genA_len hG
    obtain ⟨k, hk1, hk2⟩ : ∃ k, K - L.length = k + 1 ∧ K - (L.length + 1) = k :=
      ⟨K - (L.length + 1), by omega, rfl⟩
    rw [hk2]
    have ih' := ih (hbud L c (genA_len hG) hbc) (by omega)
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
          simp only [hadmc, hnc, hbc, Bool.and_true] at this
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

theorem gsearch_cover (adm : ℕ → Bool) (bud : List ℕ → Bool) (tg : List ℕ)
    (fin : List ℕ → Bool)
    (htg : tg.Pairwise (fun a b => hit a b = false)) (B : List ℕ) (K : ℕ)
    (hbud : ∀ (L : List ℕ) (c : ℕ), B.length ≤ L.length → bud (c :: L) = true → bud L = true)
    (hfin : ∀ L, fin L = true → K ≤ L.length)
    (hK : B.length ≤ K) (hs : gsearch adm bud tg fin (K - B.length) B = true)
    {L : List ℕ} (hG : GenA B adm L) (hbL : bud L = true) (hlen : L.length ≤ K) (hu : uncT tg L = []) :
    fin L = true := by
  rcases gsearch_sound adm bud tg fin htg B K hbud hfin hK hs hG hbL hlen with h | h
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

/-! ### Rigidity of small restricted families -/

theorem triv_xor_iff {m : ℕ} {g : BF m} (r : Bool) : Triv (fun x => xor r (g x)) ↔ Triv g := by
  cases r
  · simp
  · simpa using triv_not_iff

def rtriv (m : ℕ) : Bool := hit m 0 || atoms.any (hit m)

def inU (U : List ℕ) (n : ℕ) : Bool := U.any (hit n)

theorem tbl_zero0 : tbl 0 = fun _ => false := tbl_zero_of_masked (by decide)

theorem rtriv_of_triv {m : ℕ} (h : Triv (tbl m)) : rtriv m = true := by
  unfold rtriv
  rcases h with ⟨b, hb⟩ | ⟨i, b, hb⟩
  · have : hit m 0 = true := hit_of_eq (r := b) (by rw [hb, tbl_zero0]; funext x; simp)
    simp [this]
  · have key : ∃ a ∈ atoms, hit m a = true := by
      fin_cases i
      · exact ⟨43690, by simp [atoms], hit_of_eq (r := b) (by rw [hb]; funext x; rw [tbl_atom0 x]; rfl)⟩
      · exact ⟨52428, by simp [atoms], hit_of_eq (r := b) (by rw [hb]; funext x; rw [tbl_atom1 x]; rfl)⟩
      · exact ⟨61680, by simp [atoms], hit_of_eq (r := b) (by rw [hb]; funext x; rw [tbl_atom2 x]; rfl)⟩
      · exact ⟨65280, by simp [atoms], hit_of_eq (r := b) (by rw [hb]; funext x; rw [tbl_atom3 x]; rfl)⟩
    obtain ⟨a, ha, h⟩ := key
    have : atoms.any (hit m) = true := List.any_eq_true.2 ⟨a, ha, h⟩
    simp [this]

/-- Final test of a rigidity list: four classes, all in `U`. -/
def finR (U : List ℕ) (L : List ℕ) : Bool := L.length == 4 && L.all (inU U)

def indepAdm (p : ℕ) (c : Bool) (n : ℕ) : Bool := hit (rs p c n) n

theorem precomp_upd_indep {t : Fin 4} (c : Bool) {f : BF 4} (hf : IndepOf t f) :
    precomp (upd t c) f = f := by
  funext z; exact hf z c

theorem indep_precomp {t : Fin 4} (c c' : Bool) (f : BF 4) :
    IndepOf t (precomp (upd t c) f) := by
  intro z c''
  simp [precomp, upd]

theorem rigid {p : ℕ} (hp : p = 0 ∨ p = 2) (c : Bool) (tg U : List ℕ)
    (htg : tg.Pairwise (fun a b => hit a b = false))
    (hs : gsearch (indepAdm p c) (fun _ => true) tg (finR U) 4 [] = true)
    {S' : Finset (BF 4)} (hS' : SL S') (hind : ∀ f ∈ S', IndepOf (tv p hp) f)
    (htgS : ∀ t ∈ tg, tbl t ∈ S') (htgN : ∀ t ∈ tg, ¬Triv (tbl t)) (hN : N S' ≤ 4) :
    4 ≤ N S' ∧ ∀ f ∈ S', ¬Triv f → ∃ u ∈ U, ∃ r : Bool, f = fun x => xor r (tbl u x) := by
  have hadm : ∀ f ∈ S', ¬Triv f → ∀ n r, f = (fun x => xor r (tbl n x)) →
      indepAdm p c n = true := by
    intro f hf _ n r hfn
    unfold indepAdm
    apply hit_of_eq (r := false)
    rw [← tbl_rs hp c n]
    have e1 : ∀ z, tbl n z = xor r (f z) := by
      intro z
      have h : f z = xor r (tbl n z) := congrFun hfn z
      rw [h]; cases r <;> cases tbl n z <;> rfl
    funext z
    show tbl n (upd (tv p hp) c z) = xor false (tbl n z)
    rw [e1 (upd (tv p hp) c z), hind f hf z c, ← e1 z]
    simp
  obtain ⟨L, hG, hC, hI, hlen⟩ := cover_exists_gen ∅ [] (indepAdm p c)
    (by simp) (by simp) (by simp) hS' hadm
  rw [Finset.union_empty] at hlen
  have hu : uncT tg L = [] := by
    unfold uncT
    rw [List.filter_eq_nil_iff]
    intro t ht
    obtain ⟨n, hn, r, hr⟩ := hC _ (htgS t ht) (htgN t ht)
    have : L.any (hit t) = true := List.any_eq_true.2 ⟨n, hn, hit_of_eq hr⟩
    simp [this]
  have hfin := gsearch_cover (indepAdm p c) (fun _ => true) tg (finR U) htg [] 4 (fun _ _ _ h => h)
    (by intro L h; unfold finR at h; simp at h; omega) (by simp) (by simpa using hs) hG rfl
    (by omega) hu
  unfold finR at hfin
  simp only [Bool.and_eq_true, List.all_eq_true] at hfin
  have h4 : L.length = 4 := by simpa using hfin.1
  refine ⟨by omega, ?_⟩
  intro f hf hfT
  obtain ⟨n, hn, r, hr⟩ := hC f hf hfT
  have hnU := hfin.2 n hn
  unfold inU at hnU
  obtain ⟨u, hu', hhit⟩ := List.any_eq_true.1 hnU
  obtain ⟨r2, hr2⟩ := hit_imp hhit
  refine ⟨u, hu', xor r r2, ?_⟩
  rw [hr]
  funext x
  have h2 : tbl n x = xor r2 (tbl u x) := congrFun hr2 x
  show xor r (tbl n x) = xor (xor r r2) (tbl u x)
  rw [h2]
  cases r <;> cases r2 <;> cases tbl u x <;> rfl

/-! ### The main search -/

def okc (p : ℕ) (c : Bool) (U : List ℕ) (n : ℕ) : Bool := rtriv (rs p c n) || inU U (rs p c n)

def admM (p : ℕ) (U0 U1 : List ℕ) (n : ℕ) : Bool := okc p false U0 n && okc p true U1 n

def tgM : List ℕ := [41120, 52800, 64250, 64908]

theorem code_ok {p : ℕ} (hp : p = 0 ∨ p = 2) (c : Bool) (U : List ℕ) {S : Finset (BF 4)}
    (hrig : ∀ f ∈ S.image (precomp (upd (tv p hp) c)), ¬Triv f →
      ∃ u ∈ U, ∃ r : Bool, f = fun x => xor r (tbl u x))
    {f : BF 4} (hf : f ∈ S) (hfT : ¬Triv f) {n : ℕ} {r : Bool}
    (hfn : f = fun x => xor r (tbl n x)) : okc p c U n = true := by
  unfold okc
  have e : precomp (upd (tv p hp) c) f = fun z => xor r (tbl (rs p c n) z) := by
    rw [← tbl_rs hp c n]
    funext z
    simp only [precomp]
    have h : f (upd (tv p hp) c z) = xor r (tbl n (upd (tv p hp) c z)) :=
      congrFun hfn (upd (tv p hp) c z)
    exact h
  by_cases hT : Triv (precomp (upd (tv p hp) c) f)
  · rw [e, triv_xor_iff] at hT
    simp [rtriv_of_triv hT]
  · obtain ⟨u, hu, r2, hr2⟩ := hrig _ (Finset.mem_image_of_mem _ hf) hT
    have : inU U (rs p c n) = true := by
      unfold inU
      refine List.any_eq_true.2 ⟨u, hu, hit_of_eq (r := xor r r2) ?_⟩
      funext z
      have h1 : xor r (tbl (rs p c n) z) = xor r2 (tbl u z) := by
        have := congrFun e z
        have h3 := congrFun hr2 z
        rw [← this]; exact h3
      show tbl (rs p c n) z = xor (xor r r2) (tbl u z)
      cases r <;> cases r2 <;> cases hh : tbl (rs p c n) z <;> cases hu' : tbl u z <;>
        simp_all
    simp [this]

theorem fA_nt : ¬Triv fA := by rw [fA_eq]; exact nt_41120
theorem fO_nt : ¬Triv fO := by rw [fO_eq]; exact nt_64250

/-! ### The budget: at most one dead gate per restriction -/

theorem triv_of_rtriv {m : ℕ} (h : rtriv m = true) : Triv (tbl m) := by
  unfold rtriv at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨r, hr⟩ := hit_imp h
    rw [hr, tbl_zero0]
    exact Or.inl ⟨r, by funext x; simp⟩
  · obtain ⟨a, ha, h⟩ := List.any_eq_true.1 h
    obtain ⟨r, hr⟩ := hit_imp h
    simp only [atoms, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact Or.inr ⟨0, r, by rw [hr]; funext x; rw [tbl_atom0 x]⟩
    · exact Or.inr ⟨1, r, by rw [hr]; funext x; rw [tbl_atom1 x]⟩
    · exact Or.inr ⟨2, r, by rw [hr]; funext x; rw [tbl_atom2 x]⟩
    · exact Or.inr ⟨3, r, by rw [hr]; funext x; rw [tbl_atom3 x]⟩

/-- Number of dead gates (trivial or repeating an earlier class) after restriction. -/
def badc (p : ℕ) (c : Bool) : List ℕ → ℕ
  | [] => 0
  | n :: l => badc p c l +
      (if (rtriv (rs p c n) || l.any (fun m => hit (rs p c n) (rs p c m))) = true then 1 else 0)

/-- Budget: at most one dead gate for each constant (the base `[AND, OR]` is excluded). -/
def bud (p : ℕ) (L : List ℕ) : Bool :=
  decide (badc p false (L.take (L.length - 2)) ≤ 1) &&
    decide (badc p true (L.take (L.length - 2)) ≤ 1)

theorem bud_hered (p : ℕ) (L : List ℕ) (c : ℕ) (h2 : 2 ≤ L.length)
    (h : bud p (c :: L) = true) : bud p L = true := by
  unfold bud at h ⊢
  have e : (c :: L).take ((c :: L).length - 2) = c :: L.take (L.length - 2) := by
    have : (c :: L).length - 2 = (L.length - 2) + 1 := by simp; omega
    rw [this, List.take_succ_cons]
  rw [e] at h
  have key : ∀ b : Bool, badc p b (L.take (L.length - 2)) ≤
      badc p b (c :: L.take (L.length - 2)) := fun b => by simp [badc]
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨(key false).trans h.1, (key true).trans h.2⟩

noncomputable def cset (p : ℕ) (c : Bool) : List ℕ → Finset (BF 4)
  | [] => ∅
  | n :: l => if Triv (tbl (rs p c n)) then cset p c l
      else insert (norm (tbl (rs p c n))) (cset p c l)

theorem cset_mem (p : ℕ) (c : Bool) {n : ℕ} {l : List ℕ} (hn : n ∈ l)
    (hT : ¬Triv (tbl (rs p c n))) : norm (tbl (rs p c n)) ∈ cset p c l := by
  induction l with
  | nil => simp at hn
  | cons m l ih =>
    simp only [cset]
    rcases List.mem_cons.1 hn with rfl | hn
    · simp [hT]
    · by_cases hm : Triv (tbl (rs p c m))
      · simp [hm, ih hn]
      · simp [hm, ih hn]

theorem card_cset (p : ℕ) (c : Bool) (l : List ℕ) :
    (cset p c l).card + badc p c l ≤ l.length := by
  induction l with
  | nil => simp [cset, badc]
  | cons n l ih =>
    simp only [cset, badc, List.length_cons]
    by_cases hb : (rtriv (rs p c n) || l.any (fun m => hit (rs p c n) (rs p c m))) = true
    · rw [if_pos hb]
      by_cases hT : Triv (tbl (rs p c n))
      · rw [if_pos hT]; omega
      · have hmem : norm (tbl (rs p c n)) ∈ cset p c l := by
          rw [Bool.or_eq_true] at hb
          rcases hb with hb | hb
          · exact absurd (triv_of_rtriv hb) hT
          · obtain ⟨m, hm, hmh⟩ := List.any_eq_true.1 hb
            obtain ⟨r, hr⟩ := hit_imp hmh
            have hmT : ¬Triv (tbl (rs p c m)) := by
              intro h
              apply hT
              rw [hr]
              exact (triv_xor_iff r).2 h
            have := cset_mem p c hm hmT
            have e : norm (tbl (rs p c n)) = norm (tbl (rs p c m)) :=
              norm_eq_of_lit (h := tbl (rs p c m)) (r3 := r) (r4 := false) hr (by funext x; simp)
            rw [e]; exact this
        rw [if_neg hT, Finset.insert_eq_of_mem hmem]
        omega
    · rw [if_neg hb]
      by_cases hT : Triv (tbl (rs p c n))
      · rw [if_pos hT]; omega
      · rw [if_neg hT]
        have := Finset.card_insert_le (norm (tbl (rs p c n))) (cset p c l)
        omega

theorem genA_decomp {B : List ℕ} {adm : ℕ → Bool} {L : List ℕ} (h : GenA B adm L) :
    ∃ o, L = o ++ B := by
  induction h with
  | base => exact ⟨[], rfl⟩
  | step _ _ _ _ ih => obtain ⟨o, rfl⟩ := ih; exact ⟨_ :: o, rfl⟩

theorem rtriv_41120 (p : ℕ) (c : Bool) (hp : p = 0 ∨ p = 2) : rtriv (rs p c 41120) = true := by
  rcases hp with rfl | rfl <;> cases c <;> decide +kernel
theorem rtriv_64250 (p : ℕ) (c : Bool) (hp : p = 0 ∨ p = 2) : rtriv (rs p c 64250) = true := by
  rcases hp with rfl | rfl <;> cases c <;> decide +kernel

/-- Budget lemma: with `N(S|c) ≥ 4` and a cover list of at most 7 codes, at most one of the five
non-base gates dies. -/
theorem badc_le {p : ℕ} (hp : p = 0 ∨ p = 2) (c : Bool) {S : Finset (BF 4)} {o : List ℕ}
    (hC : Cover S (o ++ [41120, 64250])) (hlen : o.length + 2 ≤ 7)
    (hN : 4 ≤ N (S.image (precomp (upd (tv p hp) c)))) : badc p c o ≤ 1 := by
  have hsub : ((S.image (precomp (upd (tv p hp) c))).image norm).filter (fun f => ¬Triv f) ⊆
      cset p c o := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_image] at hx
    obtain ⟨⟨f', ⟨f, hf, rfl⟩, rfl⟩, hxT⟩ := hx
    have hfT : ¬Triv f := fun h => hxT (by
      rw [triv_norm]; exact triv_cmp _ (upd_atom _ c) h)
    obtain ⟨n, hn, r, hr⟩ := hC f hf hfT
    have e : precomp (upd (tv p hp) c) f = fun z => xor r (tbl (rs p c n) z) := by
      rw [← tbl_rs hp c n]
      funext z
      exact congrFun hr (upd (tv p hp) c z)
    rcases List.mem_append.1 hn with hno | hnB
    · have hT : ¬Triv (tbl (rs p c n)) := by
        intro h
        apply hxT
        rw [triv_norm, e]
        exact (triv_xor_iff r).2 h
      have := cset_mem p c hno hT
      have e2 : norm (precomp (upd (tv p hp) c) f) = norm (tbl (rs p c n)) :=
        norm_eq_of_lit (h := tbl (rs p c n)) (r3 := r) (r4 := false) e (by funext x; simp)
      rw [e2]; exact this
    · exfalso
      apply hxT
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hnB
      have htr : Triv (tbl (rs p c n)) := by
        rcases hnB with rfl | rfl
        · exact triv_of_rtriv (rtriv_41120 p c hp)
        · exact triv_of_rtriv (rtriv_64250 p c hp)
      rw [triv_norm, e]
      exact (triv_xor_iff r).2 htr
  have h1 : N (S.image (precomp (upd (tv p hp) c))) ≤ (cset p c o).card :=
    Finset.card_le_card hsub
  have h2 := card_cset p c o
  omega

theorem seven_for_p {p : ℕ} (hp : p = 0 ∨ p = 2) (U0 U1 : List ℕ)
    (hr0 : gsearch (indepAdm p false) (fun _ => true) [rs p false 52800, rs p false 64908]
      (finR U0) 4 [] = true)
    (hr1 : gsearch (indepAdm p true) (fun _ => true) [rs p true 52800, rs p true 64908]
      (finR U1) 4 [] = true)
    (hpw0 : [rs p false 52800, rs p false 64908].Pairwise (fun a b => hit a b = false))
    (hpw1 : [rs p true 52800, rs p true 64908].Pairwise (fun a b => hit a b = false))
    (hnt0 : ∀ t ∈ [rs p false 52800, rs p false 64908], ¬Triv (tbl t))
    (hnt1 : ∀ t ∈ [rs p true 52800, rs p true 64908], ¬Triv (tbl t))
    (hM : gsearch (admM p U0 U1) (bud p) tgM (fun _ => false) 5 [41120, 64250] = true)
    {S : Finset (BF 4)} (hS : SL S) (h1 : tbl 41120 ∈ S) (h2 : tbl 52800 ∈ S)
    (h3 : tbl 64250 ∈ S) (h4 : tbl 64908 ∈ S) (hN : N S ≤ 7)
    (hN0 : N (S.image (precomp (upd (tv p hp) false))) ≤ 4)
    (hN1 : N (S.image (precomp (upd (tv p hp) true))) ≤ 4) : False := by
  have hrig : ∀ (c : Bool) (U : List ℕ),
      gsearch (indepAdm p c) (fun _ => true) [rs p c 52800, rs p c 64908] (finR U) 4 [] = true →
      [rs p c 52800, rs p c 64908].Pairwise (fun a b => hit a b = false) →
      (∀ t ∈ [rs p c 52800, rs p c 64908], ¬Triv (tbl t)) →
      N (S.image (precomp (upd (tv p hp) c))) ≤ 4 →
      4 ≤ N (S.image (precomp (upd (tv p hp) c))) ∧
      ∀ f ∈ S.image (precomp (upd (tv p hp) c)), ¬Triv f →
        ∃ u ∈ U, ∃ r : Bool, f = fun x => xor r (tbl u x) := by
    intro c U hs hpw hnt hNc
    refine rigid hp c _ U hpw hs (sl_cmp _ (upd_atom _ c) hS) ?_ ?_ hnt hNc
    · intro f hf
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.1 hf
      exact indep_precomp c c g
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · rw [← tbl_rs hp c]; exact Finset.mem_image_of_mem _ h2
      · rw [← tbl_rs hp c]; exact Finset.mem_image_of_mem _ h4
  obtain ⟨hl0, hR0⟩ := hrig false U0 hr0 hpw0 hnt0 hN0
  obtain ⟨hl1, hR1⟩ := hrig true U1 hr1 hpw1 hnt1 hN1
  have hadm : ∀ f ∈ S, ¬Triv f → ∀ n r, f = (fun x => xor r (tbl n x)) →
      admM p U0 U1 n = true := by
    intro f hf hfT n r hfn
    unfold admM
    simp only [Bool.and_eq_true]
    exact ⟨code_ok hp false U0 hR0 hf hfT hfn, code_ok hp true U1 hR1 hf hfT hfn⟩
  have hXS : ({fA, fO} : Finset (BF 4)) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [fA_eq]; exact h1
    · rw [fO_eq]; exact h3
  obtain ⟨L, hG, hC, hI, hlen⟩ := cover_exists_gen ({fA, fO} : Finset (BF 4)) [41120, 64250]
    (admM p U0 U1)
    (by
      intro n hn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl
      · exact ⟨fA, by simp, fA_nt, false, by rw [fA_eq]; funext x; simp⟩
      · exact ⟨fO, by simp, fO_nt, false, by rw [fO_eq]; funext x; simp⟩)
    (by
      intro g hg hgT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl
      · exact ⟨41120, by simp, false, by rw [fA_eq]; funext x; simp⟩
      · exact ⟨64250, by simp, false, by rw [fO_eq]; funext x; simp⟩)
    (by simpa using two_le_N_AO) hS hadm
  rw [Finset.union_eq_left.2 hXS] at hlen
  have hu : uncT tgM L = [] := by
    unfold uncT
    rw [List.filter_eq_nil_iff]
    intro t ht
    have hcov : ∀ t, tbl t ∈ S → ¬Triv (tbl t) → L.any (hit t) = true := by
      intro t htS hnt
      obtain ⟨n, hn, r, hr⟩ := hC _ htS hnt
      exact List.any_eq_true.2 ⟨n, hn, hit_of_eq hr⟩
    have : L.any (hit t) = true := by
      unfold tgM at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact hcov _ h1 nt_41120
      · exact hcov _ h2 nt_52800
      · exact hcov _ h3 nt_64250
      · exact hcov _ h4 nt_64908
    simp [this]
  have hpw : tgM.Pairwise (fun a b => hit a b = false) := by unfold tgM; decide +kernel
  obtain ⟨o, rfl⟩ := genA_decomp hG
  have hol : o.length + 2 ≤ 7 := by
    have : (o ++ [41120, 64250]).length = o.length + 2 := by simp
    omega
  have hbL : bud p (o ++ [41120, 64250]) = true := by
    have hb0 := badc_le hp false hC hol hl0
    have hb1 := badc_le hp true hC hol hl1
    unfold bud
    have : (o ++ [41120, 64250]).take ((o ++ [41120, 64250]).length - 2) = o := by
      have e : (o ++ [41120, 64250]).length - 2 = o.length := by simp
      rw [e]; exact List.take_left' rfl
    rw [this]
    simp [hb0, hb1]
  have := gsearch_cover (admM p U0 U1) (bud p) tgM (fun _ => false) hpw [41120, 64250] 7
    (fun L c h h' => bud_hered p L c (by simpa using h) h')
    (by intro L h; simp at h) (by simp) (by simpa using hM) hG hbL (by omega) hu
  simp at this

/-! ### Splitting the root of a search into chunks -/

/-- The children of `L` that the search actually explores. -/
def passing (adm : ℕ → Bool) (bud : List ℕ → Bool) (tg : List ℕ) (k : ℕ) (L : List ℕ) :
    List ℕ :=
  (pairsFrom (ws L)).filter fun x =>
    ((uncT tg L).length != k + 1 || (uncT tg L).any (fun t => hit t x)) && adm x && newc L x &&
      bud (x :: L)

theorem gsearch_succ_of (adm : ℕ → Bool) (bud : List ℕ → Bool) (tg : List ℕ)
    (fin : List ℕ → Bool) (k : ℕ)
    (L : List ℕ) (hfin : (uncT tg L).length = 0 → fin L = true)
    (h : ∀ x ∈ passing adm bud tg k L, gsearch adm bud tg fin k (x :: L) = true) :
    gsearch adm bud tg fin (k + 1) L = true := by
  unfold gsearch
  by_cases h0 : (uncT tg L).length = 0
  · simp [h0, hfin h0]
  · have h0' : ((uncT tg L).length == 0) = false := by simpa using h0
    simp only [h0', Bool.false_eq_true, if_false, Bool.or_eq_true, decide_eq_true_eq,
      List.all_eq_true]
    right
    intro x hx
    by_cases hg : (((uncT tg L).length != k + 1 ||
        (uncT tg L).any (fun t => hit t x)) && adm x && newc L x && bud (x :: L)) = true
    · have : x ∈ passing adm bud tg k L := List.mem_filter.2 ⟨hx, hg⟩
      simp [h x this]
    · simp only [Bool.not_eq_true] at hg
      simp [hg]

/-! ### Data: rigidity lists and finite checks -/

def U00 : List ℕ := [12, 204, 780, 3084, 13248, 13260, 52416, 65292, 65520]
def U01 : List ℕ := [972, 12288, 12336, 12480, 13056, 13260, 52992, 61440, 64716]
def U20 : List ℕ := [4352, 4420, 8908, 13056, 13260, 21760, 56780, 60928, 61166]
def U21 : List ℕ := [136, 170, 204, 8840, 13124, 13260, 34952, 52292, 65416]

set_option maxRecDepth 100000 in
theorem rig00 : gsearch (indepAdm 0 false) (fun _ => true) [rs 0 false 52800, rs 0 false 64908]
    (finR U00) 4 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem pw00 : [rs 0 false 52800, rs 0 false 64908].Pairwise
    (fun a b => hit a b = false) := by decide +kernel

set_option maxRecDepth 100000 in
theorem nt00 : ∀ t ∈ [rs 0 false 52800, rs 0 false 64908],
    ¬Triv (tbl t) := by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;>
    exact not_triv_tbl _ (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem rig01 : gsearch (indepAdm 0 true) (fun _ => true) [rs 0 true 52800, rs 0 true 64908]
    (finR U01) 4 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem pw01 : [rs 0 true 52800, rs 0 true 64908].Pairwise
    (fun a b => hit a b = false) := by decide +kernel

set_option maxRecDepth 100000 in
theorem nt01 : ∀ t ∈ [rs 0 true 52800, rs 0 true 64908],
    ¬Triv (tbl t) := by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;>
    exact not_triv_tbl _ (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem main0 : gsearch (admM 0 U00 U01) (bud 0) tgM (fun _ => false) 5
    [41120, 64250] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem rig20 : gsearch (indepAdm 2 false) (fun _ => true) [rs 2 false 52800, rs 2 false 64908]
    (finR U20) 4 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem pw20 : [rs 2 false 52800, rs 2 false 64908].Pairwise
    (fun a b => hit a b = false) := by decide +kernel

set_option maxRecDepth 100000 in
theorem nt20 : ∀ t ∈ [rs 2 false 52800, rs 2 false 64908],
    ¬Triv (tbl t) := by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;>
    exact not_triv_tbl _ (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem rig21 : gsearch (indepAdm 2 true) (fun _ => true) [rs 2 true 52800, rs 2 true 64908]
    (finR U21) 4 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem pw21 : [rs 2 true 52800, rs 2 true 64908].Pairwise
    (fun a b => hit a b = false) := by decide +kernel

set_option maxRecDepth 100000 in
theorem nt21 : ∀ t ∈ [rs 2 true 52800, rs 2 true 64908],
    ¬Triv (tbl t) := by
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;>
    exact not_triv_tbl _ (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem main2 : gsearch (admM 2 U20 U21) (bud 2) tgM (fun _ => false) 5
    [41120, 64250] = true := by
  decide +kernel


end Sort22c

open Sort22c in
/-- **Two 2-bit keys: at least eight classes** (kernel-checked). -/
theorem sort22_N8 : TwoKeyN 2 8 := by
  intro S hS hW
  by_contra hlt
  have hN : N S ≤ 7 := by omega
  have hmem : ∀ (p : Fin (2 * 2)) (n : ℕ), (fun z => sort2 2 z p) = Sort22b.tbl n →
      ¬Triv (Sort22b.tbl n) → Sort22b.tbl n ∈ S := by
    intro p n he hn
    have := hW p
    rw [he] at this
    exact this.resolve_left fun h => hn (atom_triv h)
  have h1 := hmem _ _ (funext Sort22b.out00) Sort22b.nt_41120
  have h2 := hmem _ _ (funext Sort22b.out01) Sort22b.nt_52800
  have h3 := hmem _ _ (funext Sort22b.out10) Sort22b.nt_64250
  have h4 := hmem _ _ (funext Sort22b.out11) Sort22b.nt_64908
  have hxy : (pos 0 0 : Fin (2 * 2)) ≠ pos 1 0 := by decide +kernel
  have hm : (fun z : Fin (2 * 2) → Bool => z (pos 0 0) && z (pos 1 0)) ∈ S := by
    have := hW (pos 0 0)
    rw [funext top_min] at this
    exact this.resolve_left fun h => and_not_triv' hxy (atom_triv h)
  have hM : (fun z : Fin (2 * 2) → Bool => z (pos 0 0) || z (pos 1 0)) ∈ S := by
    have := hW (pos 1 0)
    rw [funext top_max] at this
    exact this.resolve_left fun h => or_not_triv' hxy (atom_triv h)
  have hoT : ¬Triv (fun z : Fin (2 * 2) → Bool => sort2 2 z (pos 0 1)) := by
    rw [funext Sort22b.out01]; exact Sort22b.nt_52800
  have hoS : (fun z : Fin (2 * 2) → Bool => sort2 2 z (pos 0 1)) ∈ S := by
    rw [funext Sort22b.out01]; exact h2
  obtain ⟨g, hg, hgT, hgP, t, ht, hgc⟩ :=
    first_bad hS (Sym2 (pos 0 0) (pos 1 0)) (fun _ _ => rfl) sym2_op ⟨_, hoS, hoT, min1_not_sym⟩
  have ht' : t = pos 0 0 ∨ t = pos 1 0 := by
    by_contra h
    simp only [not_or] at h
    exact ht fun z => by
      change z (Equiv.swap (pos 0 0) (pos 1 0) t) = z t
      rw [Equiv.swap_apply_of_ne_of_ne h.1 h.2]
  have hA : ∀ c : Bool, N (S.image (precomp (upd t c))) ≤ 4 := by
    intro c
    have := stepAc hxy ht' c hm hM hg hgT hgP (hgc c)
    omega
  have hp0 : (0 : ℕ) = 0 ∨ (0 : ℕ) = 2 := Or.inl rfl
  have hp2 : (2 : ℕ) = 0 ∨ (2 : ℕ) = 2 := Or.inr rfl
  rcases ht' with rfl | rfl
  · have e : tv 0 hp0 = (pos 0 0 : Fin (2 * 2)) := Fin.ext rfl
    exact seven_for_p hp0 U00 U01 rig00 rig01 pw00 pw01 nt00 nt01 main0 hS h1 h2 h3 h4 hN
      (by rw [e]; exact hA false) (by rw [e]; exact hA true)
  · have e : tv 2 hp2 = (pos 1 0 : Fin (2 * 2)) := Fin.ext rfl
    exact seven_for_p hp2 U20 U21 rig20 rig21 pw20 pw21 nt20 nt21 main2 hS h1 h2 h3 h4 hN
      (by rw [e]; exact hA false) (by rw [e]; exact hA true)

/-- **Sorting two `w`-bit keys needs `4 * w` gates** in `B₂`, for `w ≥ 2`. -/
theorem two_key_lower_bound_4w {w : ℕ} (hw : 2 ≤ w)
    (C : Circuit (fullSignature 2 Bool) (2 * w) (2 * w)) (hC : Sorts B2 C) :
    4 * w ≤ C.size := by
  have := two_key_lower_bound_of_base (w₀ := 2) (B := 8) (by omega) sort22_N8 hw C hC
  omega

end SortVsCheck

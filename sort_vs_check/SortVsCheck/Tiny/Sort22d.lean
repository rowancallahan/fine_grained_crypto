module

public import SortVsCheck.Tiny.Sort22c

/-!
# Two 2-bit keys: at least nine classes (framework)

Generalisation of `Sort22c` from `≤ 7` to `≤ 8` classes:
* class keys and family masks for the rigid restricted families (`≤ 5` classes),
* a continuing search `gsearchX` certifying the rigid families,
* canonical order of gate lists.
-/

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits
open scoped Classical

namespace Sort22d

open Sort22b Sort22c

/-! ### Class keys -/

def keyc (r : ℕ) : ℕ := if (r &&& F16).testBit 0 then (r &&& F16) ^^^ F16 else r &&& F16

theorem and_xor_F16 (a b : ℕ) : (a ^^^ b) &&& F16 = (a &&& F16) ^^^ (b &&& F16) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases F16.testBit i <;> rfl

theorem keyc_of_hit {a b : ℕ} (h : hit a b = true) : keyc a = keyc b := by
  unfold hit at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · have := beq_iff_eq.1 h
    unfold keyc; rw [this]
  · have h1 := beq_iff_eq.1 h
    rw [and_xor_F16] at h1
    have h0 : F16.testBit 0 = true := F16_testBit (by decide)
    have hx : (a &&& F16).testBit 0 = !((b &&& F16).testBit 0) := by
      have := congrArg (fun k => Nat.testBit k 0) h1
      simp only [Nat.testBit_xor, h0] at this
      cases ha : (a &&& F16).testBit 0 <;> cases hb : (b &&& F16).testBit 0 <;> simp_all
    have e : a &&& F16 = (b &&& F16) ^^^ F16 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have := congrArg (fun k => Nat.testBit k i) h1
      simp only [Nat.testBit_xor] at this ⊢
      cases ha : (a &&& F16).testBit i <;> cases hb : (b &&& F16).testBit i <;>
        cases hf : F16.testBit i <;> simp_all
    unfold keyc
    cases hb : (b &&& F16).testBit 0
    · have ha : (a &&& F16).testBit 0 = true := by simp [hx, hb]
      simp only [ha, ite_true, Bool.false_eq_true, ite_false]
      rw [e]; apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_xor]; cases (b &&& F16).testBit i <;> cases F16.testBit i <;> rfl
    · have ha : (a &&& F16).testBit 0 = false := by simp [hx, hb]
      simp only [ha, ite_true, Bool.false_eq_true, ite_false]
      rw [e]

/-! ### Canonical order of gate lists -/

theorem hit_comm (a b : ℕ) : hit a b = hit b a := by
  rw [Bool.eq_iff_iff]
  simp only [hit, Bool.or_eq_true, beq_iff_eq, Nat.xor_comm a b]
  constructor <;> rintro (h | h) <;> simp [h]

theorem pairCands_comm (a b c : ℕ) : c ∈ pairCands a b ↔ c ∈ pairCands b a := by
  have r1 : lit false b &&& lit false a = lit false a &&& lit false b := Nat.and_comm _ _
  have r2 : lit false b &&& lit true a = lit true a &&& lit false b := Nat.and_comm _ _
  have r3 : lit true b &&& lit false a = lit false a &&& lit true b := Nat.and_comm _ _
  have r4 : lit true b &&& lit true a = lit true a &&& lit true b := Nat.and_comm _ _
  have r5 : b ^^^ a = a ^^^ b := Nat.xor_comm _ _
  simp only [pairCands, List.mem_cons, List.not_mem_nil, or_false, r1, r2, r3, r4, r5]
  tauto

theorem mem_pairsFrom_iff : ∀ (W : List ℕ) (c : ℕ),
    c ∈ pairsFrom W ↔ ∃ a ∈ W, ∃ b ∈ W, c ∈ pairCands a b
  | [], c => by simp [pairsFrom]
  | x :: xs, c => by
    simp only [pairsFrom, List.mem_append, List.mem_flatMap, mem_pairsFrom_iff xs]
    constructor
    · rintro (⟨b, hb, hc⟩ | ⟨a, ha, b, hb, hc⟩)
      · exact ⟨x, by simp, b, hb, hc⟩
      · exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, hc⟩
    · rintro ⟨a, ha, b, hb, hc⟩
      rcases List.mem_cons.1 ha with rfl | ha'
      · exact Or.inl ⟨b, hb, hc⟩
      · rcases List.mem_cons.1 hb with rfl | hb'
        · exact Or.inl ⟨a, ha, (pairCands_comm _ _ _).1 hc⟩
        · exact Or.inr ⟨a, ha', b, hb', hc⟩

theorem pairsFrom_congr {W W' : List ℕ} (h : ∀ z, z ∈ W ↔ z ∈ W') (c : ℕ) :
    c ∈ pairsFrom W ↔ c ∈ pairsFrom W' := by
  rw [mem_pairsFrom_iff, mem_pairsFrom_iff]
  simp only [h]

theorem newc_congr {T T' : List ℕ} (h : ∀ z, z ∈ T ↔ z ∈ T') (c : ℕ) :
    newc T c = newc T' c := by
  unfold newc ws
  have : (atoms ++ T).any (hit c) = (atoms ++ T').any (hit c) := by
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.mem_append, h]
  rw [this]

theorem newc_tail {y : ℕ} {L : List ℕ} {x : ℕ} (h : newc (y :: L) x = true) :
    newc L x = true ∧ hit x y = false := by
  unfold newc ws at h ⊢
  simp only [List.any_append, List.any_cons, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff, bne_iff_ne, ne_eq, Bool.not_eq_true] at h ⊢
  tauto

theorem newc_swap {y : ℕ} {L : List ℕ} {x : ℕ} (hy : newc L y = true) (hx : newc (y :: L) x = true) :
    newc (x :: L) y = true := by
  obtain ⟨_, hxy⟩ := newc_tail hx
  unfold newc ws at hy ⊢
  simp only [List.any_append, List.any_cons, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff, bne_iff_ne, ne_eq] at hy ⊢
  rw [hit_comm] at hxy
  tauto

/-- Valid addition sequences (head = last added). -/
def VL (B : List ℕ) (adm : ℕ → Bool) : List ℕ → Prop
  | [] => True
  | c :: o => VL B adm o ∧ c ∈ pairsFrom (ws (o ++ B)) ∧ adm c = true ∧ newc (o ++ B) c = true

theorem VL_of_genA {B : List ℕ} {adm : ℕ → Bool} {L : List ℕ} (h : GenA B adm L) :
    ∀ o, L = o ++ B → VL B adm o := by
  induction h with
  | base =>
    intro o ho
    have : o = [] := by
      have := congrArg List.length ho
      simpa using this
    subst this; trivial
  | @step L c hG hc hadm hnc ih =>
    intro o ho
    cases o with
    | nil =>
      have h1 := congrArg List.length ho
      have h2 := genA_len hG
      simp at h1; omega
    | cons c' o' =>
      simp only [List.cons_append, List.cons.injEq] at ho
      obtain ⟨rfl, rfl⟩ := ho
      exact ⟨ih o' rfl, hc, hadm, hnc⟩

theorem genA_of_VL {B : List ℕ} {adm : ℕ → Bool} : ∀ {o : List ℕ}, VL B adm o →
    GenA B adm (o ++ B)
  | [], _ => GenA.base
  | c :: o, h => GenA.step (genA_of_VL h.1) h.2.1 h.2.2.1 h.2.2.2

/-- Canonical order on addition sequences. -/
def CanonO (B : List ℕ) : List ℕ → Prop
  | [] => True
  | x :: o => (match o with
      | [] => True
      | y :: R => y < x ∨ x ∉ pairsFrom (ws (R ++ B))) ∧ CanonO B o

def wt : ℕ → List ℕ → ℕ
  | _, [] => 0
  | d, x :: l => d * x + wt (d + 1) l

theorem wt_append (P T : List ℕ) : ∀ d, wt d (P ++ T) = wt d P + wt (d + P.length) T := by
  induction P with
  | nil => intro d; simp [wt]
  | cons a P ih => intro d; simp only [List.cons_append, wt, ih (d + 1), List.length_cons]; ring_nf

theorem not_canonO (B : List ℕ) : ∀ o : List ℕ, ¬ CanonO B o →
    ∃ P x y R, o = P ++ x :: y :: R ∧ ¬ y < x ∧ x ∈ pairsFrom (ws (R ++ B))
  | [], h => absurd trivial h
  | x :: o, h => by
    by_cases h1 : (match o with
        | [] => True
        | y :: R => y < x ∨ x ∉ pairsFrom (ws (R ++ B)))
    · have h2 : ¬ CanonO B o := fun h2 => h ⟨h1, h2⟩
      obtain ⟨P, x', y, R, rfl, h3, h4⟩ := not_canonO B o h2
      exact ⟨x :: P, x', y, R, rfl, h3, h4⟩
    · cases o with
      | nil => exact absurd trivial h1
      | cons y R =>
        simp only [not_or, not_not] at h1
        exact ⟨[], x, y, R, rfl, h1.1, h1.2⟩

theorem VL_tail {B : List ℕ} {adm : ℕ → Bool} : ∀ (P : List ℕ) {M : List ℕ},
    VL B adm (P ++ M) → VL B adm M
  | [], _, h => h
  | _ :: P, _, h => VL_tail P h.1

theorem VL_swap {B : List ℕ} {adm : ℕ → Bool} {x y : ℕ} {R : List ℕ}
    (hx : x ∈ pairsFrom (ws (R ++ B))) :
    ∀ (P : List ℕ), VL B adm (P ++ x :: y :: R) → VL B adm (P ++ y :: x :: R)
  | [], h => by
    obtain ⟨⟨hR, hy, hay, hny⟩, hxm, hax, hnx⟩ := h
    obtain ⟨hnx', hxy⟩ := newc_tail (y := y) (L := R ++ B) (by simpa using hnx)
    refine ⟨⟨hR, hx, hax, hnx'⟩, ?_, hay, ?_⟩
    · rw [mem_pairsFrom_iff] at hy ⊢
      obtain ⟨a, ha, b, hb, hc⟩ := hy
      simp only [ws, List.mem_append, List.mem_cons] at ha hb ⊢
      exact ⟨a, by tauto, b, by tauto, hc⟩
    · simpa using newc_swap hny (by simpa using hnx)
  | z :: P, h => by
    change VL B adm (z :: (P ++ x :: y :: R)) at h
    change VL B adm (z :: (P ++ y :: x :: R))
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hmem : ∀ w, w ∈ (P ++ x :: y :: R) ++ B ↔ w ∈ (P ++ y :: x :: R) ++ B := by
      intro w; simp only [List.mem_append, List.mem_cons]; tauto
    refine ⟨VL_swap hx P h1, ?_, h3, ?_⟩
    · exact (pairsFrom_congr (fun w => by simp only [ws, List.mem_append, List.mem_cons]; tauto) _).1 h2
    · rw [← newc_congr hmem]; exact h4

theorem canon_exists_o (B : List ℕ) (adm : ℕ → Bool) :
    ∀ (n : ℕ) (o : List ℕ), wt 0 o = n → VL B adm o →
      ∃ o', VL B adm o' ∧ CanonO B o' ∧ (∀ z, z ∈ o' ↔ z ∈ o) ∧ o'.length = o.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro o hn hv
    by_cases hc : CanonO B o
    · exact ⟨o, hv, hc, fun _ => Iff.rfl, rfl⟩
    · obtain ⟨P, x, y, R, rfl, hnl, hx⟩ := not_canonO B o hc
      have hv2 := VL_tail P hv
      have hxy : x ≠ y := by
        intro h
        subst h
        obtain ⟨_, _, _, hnc⟩ := hv2
        have := (newc_tail (y := x) (L := R ++ B) (by simpa using hnc)).2
        simp [hit] at this
      have hlt : x < y := by omega
      have hv3 := VL_swap hx P hv
      have hw : wt 0 (P ++ y :: x :: R) < n := by
        rw [← hn, wt_append, wt_append]
        simp only [wt]
        have : (0 + P.length) * y + ((0 + P.length + 1) * x + wt (0 + P.length + 1 + 1) R) <
            (0 + P.length) * x + ((0 + P.length + 1) * y + wt (0 + P.length + 1 + 1) R) := by
          nlinarith
        omega
      obtain ⟨o', h1, h2, h3, h4⟩ := ih _ hw _ rfl hv3
      refine ⟨o', h1, h2, fun z => ?_, ?_⟩
      · rw [h3]; simp only [List.mem_append, List.mem_cons]; tauto
      · rw [h4]; simp

def canonStep (n0 : ℕ) (L : List ℕ) (x : ℕ) : Bool :=
  match L with
  | [] => true
  | y :: R => decide (L.length ≤ n0) || decide (y < x) || !((pairsFrom (ws R)).contains x)

/-- Candidates buildable without the most recent gate. -/
def prevCands : List ℕ → List ℕ
  | [] => []
  | _ :: R => pairsFrom (ws R)

def canonP (n0 : ℕ) (L : List ℕ) (pR : List ℕ) (x : ℕ) : Bool :=
  match L with
  | [] => true
  | y :: _ => decide (L.length ≤ n0) || decide (y < x) || !(pR.contains x)

theorem canonStep_eq (n0 : ℕ) (L : List ℕ) (x : ℕ) :
    canonStep n0 L x = canonP n0 L (prevCands L) x := by
  cases L <;> rfl

def CanonL (n0 : ℕ) : List ℕ → Prop
  | [] => True
  | x :: L => canonStep n0 L x = true ∧ CanonL n0 L

theorem canonL_base (n0 : ℕ) : ∀ (B : List ℕ), B.length ≤ n0 → CanonL n0 B
  | [], _ => trivial
  | x :: B, h => by
    refine ⟨?_, canonL_base n0 B (by simp at h; omega)⟩
    cases B with
    | nil => rfl
    | cons y R => simp only [canonStep, Bool.or_eq_true, decide_eq_true_eq]; left; left; simp at h ⊢; omega

theorem canonL_of_canonO (n0 : ℕ) (B : List ℕ) (hB : B.length ≤ n0) :
    ∀ o, CanonO B o → CanonL n0 (o ++ B)
  | [], _ => canonL_base n0 B hB
  | x :: o, h => by
    refine ⟨?_, canonL_of_canonO n0 B hB o h.2⟩
    have h1 := h.1
    cases o with
    | nil =>
      cases B with
      | nil => rfl
      | cons y R =>
        show canonStep n0 (y :: R) x = true
        simp only [canonStep, Bool.or_eq_true, decide_eq_true_eq]
        left; left; exact hB
    | cons y R =>
      show canonStep n0 (y :: (R ++ B)) x = true
      simp only [canonStep, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true']
      rcases h1 with h1 | h1
      · left; right; exact h1
      · right
        simp only [List.contains_eq_any_beq, List.any_eq_false, beq_iff_eq]
        intro z hz hzx
        subst hzx; exact h1 hz

theorem canon_exists (B : List ℕ) (adm : ℕ → Bool) (n0 : ℕ) (hB : B.length ≤ n0) {o : List ℕ}
    (hG : GenA B adm (o ++ B)) :
    ∃ o', GenA B adm (o' ++ B) ∧ CanonL n0 (o' ++ B) ∧ (∀ z, z ∈ o' ↔ z ∈ o) ∧
      o'.length = o.length := by
  obtain ⟨o', h1, h2, h3, h4⟩ := canon_exists_o B adm _ o rfl (VL_of_genA hG o rfl)
  exact ⟨o', genA_of_VL h1, canonL_of_canonO n0 B hB o' h2, h3, h4⟩

/-! ### A continuing search with canonical order (for rigid families) -/

/-- Remove duplicates (keeps the last occurrence). -/
def dedupN : List ℕ → List ℕ
  | [] => []
  | x :: l => if l.contains x then dedupN l else x :: dedupN l

theorem mem_dedupN {x : ℕ} : ∀ {l : List ℕ}, x ∈ dedupN l ↔ x ∈ l
  | [] => by simp [dedupN]
  | y :: l => by
    unfold dedupN
    by_cases h : l.contains y = true
    · rw [if_pos h, mem_dedupN]
      simp only [List.contains_eq_any_beq, List.any_eq_true, beq_iff_eq] at h
      obtain ⟨z, hz, rfl⟩ := h
      simp only [List.mem_cons]
      constructor
      · intro h; exact Or.inr h
      · rintro (rfl | h)
        · exact hz
        · exact h
    · rw [if_neg h]
      simp only [List.mem_cons, mem_dedupN]

def gsearchX (adm : ℕ → Bool) (tg : List ℕ) (fin : List ℕ → Bool) : ℕ → List ℕ → Bool
  | 0, L => if (uncT tg L).length == 0 then fin L else true
  | k + 1, L =>
    let u := uncT tg L
    let pR := prevCands L
    (if u.length == 0 then fin L else true) &&
    (decide (k + 1 < u.length) ||
        (dedupN ((pairsFrom (ws L)).filter fun x =>
          (u.length != k + 1 || u.any (fun t => hit t x)) && adm x &&
              newc L x && canonP 0 L pR x)).all fun x => gsearchX adm tg fin k (x :: L))

theorem gsearchX_sound (adm : ℕ → Bool) (tg : List ℕ) (fin : List ℕ → Bool)
    (htg : tg.Pairwise (fun a b => hit a b = false)) (B : List ℕ) (K : ℕ)
    (hs : gsearchX adm tg fin (K - B.length) B = true) :
    ∀ {L : List ℕ}, GenA B adm L → CanonL 0 L → L.length ≤ K →
      (K - L.length < (uncT tg L).length ∨ gsearchX adm tg fin (K - L.length) L = true) := by
  intro L hG
  induction hG with
  | base => intro _ _; right; exact hs
  | @step L c hG hc hadmc hnc ih =>
    intro hcan hlen
    simp only [List.length_cons] at hlen ⊢
    have hL := genA_len hG
    obtain ⟨k, hk1, hk2⟩ : ∃ k, K - L.length = k + 1 ∧ K - (L.length + 1) = k :=
      ⟨K - (L.length + 1), by omega, rfl⟩
    rw [hk2]
    have ih' := ih hcan.2 (by omega)
    rw [hk1] at ih'
    have hu := uncT_len tg htg L c
    rcases ih' with h | h
    · left; omega
    · simp only [gsearchX, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        List.all_eq_true] at h
      obtain ⟨_, h⟩ := h
      rcases h with h | h
      · left; omega
      · have hc1 : canonP 0 L (prevCands L) c = true := by
          rw [← canonStep_eq]; exact hcan.1
        by_cases hcond : (((uncT tg L).length != k + 1) ||
            (uncT tg L).any (fun t => hit t c)) = true
        · right
          exact h c (mem_dedupN.2 (List.mem_filter.2 ⟨hc, by simp [hcond, hadmc, hnc, hc1]⟩))
        · left
          simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcond
          have h2 : ∀ t ∈ uncT tg L, hit t c = false := by
            have := List.any_eq_false.1 hcond.2
            intro t ht
            simpa using this t ht
          have := uncT_keep tg L c h2
          omega

theorem gsearchX_cover (adm : ℕ → Bool) (tg : List ℕ) (fin : List ℕ → Bool)
    (htg : tg.Pairwise (fun a b => hit a b = false)) (B : List ℕ) (K : ℕ)
    (hs : gsearchX adm tg fin (K - B.length) B = true)
    {L : List ℕ} (hG : GenA B adm L) (hcan : CanonL 0 L) (hlen : L.length ≤ K)
    (hu : uncT tg L = []) : fin L = true := by
  rcases gsearchX_sound adm tg fin htg B K hs hG hcan hlen with h | h
  · rw [hu] at h; simp at h
  · cases hm : K - L.length with
    | zero => rw [hm] at h; simpa [gsearchX, hu] using h
    | succ k => rw [hm] at h; simp [gsearchX, hu] at h; exact h.1

/-! ### Rigid families as masks -/

/-- Mask test of a code against a family mask over the universe `U`. -/
def inM (U : List ℕ) (f : ℕ) (n : ℕ) : Bool := f.testBit (U.idxOf (keyc n))

def finM (U : List ℕ) (FM : List (ℕ × ℕ)) (L : List ℕ) : Bool :=
  FM.any fun fs => fs.2 == L.length && L.all (inM U fs.1)

theorem rigid5 {p : ℕ} (hp : p = 0 ∨ p = 2) (c : Bool) (tg : List ℕ) (U : List ℕ)
    (FM : List (ℕ × ℕ))
    (htg : tg.Pairwise (fun a b => hit a b = false))
    (hs : gsearchX (indepAdm p c) tg (finM U FM) 5 [] = true)
    {S' : Finset (BF 4)} (hS' : SL S') (hind : ∀ f ∈ S', IndepOf (tv p hp) f)
    (htgS : ∀ t ∈ tg, tbl t ∈ S') (htgN : ∀ t ∈ tg, ¬Triv (tbl t)) (hN : N S' ≤ 5) :
    ∃ fs ∈ FM, fs.2 ≤ N S' ∧ ∀ g ∈ S', ¬Triv g →
      ∃ l : ℕ, ∃ r : Bool, g = (fun x => xor r (tbl l x)) ∧ inM U fs.1 l = true := by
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
  obtain ⟨L0, hG0, hC0, hI0, hlen0⟩ := cover_exists_gen ∅ [] (indepAdm p c)
    (by simp) (by simp) (by simp) hS' hadm
  rw [Finset.union_empty] at hlen0
  obtain ⟨o, rfl⟩ := genA_decomp hG0
  rw [List.append_nil] at hG0 hC0 hI0 hlen0
  obtain ⟨o', hG, hcan, hmem, hl⟩ := canon_exists [] (indepAdm p c) 0 (by simp) (o := o) (by simpa using hG0)
  rw [List.append_nil] at hG hcan
  have hC : ∀ g ∈ S', ¬Triv g → ∃ n ∈ o', ∃ r : Bool, g = fun x => xor r (tbl n x) := by
    intro g hg hgT
    obtain ⟨n, hn, r, hr⟩ := hC0 g hg hgT
    exact ⟨n, (hmem n).2 hn, r, hr⟩
  have hu : uncT tg o' = [] := by
    unfold uncT
    rw [List.filter_eq_nil_iff]
    intro t ht
    obtain ⟨n, hn, r, hr⟩ := hC _ (htgS t ht) (htgN t ht)
    have : o'.any (hit t) = true := List.any_eq_true.2 ⟨n, hn, hit_of_eq hr⟩
    simp [this]
  have hfin := gsearchX_cover (indepAdm p c) tg (finM U FM) htg [] 5 (by simpa using hs) hG hcan
    (by omega) hu
  unfold finM at hfin
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hfin
  obtain ⟨fs, hfs, hlen2, hall⟩ := hfin
  refine ⟨fs, hfs, by omega, ?_⟩
  intro g hg hgT
  obtain ⟨n, hn, r, hr⟩ := hC g hg hgT
  exact ⟨n, r, hr, hall n hn⟩

/-! ### The main search with family states -/

def bitOk (p : ℕ) (c : Bool) (U : List ℕ) (n : ℕ) (fs : ℕ × ℕ) : Bool :=
  rtriv (Sort22c.rs p c n) || fs.1.testBit (U.idxOf (keyc (Sort22c.rs p c n)))

def stepF (p : ℕ) (c : Bool) (U : List ℕ) (n : ℕ) (Fs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  if rtriv (Sort22c.rs p c n) then Fs else
    Fs.filter (fun fs => fs.1.testBit (U.idxOf (keyc (Sort22c.rs p c n))))

theorem stepF_eq (p : ℕ) (c : Bool) (U : List ℕ) (n : ℕ) (Fs : List (ℕ × ℕ)) :
    stepF p c U n Fs = Fs.filter (bitOk p c U n) := by
  unfold stepF bitOk
  by_cases h : rtriv (Sort22c.rs p c n) = true
  · simp [h]
  · simp only [h, Bool.false_eq_true, if_false, Bool.false_or]

def stF (p : ℕ) (c : Bool) (U : List ℕ) (FM : List (ℕ × ℕ)) : List ℕ → List (ℕ × ℕ)
  | [] => FM
  | n :: l => stepF p c U n (stF p c U FM l)

theorem mem_stF (p : ℕ) (c : Bool) (U : List ℕ) (FM : List (ℕ × ℕ)) (fs : ℕ × ℕ)
    (hfs : fs ∈ FM) : ∀ (L : List ℕ), (∀ n ∈ L, bitOk p c U n fs = true) →
    fs ∈ stF p c U FM L
  | [], _ => hfs
  | n :: l, h => by
    show fs ∈ stepF p c U n (stF p c U FM l)
    rw [stepF_eq]
    exact List.mem_filter.2 ⟨mem_stF p c U FM fs hfs l (fun m hm => h m (List.mem_cons_of_mem _ hm)),
      h n (List.mem_cons_self ..)⟩

def okS (p : ℕ) (K : ℕ) (L : List ℕ) (S0 S1 : List (ℕ × ℕ)) : Bool :=
  S0.any (fun fs => decide (fs.2 + badc p false (L.take (L.length - 2)) ≤ K - 2)) &&
  S1.any (fun fs => decide (fs.2 + badc p true (L.take (L.length - 2)) ≤ K - 2))

def gm (p : ℕ) (U0 U1 : List ℕ) (tg : List ℕ) (K : ℕ) :
    ℕ → List ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | 0, L, S0, S1 => !(okS p K L S0 S1) || (uncT tg L).length != 0
  | k + 1, L, S0, S1 =>
    !(okS p K L S0 S1) ||
    ((uncT tg L).length != 0 &&
      (decide (k + 1 < (uncT tg L).length) ||
        (dedupN ((pairsFrom (ws L)).filter fun x =>
          ((uncT tg L).length != k + 1 || (uncT tg L).any (fun t => hit t x)) &&
            !((ws L).contains x) && (x != 0) && canonP 2 L (prevCands L) x)).all fun x =>
          gm p U0 U1 tg K k (x :: L) (stepF p false U0 x S0) (stepF p true U1 x S1)))

theorem badc_mono (p : ℕ) (c : Bool) (n : ℕ) (l : List ℕ) : badc p c l ≤ badc p c (n :: l) := by
  simp [badc]

theorem okS_tail (p : ℕ) (K : ℕ) (U0 U1 : List ℕ) (FM0 FM1 : List (ℕ × ℕ)) (L : List ℕ) (c : ℕ)
    (h2 : 2 ≤ L.length)
    (h : okS p K (c :: L) (stF p false U0 FM0 (c :: L)) (stF p true U1 FM1 (c :: L)) = true) :
    okS p K L (stF p false U0 FM0 L) (stF p true U1 FM1 L) = true := by
  unfold okS at h ⊢
  have e : (c :: L).take ((c :: L).length - 2) = c :: L.take (L.length - 2) := by
    have : (c :: L).length - 2 = (L.length - 2) + 1 := by simp; omega
    rw [this, List.take_succ_cons]
  rw [e] at h
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨⟨f0, hf0, hb0⟩, ⟨f1, hf1, hb1⟩⟩ := h
  refine ⟨⟨f0, ?_, ?_⟩, ⟨f1, ?_, ?_⟩⟩
  · have h := hf0; simp only [stF, stepF_eq] at h; exact (List.mem_filter.1 h).1
  · have := badc_mono p false c (L.take (L.length - 2)); omega
  · have h := hf1; simp only [stF, stepF_eq] at h; exact (List.mem_filter.1 h).1
  · have := badc_mono p true c (L.take (L.length - 2)); omega

theorem gm_sound (p : ℕ) (U0 U1 : List ℕ) (FM0 FM1 : List (ℕ × ℕ)) (tg : List ℕ)
    (htg : tg.Pairwise (fun a b => hit a b = false)) (K : ℕ)
    (hK : 2 ≤ K)
    (hs : gm p U0 U1 tg K (K - 2) [41120, 64250] (stF p false U0 FM0 [41120, 64250])
      (stF p true U1 FM1 [41120, 64250]) = true) :
    ∀ {L : List ℕ}, GenA [41120, 64250] (fun _ => true) L → CanonL 2 L →
      okS p K L (stF p false U0 FM0 L) (stF p true U1 FM1 L) = true → L.length ≤ K →
      (K - L.length < (uncT tg L).length ∨
        gm p U0 U1 tg K (K - L.length) L (stF p false U0 FM0 L) (stF p true U1 FM1 L) = true) := by
  intro L hG
  induction hG with
  | base => intro _ _ _; right; simpa using hs
  | @step L c hG hc hadmc hnc ih =>
    intro hcan hP hlen
    simp only [List.length_cons] at hlen ⊢
    have hL := genA_len hG
    have hP' := okS_tail p K U0 U1 FM0 FM1 L c (by simpa using hL) hP
    obtain ⟨k, hk1, hk2⟩ : ∃ k, K - L.length = k + 1 ∧ K - (L.length + 1) = k :=
      ⟨K - (L.length + 1), by omega, rfl⟩
    rw [hk2]
    have ih' := ih hcan.2 hP' (by omega)
    rw [hk1] at ih'
    have hu := uncT_len tg htg L c
    rcases ih' with h | h
    · left; omega
    · simp only [gm, hP', Bool.not_true, Bool.false_or, Bool.and_eq_true, bne_iff_ne, ne_eq,
        Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨_, h⟩ := h
      rcases h with h | h
      · left; omega
      · have hc1 : canonP 2 L (prevCands L) c = true := by
          rw [← canonStep_eq]; exact hcan.1
        have hnc' := hnc
        unfold newc at hnc'
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hnc'
        have hc2 : (ws L).contains c = false := by
          rw [Bool.eq_false_iff]
          intro hh
          simp only [List.contains_eq_any_beq, List.any_eq_true, beq_iff_eq] at hh
          obtain ⟨w, hw, hwc⟩ := hh
          have := hnc'.2 w hw
          rw [hwc] at this
          simp [hit] at this
        have hc3 : (c != 0) = true := by
          have h1 := hnc'.1
          by_contra hh
          have h0 : c = 0 := by simpa using hh
          rw [h0] at h1; simp at h1
        by_cases hcond : (((uncT tg L).length != k + 1) ||
            (uncT tg L).any (fun t => hit t c)) = true
        · right
          exact h c (mem_dedupN.2 (List.mem_filter.2 ⟨hc, by simp only [Bool.and_eq_true]; exact ⟨⟨⟨hcond, by rw [hc2]; rfl⟩, hc3⟩, hc1⟩⟩))
        · left
          simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hcond
          have h2 : ∀ t ∈ uncT tg L, hit t c = false := by
            have := List.any_eq_false.1 hcond.2
            intro t ht
            simpa using this t ht
          have := uncT_keep tg L c h2
          omega

theorem gm_cover (p : ℕ) (U0 U1 : List ℕ) (FM0 FM1 : List (ℕ × ℕ)) (tg : List ℕ)
    (htg : tg.Pairwise (fun a b => hit a b = false)) (K : ℕ) (hK : 2 ≤ K)
    (hs : gm p U0 U1 tg K (K - 2) [41120, 64250] (stF p false U0 FM0 [41120, 64250])
      (stF p true U1 FM1 [41120, 64250]) = true)
    {L : List ℕ} (hG : GenA [41120, 64250] (fun _ => true) L) (hcan : CanonL 2 L)
    (hP : okS p K L (stF p false U0 FM0 L) (stF p true U1 FM1 L) = true) (hlen : L.length ≤ K)
    (hu : uncT tg L = []) : False := by
  rcases gm_sound p U0 U1 FM0 FM1 tg htg K hK hs hG hcan hP hlen with h | h
  · rw [hu] at h; simp at h
  · cases hm : K - L.length with
    | zero => rw [hm] at h; simp [gm, hP, hu] at h
    | succ k => rw [hm] at h; simp [gm, hP, hu] at h

end Sort22d
end SortVsCheck

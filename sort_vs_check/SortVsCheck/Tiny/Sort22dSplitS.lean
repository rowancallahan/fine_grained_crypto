module

public import SortVsCheck.Tiny.Sort22dSplitM

/-!
# Bit-set family states for `gm`

The states of `gm` are lists of rigid families (`stF`); filtering them costs a pass over up to 366
entries per child.  Here a state is a bit-set `S` (bit `j` = family `j` still compatible),
`gmS_eq : gmS .. = gm ..` for related states.
-/

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits
open scoped Classical

namespace Sort22d

open Sort22b Sort22c

/-- Bit `j` of `mk FM P` is `P FM[j]`. -/
def mk : List (ℕ × ℕ) → ((ℕ × ℕ) → Bool) → ℕ
  | [], _ => 0
  | f :: l, P => (mk l P <<< 1) ||| (if P f then 1 else 0)

/-- `S` is the bit-set of the families satisfying `P`. -/
def Rel (FM : List (ℕ × ℕ)) (S : ℕ) (P : (ℕ × ℕ) → Bool) : Prop :=
  ∀ j, S.testBit j = (FM[j]?.map P).getD false

theorem mk_rel (P : (ℕ × ℕ) → Bool) : ∀ FM : List (ℕ × ℕ), Rel FM (mk FM P) P
  | [] => by intro j; simp [mk]
  | f :: l => by
    intro j
    have ih := mk_rel P l
    cases j with
    | zero =>
      simp only [mk, Nat.testBit_or, Nat.testBit_shiftLeft]
      cases h : P f <;> simp [h]
    | succ j =>
      simp only [mk, Nat.testBit_or, Nat.testBit_shiftLeft]
      have h1 : (if P f then 1 else 0 : ℕ).testBit (j + 1) = false := by
        cases P f <;> simp [Nat.testBit_succ]
      rw [h1]
      simp [ih j]

theorem rel_and {FM : List (ℕ × ℕ)} {S T : ℕ} {P Q : (ℕ × ℕ) → Bool}
    (hS : Rel FM S P) (hT : Rel FM T Q) : Rel FM (S &&& T) (fun f => P f && Q f) := by
  intro j
  rw [Nat.testBit_and, hS j, hT j]
  cases FM[j]? <;> simp

theorem rel_congr {FM : List (ℕ × ℕ)} {S : ℕ} {P Q : (ℕ × ℕ) → Bool}
    (h : ∀ f, P f = Q f) (hS : Rel FM S P) : Rel FM S Q := by
  have : P = Q := funext h
  rwa [← this]

theorem any_filter_rel {FM : List (ℕ × ℕ)} {S Z : ℕ} {P Q : (ℕ × ℕ) → Bool}
    (hS : Rel FM S P) (hZ : Rel FM Z Q) :
    ((FM.filter P).any Q) = decide (S &&& Z ≠ 0) := by
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨f, ⟨hf, hP⟩, hQ⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hf
    intro h0
    have := congrArg (fun n => Nat.testBit n j) h0
    simp only [Nat.testBit_and, hS j, hZ j, hj, Nat.zero_testBit] at this
    simp [hP, hQ] at this
  · intro hne
    obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero hne
    rw [Nat.testBit_and, hS j, hZ j] at hj
    cases hfj : FM[j]? with
    | none => simp [hfj] at hj
    | some f =>
      simp only [hfj, Option.map_some, Option.getD_some, Bool.and_eq_true] at hj
      exact ⟨f, ⟨List.mem_iff_getElem?.2 ⟨j, hfj⟩, hj.1⟩, hj.2⟩

/-! ### Bit-set states -/

def zz (FM : List (ℕ × ℕ)) (b : ℕ) : ℕ := mk FM (fun f => decide (f.2 ≤ b))

def colM (FM : List (ℕ × ℕ)) (i : ℕ) : ℕ := mk FM (fun f => f.1.testBit i)

def stepS (p : ℕ) (c : Bool) (U : List ℕ) (FM : List (ℕ × ℕ)) (CM : List ℕ) (n S : ℕ) : ℕ :=
  if rtriv (Sort22c.rs p c n) then S else
    S &&& CM.getD (U.idxOf (keyc (Sort22c.rs p c n))) (colM FM (U.idxOf (keyc (Sort22c.rs p c n))))

def stS (p : ℕ) (c : Bool) (U : List ℕ) (FM : List (ℕ × ℕ)) (CM : List ℕ) (F : ℕ) :
    List ℕ → ℕ
  | [] => F
  | n :: l => stepS p c U FM CM n (stS p c U FM CM F l)

def okM (p K : ℕ) (L : List ℕ) (FM0 FM1 : List (ℕ × ℕ)) (ZZ0 ZZ1 : List ℕ) (S0 S1 : ℕ) : Bool :=
  (decide (badc p false (L.take (L.length - 2)) ≤ K - 2) &&
    (S0 &&& ZZ0.getD (K - 2 - badc p false (L.take (L.length - 2)))
      (zz FM0 (K - 2 - badc p false (L.take (L.length - 2)))) != 0)) &&
  (decide (badc p true (L.take (L.length - 2)) ≤ K - 2) &&
    (S1 &&& ZZ1.getD (K - 2 - badc p true (L.take (L.length - 2)))
      (zz FM1 (K - 2 - badc p true (L.take (L.length - 2)))) != 0))

theorem stepF_filter (p : ℕ) (c : Bool) (U : List ℕ) (n : ℕ) (FM : List (ℕ × ℕ))
    (P : (ℕ × ℕ) → Bool) :
    stepF p c U n (FM.filter P) = FM.filter (fun f => P f && bitOk p c U n f) := by
  rw [stepF_eq, List.filter_filter]
  exact List.filter_congr (fun f _ => Bool.and_comm _ _)

theorem rel_stepS {p : ℕ} {c : Bool} {U : List ℕ} {FM : List (ℕ × ℕ)} {CM : List ℕ}
    (hCM : ∀ i, CM.getD i (colM FM i) = colM FM i) {n S : ℕ} {P : (ℕ × ℕ) → Bool}
    (hS : Rel FM S P) : Rel FM (stepS p c U FM CM n S) (fun f => P f && bitOk p c U n f) := by
  unfold stepS
  by_cases hr : rtriv (Sort22c.rs p c n) = true
  · rw [if_pos hr]
    refine rel_congr (fun f => ?_) hS
    simp [bitOk, hr]
  · rw [if_neg hr]
    rw [hCM]
    have h2 := rel_and hS (mk_rel (fun f : ℕ × ℕ => f.1.testBit (U.idxOf (keyc (Sort22c.rs p c n)))) FM)
    refine rel_congr (fun f => ?_) h2
    have : rtriv (Sort22c.rs p c n) = false := by simpa using hr
    simp [bitOk, this]

theorem half_eq {FM : List (ℕ × ℕ)} {S : ℕ} {P : (ℕ × ℕ) → Bool} {ZZ : List ℕ} {K bad : ℕ}
    (hS : Rel FM S P) (hZ : ∀ b, ZZ.getD b (zz FM b) = zz FM b) :
    (FM.filter P).any (fun fs => decide (fs.2 + bad ≤ K - 2)) =
      (decide (bad ≤ K - 2) && (S &&& ZZ.getD (K - 2 - bad) (zz FM (K - 2 - bad)) != 0)) := by
  by_cases hb : bad ≤ K - 2
  · have e : (fun fs : ℕ × ℕ => decide (fs.2 + bad ≤ K - 2)) =
        (fun fs => decide (fs.2 ≤ K - 2 - bad)) := by
      funext fs; simp only [decide_eq_decide]; omega
    rw [e, any_filter_rel hS (mk_rel (fun f : ℕ × ℕ => decide (f.2 ≤ K - 2 - bad)) FM), hZ]
    rw [Bool.eq_iff_iff]
    simp [hb, zz]
  · have : (FM.filter P).any (fun fs => decide (fs.2 + bad ≤ K - 2)) = false := by
      rw [List.any_eq_false]
      intro f _
      simp only [decide_eq_true_eq]
      omega
    rw [this]
    simp [hb]

theorem okS_eq {p K : ℕ} {L : List ℕ} {FM0 FM1 : List (ℕ × ℕ)} {ZZ0 ZZ1 : List ℕ} {S0 S1 : ℕ}
    {P0 P1 : (ℕ × ℕ) → Bool} (h0 : Rel FM0 S0 P0) (h1 : Rel FM1 S1 P1)
    (hZ0 : ∀ b, ZZ0.getD b (zz FM0 b) = zz FM0 b) (hZ1 : ∀ b, ZZ1.getD b (zz FM1 b) = zz FM1 b) :
    okS p K L (FM0.filter P0) (FM1.filter P1) = okM p K L FM0 FM1 ZZ0 ZZ1 S0 S1 := by
  unfold okS okM
  rw [half_eq h0 hZ0, half_eq h1 hZ1]

/-- `gmM` with bit-set family states. -/
def gmS (p : ℕ) (U0 U1 : List ℕ) (FM0 FM1 : List (ℕ × ℕ)) (CM0 CM1 ZZ0 ZZ1 : List ℕ)
    (tg : List ℕ) (K : ℕ) : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, L, S0, S1 => !(okM p K L FM0 FM1 ZZ0 ZZ1 S0 S1) || (uncT tg L).length != 0
  | k + 1, L, S0, S1 =>
    !(okM p K L FM0 FM1 ZZ0 ZZ1 S0 S1) ||
    ((uncT tg L).length != 0 &&
      (decide (k + 1 < (uncT tg L).length) ||
        (ddM ((pairsFrom (ws L)).filter fun x =>
          !((mset (ws L)).testBit x) && (x != 0) && canonB 2 L (mset (prevCands L)) x &&
            ((uncT tg L).length != k + 1 || (uncT tg L).any (fun t => hit t x))) 0).all fun x =>
          gmS p U0 U1 FM0 FM1 CM0 CM1 ZZ0 ZZ1 tg K k (x :: L) (stepS p false U0 FM0 CM0 x S0)
            (stepS p true U1 FM1 CM1 x S1)))

theorem gmS_eq (p : ℕ) (U0 U1 : List ℕ) (FM0 FM1 : List (ℕ × ℕ)) (CM0 CM1 ZZ0 ZZ1 : List ℕ)
    (tg : List ℕ) (K : ℕ)
    (hC0 : ∀ i, CM0.getD i (colM FM0 i) = colM FM0 i)
    (hC1 : ∀ i, CM1.getD i (colM FM1 i) = colM FM1 i)
    (hZ0 : ∀ b, ZZ0.getD b (zz FM0 b) = zz FM0 b) (hZ1 : ∀ b, ZZ1.getD b (zz FM1 b) = zz FM1 b) :
    ∀ (k : ℕ) (L : List ℕ) (S0 S1 : ℕ) (P0 P1 : (ℕ × ℕ) → Bool), Rel FM0 S0 P0 → Rel FM1 S1 P1 →
      gmS p U0 U1 FM0 FM1 CM0 CM1 ZZ0 ZZ1 tg K k L S0 S1 =
        gmM p U0 U1 tg K k L (FM0.filter P0) (FM1.filter P1)
  | 0, L, S0, S1, P0, P1, h0, h1 => by
    simp only [gmS, gmM, okS_eq h0 h1 hZ0 hZ1]
  | k + 1, L, S0, S1, P0, P1, h0, h1 => by
    have key : ∀ x : ℕ, gmS p U0 U1 FM0 FM1 CM0 CM1 ZZ0 ZZ1 tg K k (x :: L)
        (stepS p false U0 FM0 CM0 x S0) (stepS p true U1 FM1 CM1 x S1) =
        gmM p U0 U1 tg K k (x :: L) (stepF p false U0 x (FM0.filter P0))
          (stepF p true U1 x (FM1.filter P1)) := by
      intro x
      rw [stepF_filter, stepF_filter]
      exact gmS_eq p U0 U1 FM0 FM1 CM0 CM1 ZZ0 ZZ1 tg K hC0 hC1 hZ0 hZ1 k (x :: L) _ _ _ _
        (rel_stepS hC0 h0) (rel_stepS hC1 h1)
    simp only [gmS, gmM, okS_eq h0 h1 hZ0 hZ1, key]

theorem rel_stS {p : ℕ} {c : Bool} {U : List ℕ} {FM : List (ℕ × ℕ)} {CM : List ℕ} {F : ℕ}
    (hC : ∀ i, CM.getD i (colM FM i) = colM FM i) (hF : F = mk FM (fun _ => true)) :
    ∀ L : List ℕ, Rel FM (stS p c U FM CM F L) (fun f => L.all (fun n => bitOk p c U n f))
  | [] => by
    simp only [stS, List.all_nil]
    rw [hF]; exact mk_rel _ FM
  | n :: l => by
    simp only [stS]
    refine rel_congr (fun f => ?_) (rel_stepS hC (rel_stS hC hF l))
    simp only [List.all_cons]
    exact Bool.and_comm _ _

theorem stF_filter (p : ℕ) (c : Bool) (U : List ℕ) (FM : List (ℕ × ℕ)) :
    ∀ L : List ℕ, stF p c U FM L = FM.filter (fun f => L.all (fun n => bitOk p c U n f))
  | [] => by simp [stF]
  | n :: l => by
    simp only [stF, stF_filter p c U FM l, stepF_filter]
    exact List.filter_congr (fun f _ => by simp only [List.all_cons]; exact Bool.and_comm _ _)

theorem gm_of_gmS (p : ℕ) (U0 U1 : List ℕ) (FM0 FM1 : List (ℕ × ℕ)) (CM0 CM1 ZZ0 ZZ1 : List ℕ)
    (F0 F1 : ℕ) (tg : List ℕ) (K k : ℕ) (L : List ℕ)
    (hC0 : ∀ i, CM0.getD i (colM FM0 i) = colM FM0 i)
    (hC1 : ∀ i, CM1.getD i (colM FM1 i) = colM FM1 i)
    (hZ0 : ∀ b, ZZ0.getD b (zz FM0 b) = zz FM0 b) (hZ1 : ∀ b, ZZ1.getD b (zz FM1 b) = zz FM1 b)
    (hF0 : F0 = mk FM0 (fun _ => true)) (hF1 : F1 = mk FM1 (fun _ => true))
    (h : gmS p U0 U1 FM0 FM1 CM0 CM1 ZZ0 ZZ1 tg K k L (stS p false U0 FM0 CM0 F0 L)
      (stS p true U1 FM1 CM1 F1 L) = true) :
    gm p U0 U1 tg K k L (stF p false U0 FM0 L) (stF p true U1 FM1 L) = true := by
  rw [gmS_eq p U0 U1 FM0 FM1 CM0 CM1 ZZ0 ZZ1 tg K hC0 hC1 hZ0 hZ1 k L _ _ _ _
    (rel_stS hC0 hF0 L) (rel_stS hC1 hF1 L), ← stF_filter, ← stF_filter, gmM_eq] at h
  exact h

theorem getD_range_map (f : ℕ → ℕ) (n i : ℕ) : ((List.range n).map f).getD i (f i) = f i := by
  by_cases h : i < n
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range, h]

theorem gmS_split {p : ℕ} {U0 U1 : List ℕ} {FM0 FM1 : List (ℕ × ℕ)} {CM0 CM1 ZZ0 ZZ1 : List ℕ}
    {F0 F1 : ℕ} {tg : List ℕ} {K k : ℕ} {L : List ℕ}
    (hu : ((uncT tg L).length != 0) = true) (ks : List ℕ) (hk : kidsMM tg k L = ks)
    (h1 : ∀ x ∈ ks, gmS p U0 U1 FM0 FM1 CM0 CM1 ZZ0 ZZ1 tg K k (x :: L)
      (stS p false U0 FM0 CM0 F0 (x :: L)) (stS p true U1 FM1 CM1 F1 (x :: L)) = true) :
    gmS p U0 U1 FM0 FM1 CM0 CM1 ZZ0 ZZ1 tg K (k + 1) L (stS p false U0 FM0 CM0 F0 L)
      (stS p true U1 FM1 CM1 F1 L) = true := by
  have e : gmS p U0 U1 FM0 FM1 CM0 CM1 ZZ0 ZZ1 tg K (k + 1) L (stS p false U0 FM0 CM0 F0 L)
      (stS p true U1 FM1 CM1 F1 L) =
      (!(okM p K L FM0 FM1 ZZ0 ZZ1 (stS p false U0 FM0 CM0 F0 L) (stS p true U1 FM1 CM1 F1 L)) ||
        ((uncT tg L).length != 0 &&
          (decide (k + 1 < (uncT tg L).length) ||
            (kidsMM tg k L).all fun x =>
              gmS p U0 U1 FM0 FM1 CM0 CM1 ZZ0 ZZ1 tg K k (x :: L)
                (stS p false U0 FM0 CM0 F0 (x :: L)) (stS p true U1 FM1 CM1 F1 (x :: L))))) := rfl
  rw [e, hu, hk, all_of_forall h1, Bool.or_true, Bool.true_and, Bool.or_true]

end Sort22d
end SortVsCheck

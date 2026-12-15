module

public import SortVsCheck.Cell33FourBridge

/-!
# `Four8`: the four-input truth tables need eight classes

Inputs `z 0 = b`, `z 1 = c`, `z 2 = a`, `z 3 = t`; outputs
`t ? bc : abc`, `t ? b∨c : MAJ(a,b,c)`, `t ? a : a∨b∨c`.

## Proof

Truth tables over `n` variables are natural numbers (`Rep`); a straight-line family is turned
into a list of normalised table classes (`GoodT`) in which each new class is a gate of two
earlier classes or variables (`sl_good`, `new_table`).  A generic reverse-search enumeration
(`enum`, soundness `enum_sound`) is then checked by `decide +kernel`.

1. Fix `t := 0`.  The restricted family is a three-variable straight-line family containing
   `AND3`, `MAJ`, `OR3`.  Exhaustive search (`classify3`, `hs3`): a family with at most six classes
   has class set exactly one of six explicit six-element sets `Flist`; in particular six classes
   are needed.
2. `t := 0` loses at least one class (`lost_one`, from `stepB`).  So if `N S ≤ 7`, the
   restricted family has exactly six classes, one of the sets in `Flist`.
3. For each `F ∈ Flist`, exhaustive search over four-variable families with at most seven classes
   all of whose `t := 0` images lie in `F` (or are trivial), covering `F`, and containing the
   three outputs: none exists (`hs4`, `noViol4`).
-/

@[expose] public section


namespace SortVsCheck
namespace Chain27

def memN (x : Nat) : List Nat → Bool
  | [] => false
  | y :: l => Nat.beq x y || memN x l

def nrm (M x : Nat) : Nat := bif Nat.beq (x % 2) 1 then x ^^^ M else x

def gen (M u v : Nat) : List Nat :=
  [nrm M (u &&& v), nrm M (u &&& (v ^^^ M)), nrm M ((u ^^^ M) &&& v),
   nrm M ((u ^^^ M) &&& (v ^^^ M)), nrm M (u ^^^ v)]

def addGens (M : Nat) (ok : Nat → Bool) (c : Nat) (blocked : List Nat) : List Nat → List Nat → List Nat
  | [], acc => acc
  | b :: bs, acc =>
    addGens M ok c blocked bs
      ((gen M c b).foldl
        (fun a g => bif Nat.beq g 0 || memN g blocked || memN g a || !(ok g) then a else g :: a) acc)

def initC (M : Nat) (ok : Nat → Bool) (V : List Nat) : List Nat → List Nat
  | [] => []
  | v :: vs => addGens M ok v V V (initC M ok V vs)

def kids (M : Nat) (ok : Nat → Bool) (V L X : List Nat) :
    List Nat → List Nat → List (List Nat × List Nat × List Nat)
  | [], _ => []
  | c :: rest, before =>
    bif memN c L || memN c before then kids M ok V L X rest before
    else (c :: L, addGens M ok c (before ++ X ++ (c :: L) ++ V) (c :: V ++ L) rest, before ++ X) ::
      kids M ok V L X rest (c :: before)

def enum (M : Nat) (ok : Nat → Bool) (V : List Nat) (chk : Nat → List Nat → Option Bool) :
    Nat → List Nat → List Nat → List Nat → Bool
  | f, L, C, X =>
    match chk f L with
    | some b => b
    | none =>
      match f with
      | 0 => true
      | f + 1 => (kids M ok V L X C []).all (fun s => enum M ok V chk f s.1 s.2.1 s.2.2)

/-- number of demands in `D` not present in `LI` -/
def missI (D LI : List Nat) : Nat := (D.filter (fun y => !(memN y LI))).length

/-- number of demands `y ∈ D` not met by an element of `L` under `φ` -/
def missD (φ : Nat → Nat) (D L : List Nat) : Nat := missI D (L.map φ)

def subsetB : List Nat → List Nat → Bool
  | [], _ => true
  | x :: l, F => memN x F && subsetB l F

def anyF : List (List Nat) → List Nat → Bool
  | [], _ => false
  | F :: Fs, L => (subsetB L F && subsetB F L) || anyF Fs L

def V3 : List Nat := [170, 204, 240]
def tgt3 : List Nat := [128, 232, 254]
def Flist : List (List Nat) :=
  [[128, 168, 192, 232, 252, 254], [128, 136, 224, 232, 238, 254], [128, 136, 232, 238, 248, 254],
   [128, 160, 200, 232, 250, 254], [128, 192, 232, 234, 252, 254], [128, 160, 232, 236, 250, 254]]

def chk3 (f : Nat) (L : List Nat) : Option Bool :=
  bif Nat.beq (missI tgt3 L) 0 then
    some (Nat.beq L.length 6 && anyF Flist L)
  else bif Nat.blt f (missI tgt3 L) then some true else none

def V4 : List Nat := [43690, 52428, 61680, 65280]
def O4 : List Nat := [34944, 61160, 61694]
def img (x : Nat) : Nat := nrm 255 (x &&& 255)
def triv3 : List Nat := 0 :: V3

def allowed (F : List Nat) (x : Nat) : Bool := memN (img x) F || memN (img x) triv3

def allB (p : Nat → Bool) : List Nat → Bool
  | [] => true
  | x :: l => p x && allB p l

def chk4 (F : List Nat) (f : Nat) (L : List Nat) : Option Bool :=
  bif Nat.blt f (missI O4 L) then some true
  else bif Nat.blt f (missI F (L.map img)) then some true
  else bif Nat.beq (missI O4 L) 0 && Nat.beq (missI F (L.map img)) 0 then some false
  else none

/-! ### Soundness of the enumeration -/

theorem memN_iff {x : Nat} {l : List Nat} : memN x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [memN]
  | cons y l ih =>
    simp only [memN, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (rfl | h)
      · exact Or.inl (Nat.beq_refl _)
      · exact Or.inr h

theorem beq_false_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false :=
  Bool.eq_false_iff.2 fun hh => h (Nat.eq_of_beq_eq_true hh)

theorem memN_false_of {x : Nat} {l : List Nat} (h : x ∉ l) : memN x l = false :=
  Bool.eq_false_iff.2 fun hh => h (memN_iff.1 hh)

theorem gen_comm {M u v e : Nat} (h : e ∈ gen M u v) : e ∈ gen M v u := by
  simp only [gen, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rw [Nat.and_comm v u, Nat.and_comm v (u ^^^ M), Nat.and_comm (v ^^^ M) u,
    Nat.and_comm (v ^^^ M) (u ^^^ M), Nat.xor_comm v u]
  tauto

theorem mem_foldl_init {ok : Nat → Bool} {blocked : List Nat} (l : List Nat) (acc : List Nat) {e : Nat}
    (h : e ∈ acc) :
    e ∈ l.foldl (fun a g => bif Nat.beq g 0 || memN g blocked || memN g a || !(ok g) then a else g :: a) acc := by
  induction l generalizing acc with
  | nil => exact h
  | cons g l ih =>
    simp only [List.foldl_cons]
    apply ih
    cases hh : (Nat.beq g 0 || memN g blocked || memN g acc || !(ok g)) <;> simp [hh, h]

theorem mem_foldl_of {ok : Nat → Bool} {blocked : List Nat} (l : List Nat) (acc : List Nat) {e : Nat}
    (hl : e ∈ l) (h0 : e ≠ 0) (hb : e ∉ blocked) (hk : ok e = true) :
    e ∈ l.foldl (fun a g => bif Nat.beq g 0 || memN g blocked || memN g a || !(ok g) then a else g :: a) acc := by
  induction l generalizing acc with
  | nil => simp at hl
  | cons g l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hl with rfl | hl'
    · by_cases hm : e ∈ acc
      · exact mem_foldl_init l _ (by
          cases hh : (Nat.beq e 0 || memN e blocked || memN e acc || !(ok e)) <;> simp [hh, hm])
      · apply mem_foldl_init
        have : (Nat.beq e 0 || memN e blocked || memN e acc || !(ok e)) = false := by
          rw [beq_false_of_ne h0, memN_false_of hb, memN_false_of hm, hk]; rfl
        simp [this]
    · exact ih _ hl'

theorem mem_addGens_acc {M : Nat} {ok : Nat → Bool} {c : Nat} {blocked : List Nat} {e : Nat} :
    ∀ (bs acc : List Nat), e ∈ acc → e ∈ addGens M ok c blocked bs acc := by
  intro bs
  induction bs with
  | nil => intro acc h; exact h
  | cons b bs ih => intro acc h; exact ih _ (mem_foldl_init _ _ h)

theorem mem_addGens_of {M : Nat} {ok : Nat → Bool} {c : Nat} {blocked : List Nat} {e : Nat}
    (h0 : e ≠ 0) (hb : e ∉ blocked) (hk : ok e = true) :
    ∀ (bs acc : List Nat), (∃ b ∈ bs, e ∈ gen M c b) → e ∈ addGens M ok c blocked bs acc := by
  intro bs
  induction bs with
  | nil => intro acc ⟨b, hb', _⟩; simp at hb'
  | cons b bs ih =>
    intro acc ⟨b', hb', he⟩
    rcases List.mem_cons.1 hb' with rfl | hb''
    · exact mem_addGens_acc bs _ (mem_foldl_of _ _ he h0 hb hk)
    · exact ih _ ⟨b', hb'', he⟩

/-- A table that can be added next. -/
def Cand (M : Nat) (V L : List Nat) (e : Nat) : Prop :=
  e ≠ 0 ∧ e ∉ V ∧ e ∉ L ∧ ∃ u ∈ V ++ L, ∃ v ∈ V ++ L, e ∈ gen M u v

inductive GoodT (M : Nat) (V : List Nat) : List Nat → Prop
  | nil : GoodT M V []
  | cons {L : List Nat} {e : Nat} : GoodT M V L → Cand M V L e → GoodT M V (e :: L)

theorem GoodT.nodup {M : Nat} {V : List Nat} {T : List Nat} (h : GoodT M V T) : T.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | cons _ hc ih => exact List.nodup_cons.2 ⟨hc.2.2.1, ih⟩

theorem cand_mono {M : Nat} {V L1 L2 : List Nat} {e : Nat} (h : ∀ y ∈ L1, y ∈ L2) (hn : e ∉ L2)
    (hc : Cand M V L1 e) : Cand M V L2 e := by
  obtain ⟨h0, hV, _, u, hu, v, hv, he⟩ := hc
  have key : ∀ w ∈ V ++ L1, w ∈ V ++ L2 := by
    intro w hw
    rcases List.mem_append.1 hw with hw | hw
    · exact List.mem_append.2 (Or.inl hw)
    · exact List.mem_append.2 (Or.inr (h w hw))
  exact ⟨h0, hV, hn, u, key u hu, v, key v hv, he⟩

theorem exists_oldest {M : Nat} {V : List Nat} {L T : List Nat} (hT : GoodT M V T)
    (hx : ∃ x ∈ T, x ∉ L) : ∃ e ∈ T, e ∉ L ∧ Cand M V L e := by
  induction hT with
  | nil => obtain ⟨x, hx, _⟩ := hx; simp at hx
  | @cons T' e hT' hc ih =>
    by_cases h' : ∃ y ∈ T', y ∉ L
    · obtain ⟨e', he', hn, hc'⟩ := ih h'
      exact ⟨e', List.mem_cons_of_mem _ he', hn, hc'⟩
    · push Not at h'
      obtain ⟨x, hx, hxL⟩ := hx
      have hxe : x = e := by
        rcases List.mem_cons.1 hx with h | h
        · exact h
        · exact absurd (h' x h) hxL
      subst hxe
      exact ⟨x, List.mem_cons_self, hxL, cand_mono h' hxL hc⟩

theorem mem_memN_map {φ : Nat → Nat} {L : List Nat} {y : Nat} :
    memN y (L.map φ) = true ↔ ∃ x ∈ L, φ x = y := by
  rw [memN_iff, List.mem_map]

theorem missD_le (φ : Nat → Nat) (D L T : List Nat) (hD : D.Nodup) (hL : L.Nodup) (hT : T.Nodup)
    (hLT : ∀ x ∈ L, x ∈ T) (hcov : ∀ y ∈ D, ∃ x ∈ T, φ x = y) :
    missD φ D L + L.length ≤ T.length := by
  classical
  unfold missD missI
  set Dm := D.filter (fun y => !(memN y (L.map φ))) with hDm
  have hDmn : Dm.Nodup := hD.filter _
  have hsurj : Set.SurjOn φ ((T.toFinset \ L.toFinset : Finset Nat) : Set Nat)
      (Dm.toFinset : Set Nat) := by
    intro y hy
    simp only [Finset.mem_coe, List.mem_toFinset, hDm, List.mem_filter, Bool.not_eq_true'] at hy
    obtain ⟨hyD, hyL⟩ := hy
    obtain ⟨x, hxT, hxy⟩ := hcov y hyD
    refine ⟨x, ?_, hxy⟩
    simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, List.mem_toFinset]
    refine ⟨hxT, fun hxL => ?_⟩
    have : memN y (L.map φ) = true := mem_memN_map.2 ⟨x, hxL, hxy⟩
    rw [this] at hyL
    exact absurd hyL (by simp)
  have h1 := Finset.card_le_card_of_surjOn φ hsurj
  have h2 : (T.toFinset \ L.toFinset).card = T.length - L.length := by
    rw [Finset.card_sdiff_of_subset (fun x hx => by
      simp only [List.mem_toFinset] at hx ⊢; exact hLT x hx),
      List.toFinset_card_of_nodup hT, List.toFinset_card_of_nodup hL]
  rw [List.toFinset_card_of_nodup hDmn] at h1
  have h3 : L.length ≤ T.length := (List.Nodup.subperm hL hLT).length_le
  omega

theorem sub_of_len {L T : List Nat} (hL : L.Nodup) (hT : T.Nodup) (hLT : ∀ x ∈ L, x ∈ T)
    (hle : T.length ≤ L.length) : ∀ x ∈ T, x ∈ L := by
  classical
  have hs : L.toFinset ⊆ T.toFinset := fun x hx => by
    simp only [List.mem_toFinset] at hx ⊢; exact hLT x hx
  have := Finset.eq_of_subset_of_card_le hs (by
    rw [List.toFinset_card_of_nodup hL, List.toFinset_card_of_nodup hT]; exact hle)
  intro x hx
  have : x ∈ L.toFinset := by rw [this]; simpa using hx
  simpa using this


theorem mem_initC {M : Nat} {ok : Nat → Bool} {V : List Nat} {e : Nat} (h0 : e ≠ 0) (hV : e ∉ V)
    (hk : ok e = true) :
    ∀ Vs : List Nat, ∀ u ∈ Vs, ∀ v ∈ V, e ∈ gen M u v → e ∈ initC M ok V Vs := by
  intro Vs
  induction Vs with
  | nil => intro u hu; simp at hu
  | cons w Vs ih =>
    intro u hu v hv he
    simp only [initC]
    rcases List.mem_cons.1 hu with rfl | hu'
    · exact mem_addGens_of h0 hV hk _ _ ⟨v, hv, he⟩
    · exact mem_addGens_acc _ _ (ih u hu' v hv he)

theorem kids_sound (M : Nat) (ok : Nat → Bool) (V : List Nat) (Viol : List Nat → Prop)
    (f : Nat)
    (E : List Nat → List Nat → List Nat → Bool)
    (hE : ∀ L' C' X', E L' C' X' = true → L'.Nodup → ∀ T, GoodT M V T → Viol T →
      (∀ x ∈ L', x ∈ T) → (∀ x ∈ X', x ∉ T) →
      (∀ e, Cand M V L' e → e ∉ X' → ok e = true → e ∈ C') → T.length ≤ L'.length + f → False)
    (L X C : List Nat) (hL : L.Nodup) (T : List Nat) (hv : Viol T)
    (hLT : ∀ x ∈ L, x ∈ T) (hXT : ∀ x ∈ X, x ∉ T)
    (hC : ∀ e, Cand M V L e → e ∉ X → ok e = true → e ∈ C)
    (hlen : T.length ≤ L.length + (f + 1)) (hT : GoodT M V T) :
    ∀ (rest before : List Nat), (∀ s ∈ kids M ok V L X rest before, E s.1 s.2.1 s.2.2 = true) →
      (∀ e ∈ C, e ∈ rest ∨ e ∈ before ∨ e ∈ L) → (∀ x ∈ before, x ∉ T ∧ x ∉ L) →
      (∃ c ∈ rest, c ∈ T ∧ c ∉ L) → False := by
  intro rest
  induction rest with
  | nil => intro before _ _ _ ⟨c, hc, _⟩; simp at hc
  | cons c0 rest ih =>
    intro before hk hpart hbef ⟨c, hc, hcT, hcL⟩
    simp only [kids] at hk
    by_cases hskip : (memN c0 L || memN c0 before) = true
    · simp only [hskip, Bool.cond_true] at hk
      have hc0 : c0 ∈ L ∨ c0 ∈ before := by
        simpa [memN_iff] using hskip
      refine ih before hk ?_ hbef ?_
      · intro e he
        rcases hpart e he with h | h | h
        · rcases List.mem_cons.1 h with rfl | h
          · rcases hc0 with h | h
            · exact Or.inr (Or.inr h)
            · exact Or.inr (Or.inl h)
          · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · refine ⟨c, ?_, hcT, hcL⟩
        rcases List.mem_cons.1 hc with rfl | h
        · rcases hc0 with h | h
          · exact absurd h hcL
          · exact absurd hcT (hbef _ h).1
        · exact h
    · have hnot : (memN c0 L || memN c0 before) = false := by simpa using hskip
      simp only [hnot, Bool.cond_false] at hk
      have hc0L : c0 ∉ L := by
        intro h
        simp [memN_iff.2 h] at hnot
      have hc0b : c0 ∉ before := by
        intro h
        simp [memN_iff.2 h] at hnot
      by_cases hc0T : c0 ∈ T
      · -- the chosen child
        refine hE _ _ _ (hk _ List.mem_cons_self) (List.nodup_cons.2 ⟨hc0L, hL⟩) T hT hv ?_ ?_ ?_ ?_
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hc0T
          · exact hLT x hx
        · intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · exact (hbef x hx).1
          · exact hXT x hx
        · intro e hce heX hek
          obtain ⟨h0, hV, hnL, u, hu, v, hv', he⟩ := hce
          have hnb : e ∉ before := fun h => heX (List.mem_append.2 (Or.inl h))
          have hnX : e ∉ X := fun h => heX (List.mem_append.2 (Or.inr h))
          have hne : e ≠ c0 := fun h => hnL (h ▸ List.mem_cons_self)
          have hnL' : e ∉ L := fun h => hnL (List.mem_cons_of_mem _ h)
          by_cases hcase : u = c0 ∨ v = c0
          · refine mem_addGens_of h0 ?_ hek _ _ ?_
            · intro hb
              simp only [List.mem_append] at hb
              rcases hb with ((hb | hb) | hb) | hb
              · exact hnb hb
              · exact hnX hb
              · exact hnL hb
              · exact hV hb
            · have hmem : ∀ w ∈ V ++ c0 :: L, w ∈ c0 :: V ++ L := by
                intro w hw
                simp only [List.mem_append, List.mem_cons] at hw ⊢
                tauto
              rcases hcase with rfl | rfl
              · exact ⟨v, hmem v hv', he⟩
              · exact ⟨u, hmem u hu, gen_comm he⟩
          · push Not at hcase
            have hu' : u ∈ V ++ L := by
              simp only [List.mem_append, List.mem_cons] at hu ⊢
              rcases hu with h | h | h
              · exact Or.inl h
              · exact absurd h hcase.1
              · exact Or.inr h
            have hv'' : v ∈ V ++ L := by
              simp only [List.mem_append, List.mem_cons] at hv' ⊢
              rcases hv' with h | h | h
              · exact Or.inl h
              · exact absurd h hcase.2
              · exact Or.inr h
            have hcL' : Cand M V L e := ⟨h0, hV, hnL', u, hu', v, hv'', he⟩
            have heC := hC e hcL' hnX hek
            rcases hpart e heC with h | h | h
            · rcases List.mem_cons.1 h with h | h
              · exact absurd h hne
              · exact mem_addGens_acc _ _ h
            · exact absurd h hnb
            · exact absurd h hnL'
        · simp only [List.length_cons]; omega
      · have hc0T' : c0 ∉ T := hc0T
        refine ih (c0 :: before) (fun s hs => hk s (List.mem_cons_of_mem _ hs)) ?_ ?_ ?_
        · intro e he
          rcases hpart e he with h | h | h
          · rcases List.mem_cons.1 h with rfl | h
            · exact Or.inr (Or.inl List.mem_cons_self)
            · exact Or.inl h
          · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h))
          · exact Or.inr (Or.inr h)
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact ⟨hc0T', hc0L⟩
          · exact hbef x hx
        · refine ⟨c, ?_, hcT, hcL⟩
          rcases List.mem_cons.1 hc with rfl | h
          · exact absurd hcT hc0T'
          · exact h

theorem enum_sound (M : Nat) (ok : Nat → Bool) (V : List Nat) (chk : Nat → List Nat → Option Bool)
    (Viol : List Nat → Prop)
    (hok : ∀ T, Viol T → ∀ x ∈ T, ok x = true)
    (H1 : ∀ f L, chk f L = some true → L.Nodup → ∀ T, GoodT M V T → Viol T →
      (∀ x ∈ L, x ∈ T) → T.length ≤ L.length + f → False)
    (H3 : ∀ f L, chk f L = none → ∀ T, GoodT M V T → Viol T →
      (∀ x ∈ T, x ∈ L) → (∀ x ∈ L, x ∈ T) → False)
    (H2 : ∀ L, chk 0 L ≠ none) :
    ∀ f L C X, enum M ok V chk f L C X = true → L.Nodup →
      ∀ T, GoodT M V T → Viol T → (∀ x ∈ L, x ∈ T) → (∀ x ∈ X, x ∉ T) →
        (∀ e, Cand M V L e → e ∉ X → ok e = true → e ∈ C) → T.length ≤ L.length + f → False := by
  intro f
  induction f with
  | zero =>
    intro L C X h hL T hT hv hLT hXT hC hlen
    simp only [enum] at h
    cases hc : chk 0 L with
    | none => exact absurd hc (H2 L)
    | some b =>
      rw [hc] at h
      cases b
      · simp at h
      · exact H1 0 L hc hL T hT hv hLT hlen
  | succ f ih =>
    intro L C X h hL T hT hv hLT hXT hC hlen
    simp only [enum] at h
    cases hc : chk (f + 1) L with
    | some b =>
      rw [hc] at h
      cases b
      · simp at h
      · exact H1 (f + 1) L hc hL T hT hv hLT hlen
    | none =>
      rw [hc] at h
      by_cases hsub : ∀ x ∈ T, x ∈ L
      · exact H3 (f + 1) L hc T hT hv hsub hLT
      · push Not at hsub
        obtain ⟨e, heT, heL, hce⟩ := exists_oldest hT hsub
        have heX : e ∉ X := fun hh => hXT e hh heT
        have heC := hC e hce heX (hok T hv e heT)
        refine kids_sound M ok V Viol f (fun L' C' X' => enum M ok V chk f L' C' X')
          (fun L' C' X' h' => ih L' C' X' h') L X C hL T hv hLT hXT hC hlen hT C [] ?_ ?_ ?_ ?_
        · intro s hs
          simpa using (List.all_eq_true.1 h) s hs
        · intro e' he'
          exact Or.inl he'
        · intro x hx; simp at hx
        · exact ⟨e, heC, heT, heL⟩


/-! ### Counting helpers -/

theorem subsetB_iff {l F : List Nat} : subsetB l F = true ↔ ∀ x ∈ l, x ∈ F := by
  induction l with
  | nil => simp [subsetB]
  | cons x l ih =>
    simp only [subsetB, Bool.and_eq_true, memN_iff, ih, List.mem_cons, forall_eq_or_imp]

theorem anyF_iff {Fs : List (List Nat)} {L : List Nat} :
    anyF Fs L = true ↔ ∃ F ∈ Fs, (∀ x ∈ L, x ∈ F) ∧ ∀ y ∈ F, y ∈ L := by
  induction Fs with
  | nil => simp [anyF]
  | cons F Fs ih =>
    simp only [anyF, Bool.or_eq_true, Bool.and_eq_true, subsetB_iff, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨F', hF', h'⟩)
      · exact ⟨F, Or.inl rfl, h⟩
      · exact ⟨F', Or.inr hF', h'⟩
    · rintro ⟨F', rfl | hF', h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨F', hF', h'⟩

theorem allB_iff {p : Nat → Bool} {l : List Nat} : allB p l = true ↔ ∀ x ∈ l, p x = true := by
  induction l with
  | nil => simp [allB]
  | cons x l ih => simp only [allB, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]

theorem missD_eq_zero_iff (φ : Nat → Nat) (D L : List Nat) :
    missD φ D L = 0 ↔ ∀ y ∈ D, ∃ x ∈ L, φ x = y := by
  unfold missD missI
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  refine forall_congr' fun y => forall_congr' fun _ => ?_
  simp only [Bool.not_eq_true', Bool.not_eq_false, mem_memN_map]

theorem missI_eq (D L : List Nat) : missI D L = missD id D L := by
  simp [missD]

/-! ### The three-variable classification -/

def okT (_ : Nat) : Bool := true

def Viol3 (T : List Nat) : Prop :=
  T.length ≤ 6 ∧ (∀ x ∈ tgt3, x ∈ T) ∧
    ¬ ∃ F ∈ Flist, (∀ x ∈ T, x ∈ F) ∧ ∀ y ∈ F, y ∈ T

theorem tgt3_nodup : tgt3.Nodup := by decide

theorem chk3_H1 : ∀ f L, chk3 f L = some true → L.Nodup → ∀ T, GoodT 255 V3 T → Viol3 T →
    (∀ x ∈ L, x ∈ T) → T.length ≤ L.length + f → False := by
  intro f L h hL T hT hv hLT hlen
  unfold chk3 at h
  rw [missI_eq tgt3 L] at h
  by_cases h0 : missD id tgt3 L = 0
  · have hb : Nat.beq (missD id tgt3 L) 0 = true := by rw [h0]; rfl
    rw [hb] at h
    simp only [Bool.cond_true, Option.some.injEq, Bool.and_eq_true] at h
    obtain ⟨h6, hF⟩ := h
    have h6' : L.length = 6 := Nat.eq_of_beq_eq_true h6
    obtain ⟨F, hFl, hLF, hFL⟩ := anyF_iff.1 hF
    have hTL := sub_of_len hL hT.nodup hLT (by have := hv.1; omega)
    exact hv.2.2 ⟨F, hFl, fun x hx => hLF x (hTL x hx), fun y hy => hLT y (hFL y hy)⟩
  · have hb : Nat.beq (missD id tgt3 L) 0 = false := beq_false_of_ne h0
    rw [hb] at h
    simp only [Bool.cond_false] at h
    by_cases h1 : Nat.blt f (missD id tgt3 L) = true
    · have h1' : f < missD id tgt3 L := Nat.blt_eq ▸ h1
      have := missD_le id tgt3 L T tgt3_nodup hL hT.nodup hLT
        (fun y hy => ⟨y, hv.2.1 y hy, rfl⟩)
      omega
    · have h1' : Nat.blt f (missD id tgt3 L) = false := by
        cases hh : Nat.blt f (missD id tgt3 L)
        · rfl
        · exact absurd hh h1
      rw [h1'] at h
      simp at h

theorem chk3_H3 : ∀ f L, chk3 f L = none → ∀ T, GoodT 255 V3 T → Viol3 T →
    (∀ x ∈ T, x ∈ L) → (∀ x ∈ L, x ∈ T) → False := by
  intro f L h T hT hv hTL hLT
  have h0 : missD id tgt3 L = 0 :=
    (missD_eq_zero_iff _ _ _).2 (fun y hy => ⟨y, hTL y (hv.2.1 y hy), rfl⟩)
  unfold chk3 at h
  rw [missI_eq tgt3 L] at h
  have hb : Nat.beq (missD id tgt3 L) 0 = true := by rw [h0]; rfl
  rw [hb] at h
  simp at h

theorem chk3_H2 : ∀ L, chk3 0 L ≠ none := by
  intro L h
  unfold chk3 at h
  rw [missI_eq tgt3 L] at h
  by_cases h0 : missD id tgt3 L = 0
  · have hb : Nat.beq (missD id tgt3 L) 0 = true := by rw [h0]; rfl
    rw [hb] at h; simp at h
  · have hb : Nat.beq (missD id tgt3 L) 0 = false := beq_false_of_ne h0
    have h1 : Nat.blt 0 (missD id tgt3 L) = true := by
      rw [Nat.blt_eq]; omega
    rw [hb, h1] at h; simp at h

theorem classify3 (T : List Nat) (hT : GoodT 255 V3 T) (hlen : T.length ≤ 6)
    (ht : ∀ x ∈ tgt3, x ∈ T)
    (hsearch : enum 255 okT V3 chk3 6 [] (initC 255 okT V3 V3) [] = true) :
    ∃ F ∈ Flist, (∀ x ∈ T, x ∈ F) ∧ ∀ y ∈ F, y ∈ T := by
  by_contra hcon
  refine enum_sound 255 okT V3 chk3 Viol3 (fun _ _ _ _ => rfl) chk3_H1 chk3_H3 chk3_H2 6 []
    (initC 255 okT V3 V3) [] hsearch List.nodup_nil T hT ⟨hlen, ht, hcon⟩ (by simp) (by simp)
    ?_ (by simpa using hlen)
  intro e hce _ _
  obtain ⟨h0, hV, _, u, hu, v, hv, he⟩ := hce
  simp only [List.append_nil] at hu hv
  exact mem_initC h0 hV rfl V3 u hu v hv he


/-! ### The four-variable search -/

def Viol4 (F : List Nat) (T : List Nat) : Prop :=
  T.length ≤ 7 ∧ (∀ x ∈ O4, x ∈ T) ∧ (∀ x ∈ T, allowed F x = true) ∧
    ∀ y ∈ F, ∃ x ∈ T, img x = y

theorem O4_nodup : O4.Nodup := by decide

theorem chk4_H1 (F : List Nat) (hF : F.Nodup) : ∀ f L, chk4 F f L = some true → L.Nodup →
    ∀ T, GoodT 65535 V4 T → Viol4 F T → (∀ x ∈ L, x ∈ T) → T.length ≤ L.length + f → False := by
  intro f L h hL T hT hv hLT hlen
  unfold chk4 at h
  rw [missI_eq O4 L] at h
  have e2 : missI F (L.map img) = missD img F L := rfl
  rw [e2] at h
  cases h1 : Nat.blt f (missD id O4 L)
  · rw [h1] at h
    simp only [Bool.cond_false] at h
    cases h2 : Nat.blt f (missD img F L)
    · rw [h2] at h
      simp only [Bool.cond_false] at h
      cases h3 : (Nat.beq (missD id O4 L) 0 && Nat.beq (missD img F L) 0) <;>
        simp [h3] at h
    · have h2' : f < missD img F L := Nat.blt_eq ▸ h2
      have := missD_le img F L T hF hL hT.nodup hLT hv.2.2.2
      omega
  · have h1' : f < missD id O4 L := Nat.blt_eq ▸ h1
    have := missD_le id O4 L T O4_nodup hL hT.nodup hLT
      (fun y hy => ⟨y, hv.2.1 y hy, rfl⟩)
    omega

theorem chk4_H3 (F : List Nat) : ∀ f L, chk4 F f L = none → ∀ T, GoodT 65535 V4 T → Viol4 F T →
    (∀ x ∈ T, x ∈ L) → (∀ x ∈ L, x ∈ T) → False := by
  intro f L h T hT hv hTL hLT
  have h1 : missD id O4 L = 0 :=
    (missD_eq_zero_iff _ _ _).2 (fun y hy => ⟨y, hTL y (hv.2.1 y hy), rfl⟩)
  have h2 : missD img F L = 0 :=
    (missD_eq_zero_iff _ _ _).2 (fun y hy => by
      obtain ⟨x, hx, hxy⟩ := hv.2.2.2 y hy
      exact ⟨x, hTL x hx, hxy⟩)
  unfold chk4 at h
  rw [missI_eq O4 L] at h
  have e2 : missI F (L.map img) = missD img F L := rfl
  rw [e2] at h
  simp [h1, h2] at h

theorem chk4_H2 (F : List Nat) : ∀ L, chk4 F 0 L ≠ none := by
  intro L h
  unfold chk4 at h
  rw [missI_eq O4 L] at h
  have e2 : missI F (L.map img) = missD img F L := rfl
  rw [e2] at h
  by_cases h1 : missD id O4 L = 0
  · by_cases h2 : missD img F L = 0
    · simp [h1, h2] at h
    · have : Nat.blt 0 (missD img F L) = true := by rw [Nat.blt_eq]; omega
      simp [h1, this] at h
  · have : Nat.blt 0 (missD id O4 L) = true := by rw [Nat.blt_eq]; omega
    simp [this] at h

theorem noViol4 (F : List Nat) (hF : F.Nodup) (T : List Nat) (hT : GoodT 65535 V4 T)
    (hv : Viol4 F T)
    (hsearch : enum 65535 (allowed F) V4 (chk4 F) 7 [] (initC 65535 (allowed F) V4 V4) [] = true) :
    False := by
  refine enum_sound 65535 (allowed F) V4 (chk4 F) (Viol4 F) (fun T hv x hx => hv.2.2.1 x hx)
    (chk4_H1 F hF) (chk4_H3 F) (chk4_H2 F) 7 [] (initC 65535 (allowed F) V4 V4) [] hsearch
    List.nodup_nil T hT hv (by simp) (by simp) ?_ (by simpa using hv.1)
  intro e hce _ hek
  obtain ⟨h0, hV, _, u, hu, v, hv, he⟩ := hce
  simp only [List.append_nil] at hu hv
  exact mem_initC h0 hV hek V4 u hu v hv he


/-! ### Truth tables as natural numbers -/

def bitsOf (n i : Nat) : Fin n → Bool := fun k => i.testBit k

def MM (n : Nat) : Nat := 2 ^ (2 ^ n) - 1

def Rep {n : Nat} (f : BF n) (x : Nat) : Prop :=
  x < 2 ^ (2 ^ n) ∧ ∀ i < 2 ^ n, x.testBit i = f (bitsOf n i)

theorem MM_testBit {n i : Nat} (h : i < 2 ^ n) : (MM n).testBit i = true := by
  unfold MM; rw [Nat.testBit_two_pow_sub_one]; simpa using h

theorem MM_lt (n : Nat) : MM n < 2 ^ (2 ^ n) := by
  unfold MM
  have : 0 < 2 ^ (2 ^ n) := Nat.two_pow_pos _
  omega

theorem MM_odd (n : Nat) : (MM n) % 2 = 1 := by
  have := MM_testBit (n := n) (i := 0) (Nat.two_pow_pos _)
  rw [Nat.testBit_zero] at this
  simpa using this

theorem rep_ext {n : Nat} {f : BF n} {x y : Nat} (hx : Rep f x) (hy : Rep f y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 2 ^ n
  · rw [hx.2 i hi, hy.2 i hi]
  · have h2 : 2 ^ (2 ^ n) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx.1 h2), Nat.testBit_lt_two_pow (lt_of_lt_of_le hy.1 h2)]

theorem rep_inj {n : Nat} (hs : ∀ z : Fin n → Bool, ∃ i < 2 ^ n, bitsOf n i = z)
    {f g : BF n} {x : Nat} (hf : Rep f x) (hg : Rep g x) : f = g := by
  funext z
  obtain ⟨i, hi, rfl⟩ := hs z
  rw [← hf.2 i hi, ← hg.2 i hi]

theorem rep_xorM {n : Nat} {f : BF n} {x : Nat} (s : Bool) (h : Rep f x) :
    Rep (fun z => xor s (f z)) (x ^^^ (bif s then MM n else 0)) := by
  cases s
  · simpa [Rep] using h
  · refine ⟨Nat.xor_lt_two_pow h.1 (MM_lt n), fun i hi => ?_⟩
    simp [Nat.testBit_xor, MM_testBit hi, h.2 i hi]

theorem rep_and {n : Nat} {f g : BF n} {x y : Nat} (hf : Rep f x) (hg : Rep g y) :
    Rep (fun z => f z && g z) (x &&& y) := by
  refine ⟨Nat.and_lt_two_pow x hg.1, fun i hi => ?_⟩
  rw [Nat.testBit_and, hf.2 i hi, hg.2 i hi]

theorem rep_xor {n : Nat} {f g : BF n} {x y : Nat} (hf : Rep f x) (hg : Rep g y) :
    Rep (fun z => xor (f z) (g z)) (x ^^^ y) := by
  refine ⟨Nat.xor_lt_two_pow hf.1 hg.1, fun i hi => ?_⟩
  rw [Nat.testBit_xor, hf.2 i hi, hg.2 i hi]

theorem xor_mod2 (x y : Nat) : (x ^^^ y) % 2 = (x % 2 + y % 2) % 2 := by
  have e := Nat.testBit_xor x y 0
  rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero] at e
  have hx := Nat.mod_two_eq_zero_or_one x
  have hy := Nat.mod_two_eq_zero_or_one y
  have hz := Nat.mod_two_eq_zero_or_one (x ^^^ y)
  rcases hx with h | h <;> rcases hy with h' | h' <;> rcases hz with h'' | h'' <;>
    simp [h, h', h''] at e ⊢

theorem rep_norm {n : Nat} {f : BF n} {x : Nat} (h : Rep f x) : Rep (norm f) (nrm (MM n) x) := by
  have h0 : x.testBit 0 = f (fun _ => false) := by
    have := h.2 0 (Nat.two_pow_pos _)
    rw [this]
    congr 1
    funext k
    simp [bitsOf]
  unfold nrm norm
  by_cases hf : f (fun _ => false) = true
  · have hx : x % 2 = 1 := by
      rw [hf, Nat.testBit_zero] at h0; simpa using h0
    have hb : Nat.beq (x % 2) 1 = true := by rw [hx]; rfl
    rw [hb]
    simp only [Bool.cond_true, hf, ite_true]
    simpa using rep_xorM true h
  · have hf' : f (fun _ => false) = false := by simpa using hf
    have hx : x % 2 ≠ 1 := by
      rw [hf', Nat.testBit_zero] at h0; simpa using h0
    have hb : Nat.beq (x % 2) 1 = false := beq_false_of_ne hx
    rw [hb]
    simpa [hf'] using h

/-- Configuration for `n`-variable tables with variable tables `V`. -/
structure TabCfg (n : Nat) (V : List Nat) : Prop where
  surj : ∀ z : Fin n → Bool, ∃ i < 2 ^ n, bitsOf n i = z
  vrep : ∀ v ∈ V, ∃ i : Fin n, Rep (fun z => z i) v
  vall : ∀ i : Fin n, ∃ v ∈ V, Rep (fun z => z i) v

theorem rep_const (n : Nat) (b : Bool) : Rep (fun _ : Fin n → Bool => b) (bif b then MM n else 0) := by
  cases b
  · refine ⟨by simp, fun i hi => by simp⟩
  · exact ⟨MM_lt n, fun i hi => by simpa using MM_testBit hi⟩

theorem rep_even {n : Nat} {i : Fin n} {v : Nat} (h : Rep (fun z : Fin n → Bool => z i) v) :
    v % 2 = 0 := by
  have := h.2 0 (Nat.two_pow_pos _)
  simp only [bitsOf, Nat.zero_testBit] at this
  rw [Nat.testBit_zero] at this
  simpa using this

theorem nrm_zero {n : Nat} : nrm (MM n) 0 = 0 := by
  unfold nrm; simp

theorem nrm_MM {n : Nat} : nrm (MM n) (MM n) = 0 := by
  unfold nrm
  have hb : Nat.beq (MM n % 2) 1 = true := by rw [MM_odd]; rfl
  rw [hb]; simp

theorem nrm_even {M x : Nat} (hx : x % 2 = 0) : nrm M x = x := by
  unfold nrm
  have hb : Nat.beq (x % 2) 1 = false := beq_false_of_ne (by omega)
  rw [hb]; rfl

theorem nrm_xorM {n : Nat} {x : Nat} (hx : x % 2 = 0) : nrm (MM n) (x ^^^ MM n) = x := by
  unfold nrm
  have h1 : (x ^^^ MM n) % 2 = 1 := by
    rw [xor_mod2, hx, MM_odd]
  have hb : Nat.beq ((x ^^^ MM n) % 2) 1 = true := by rw [h1]; rfl
  rw [hb]
  simp [Nat.xor_assoc]

theorem triv_iff {n : Nat} {V : List Nat} (cfg : TabCfg n V) {f : BF n} {x : Nat} (h : Rep f x) :
    Triv f ↔ (Nat.beq (nrm (MM n) x) 0 || memN (nrm (MM n) x) V) = true := by
  constructor
  · rintro (⟨b, rfl⟩ | ⟨i, b, rfl⟩)
    · have := rep_ext h (rep_const n b)
      subst this
      cases b
      · simp [nrm_zero]
      · simp [nrm_MM]
    · obtain ⟨v, hv, hrep⟩ := cfg.vall i
      have := rep_ext h (rep_xorM b hrep)
      subst this
      have hve := rep_even hrep
      cases b
      · simp only [Bool.cond_false, Nat.xor_zero]
        rw [nrm_even hve]
        simp [memN_iff, hv]
      · simp only [Bool.cond_true]
        rw [nrm_xorM hve]
        simp [memN_iff, hv]
  · intro hc
    have hn := rep_norm h
    have : Triv (norm f) := by
      simp only [Bool.or_eq_true, memN_iff] at hc
      rcases hc with hc | hc
      · have h0 := Nat.eq_of_beq_eq_true hc
        rw [h0] at hn
        have := rep_inj cfg.surj hn (rep_const n false)
        exact Or.inl ⟨false, this⟩
      · obtain ⟨i, hi⟩ := cfg.vrep _ hc
        have := rep_inj cfg.surj hn hi
        exact Or.inr ⟨i, false, by rw [this]; funext z; simp⟩
    exact triv_norm.1 this

theorem rep_op_cases :
    ∀ G : Bool → Bool → Bool, (∃ s, ∀ p q, G p q = s) ∨ (∃ s, ∀ p q, G p q = xor s p) ∨
      (∃ s, ∀ p q, G p q = xor s q) ∨
      (∃ s e1 e2, ∀ p q, G p q = xor s (xor e1 p && xor e2 q)) ∨
      (∃ s, ∀ p q, G p q = xor s (xor p q)) := by
  decide


open scoped Classical

/-! ### From straight-line families to good lists -/

noncomputable def classSet {n : Nat} (S : Finset (BF n)) : Finset (BF n) :=
  (S.image norm).filter (fun f => ¬Triv f)

theorem N_eq_card {n : Nat} (S : Finset (BF n)) : N S = (classSet S).card := rfl

theorem norm_zero_false {n : Nat} (f : BF n) : norm f (fun _ => false) = false := by
  unfold norm
  by_cases h : f (fun _ => false) = true
  · simp [h]
  · simp at h; simp [h]

theorem norm_eq_self_of {n : Nat} {g : BF n} (h : g (fun _ => false) = false) : norm g = g := by
  unfold norm; simp [h]

theorem norm_norm {n : Nat} (f : BF n) : norm (norm f) = norm f :=
  norm_eq_self_of (norm_zero_false f)

theorem mem_classSet {n : Nat} {S : Finset (BF n)} {c : BF n} :
    c ∈ classSet S ↔ ∃ f ∈ S, norm f = c ∧ ¬Triv c := by
  unfold classSet
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨f, hf, rfl⟩, hT⟩; exact ⟨f, hf, rfl, hT⟩
  · rintro ⟨f, hf, rfl, hT⟩; exact ⟨⟨f, hf, rfl⟩, hT⟩

theorem norm_of_mem_classSet {n : Nat} {S : Finset (BF n)} {c : BF n} (h : c ∈ classSet S) :
    norm c = c := by
  obtain ⟨f, _, rfl, _⟩ := mem_classSet.1 h
  exact norm_norm f

theorem classSet_insert {n : Nat} (S : Finset (BF n)) (w : BF n) :
    classSet (insert w S) = if Triv w then classSet S else insert (norm w) (classSet S) := by
  unfold classSet
  rw [Finset.image_insert, Finset.filter_insert]
  by_cases h : Triv w
  · have : Triv (norm w) := triv_norm.2 h
    simp [this, h]
  · have : ¬Triv (norm w) := fun h' => h (triv_norm.1 h')
    simp [this, h]

theorem norm_xorb {n : Nat} (s : Bool) (B : BF n) : norm (fun z => xor s (B z)) = norm B := by
  cases s
  · have : (fun z => xor false (B z)) = B := by funext z; simp
    rw [this]
  · have : (fun z => xor true (B z)) = fun z => !B z := by funext z; simp
    rw [this, norm_not]

theorem triv_xorb {n : Nat} (s : Bool) {B : BF n} (h : Triv B) : Triv (fun z => xor s (B z)) :=
  triv_norm.1 (by rw [norm_xorb]; exact triv_norm.2 h)

theorem wire_cases {n : Nat} {V : List Nat} (cfg : TabCfg n V) {S : Finset (BF n)} {T : List Nat}
    (hc1 : ∀ c ∈ classSet S, ∃ x ∈ T, Rep c x) {u : BF n} (hu : IsWire S u) :
    (∃ b, u = fun _ => b) ∨ ∃ (B : BF n) (s : Bool) (b : Nat), u = (fun z => xor s (B z)) ∧
      Rep B b ∧ b ∈ V ++ T ∧ (Triv B ∨ B ∈ classSet S) := by
  by_cases hT : Triv u
  · rcases hT with ⟨b, rfl⟩ | ⟨i, b, rfl⟩
    · exact Or.inl ⟨b, rfl⟩
    · obtain ⟨v, hv, hr⟩ := cfg.vall i
      exact Or.inr ⟨fun z => z i, b, v, rfl, hr, List.mem_append.2 (Or.inl hv),
        Or.inl (Or.inr ⟨i, false, by funext z; simp⟩)⟩
  · have hmem : u ∈ S := hu.resolve_left fun h => hT (atom_triv h)
    have hc : norm u ∈ classSet S :=
      mem_classSet.2 ⟨u, hmem, rfl, fun h => hT (triv_norm.1 h)⟩
    obtain ⟨x, hx, hr⟩ := hc1 _ hc
    rcases norm_cases u with h | h
    · exact Or.inr ⟨norm u, false, x, by funext z; rw [h]; simp, hr,
        List.mem_append.2 (Or.inr hx), Or.inr hc⟩
    · exact Or.inr ⟨norm u, true, x, by funext z; have := congrFun h z; rw [this]; simp, hr,
        List.mem_append.2 (Or.inr hx), Or.inr hc⟩

theorem gen_and {M : Nat} (b1 b2 : Nat) (e1 e2 : Bool) :
    nrm M ((b1 ^^^ (bif e1 then M else 0)) &&& (b2 ^^^ (bif e2 then M else 0))) ∈ gen M b1 b2 := by
  cases e1 <;> cases e2 <;> simp [gen]

theorem new_table {n : Nat} {V : List Nat} (cfg : TabCfg n V) {S : Finset (BF n)} {T : List Nat}
    (hc1 : ∀ c ∈ classSet S, ∃ x ∈ T, Rep c x) (hc2 : ∀ x ∈ T, ∃ c ∈ classSet S, Rep c x)
    (op : Bool → Bool → Bool) {u v : BF n} (hu : IsWire S u) (hv : IsWire S v)
    (hT : ¬Triv (fun z => op (u z) (v z))) (hnew : norm (fun z => op (u z) (v z)) ∉ classSet S) :
    ∃ x, Rep (norm (fun z => op (u z) (v z))) x ∧ Cand (MM n) V T x := by
  set w : BF n := fun z => op (u z) (v z) with hw
  -- a nontrivial class not already present
  have key : ∀ (g : BF n) (b : Nat), norm g = norm w → Rep g b →
      Rep (norm w) (nrm (MM n) b) ∧ nrm (MM n) b ≠ 0 ∧ nrm (MM n) b ∉ V ∧ nrm (MM n) b ∉ T := by
    intro g b hg hr
    have hn : Rep (norm w) (nrm (MM n) b) := by rw [← hg]; exact rep_norm hr
    have hgT : ¬Triv g := fun h => hT (triv_norm.1 (hg ▸ triv_norm.2 h))
    have := (triv_iff cfg hr).not.1 hgT
    simp only [Bool.or_eq_true, not_or, memN_iff, Nat.beq_eq] at this
    refine ⟨hn, this.1, this.2, fun hx => ?_⟩
    obtain ⟨c, hc, hrc⟩ := hc2 _ hx
    have := rep_inj cfg.surj hrc hn
    exact hnew (this ▸ hc)
  have notnew : ∀ B : BF n, (Triv B ∨ B ∈ classSet S) → ∀ s : Bool,
      norm w = norm (fun z => xor s (B z)) → False := by
    intro B hB s h
    rw [norm_xorb] at h
    rcases hB with hB | hB
    · exact hT (triv_norm.1 (h ▸ triv_norm.2 hB))
    · apply hnew
      rw [h, norm_of_mem_classSet hB]
      exact hB
  have constcase : ∀ (φ : Bool → Bool) (y : BF n), IsWire S y → w = (fun z => φ (y z)) → False := by
    intro φ y hy hwy
    rcases comp_bool φ y with ⟨b, hb⟩ | hn
    · exact hT (Or.inl ⟨b, by rw [hwy]; exact hb⟩)
    · have hn' : norm w = norm y := by rw [hwy]; exact hn
      by_cases hyT : Triv y
      · exact hT ((triv_congr hn').2 hyT)
      · have hym : y ∈ S := hy.resolve_left fun h => hyT (atom_triv h)
        exact hnew (hn' ▸ mem_classSet.2 ⟨y, hym, rfl, fun h => hyT (triv_norm.1 h)⟩)
  rcases wire_cases cfg hc1 hu with ⟨b, rfl⟩ | ⟨B1, s1, b1, rfl, hr1, hm1, hB1⟩
  · exact (constcase (op b) v hv rfl).elim
  rcases wire_cases cfg hc1 hv with ⟨b, rfl⟩ | ⟨B2, s2, b2, rfl, hr2, hm2, hB2⟩
  · exact (constcase (fun a => op a b) _ hu rfl).elim
  have hwG : w = fun z => (fun p q => op (xor s1 p) (xor s2 q)) (B1 z) (B2 z) := rfl
  rcases rep_op_cases (fun p q => op (xor s1 p) (xor s2 q)) with
    ⟨s, hs⟩ | ⟨s, hs⟩ | ⟨s, hs⟩ | ⟨s, e1, e2, hs⟩ | ⟨s, hs⟩
  · exact (hT (Or.inl ⟨s, by funext z; exact hs _ _⟩)).elim
  · exact (notnew B1 hB1 s (by congr 1; funext z; exact hs _ _)).elim
  · exact (notnew B2 hB2 s (by congr 1; funext z; exact hs _ _)).elim
  · set g : BF n := fun z => (xor e1 (B1 z)) && (xor e2 (B2 z)) with hg
    have hwg : w = fun z => xor s (g z) := by funext z; exact hs _ _
    have hr : Rep g ((b1 ^^^ (bif e1 then MM n else 0)) &&& (b2 ^^^ (bif e2 then MM n else 0))) :=
      rep_and (rep_xorM e1 hr1) (rep_xorM e2 hr2)
    obtain ⟨hn, h0, hV, hTn⟩ := key g _ (by rw [hwg, norm_xorb]) hr
    exact ⟨_, hn, h0, hV, hTn, b1, hm1, b2, hm2, gen_and b1 b2 e1 e2⟩
  · set g : BF n := fun z => xor (B1 z) (B2 z) with hg
    have hwg : w = fun z => xor s (g z) := by funext z; exact hs _ _
    have hr : Rep g (b1 ^^^ b2) := rep_xor hr1 hr2
    obtain ⟨hn, h0, hV, hTn⟩ := key g _ (by rw [hwg, norm_xorb]) hr
    refine ⟨_, hn, h0, hV, hTn, b1, hm1, b2, hm2, ?_⟩
    simp [gen]

theorem sl_good {n : Nat} {V : List Nat} (cfg : TabCfg n V) :
    ∀ S : Finset (BF n), SL S → ∃ T : List Nat, GoodT (MM n) V T ∧ T.length = N S ∧
      (∀ c ∈ classSet S, ∃ x ∈ T, Rep c x) ∧ (∀ x ∈ T, ∃ c ∈ classSet S, Rep c x) := by
  intro S hS
  induction hS with
  | empty =>
    refine ⟨[], GoodT.nil, ?_, fun c hc => by simp [classSet] at hc, by simp⟩
    simp [N_eq_card, classSet]
  | @step S op u v hS hu hv ih =>
    obtain ⟨T, hT, hlen, hc1, hc2⟩ := ih
    set w : BF n := fun x => op (u x) (v x) with hw
    by_cases hTw : Triv w
    · refine ⟨T, hT, ?_, ?_, ?_⟩
      · rw [N_eq_card, classSet_insert, if_pos hTw]; exact hlen
      · intro c hc
        rw [classSet_insert, if_pos hTw] at hc
        exact hc1 c hc
      · intro x hx
        obtain ⟨c, hc, hr⟩ := hc2 x hx
        refine ⟨c, ?_, hr⟩
        rw [classSet_insert, if_pos hTw]; exact hc
    · by_cases hin : norm w ∈ classSet S
      · have e : classSet (insert w S) = classSet S := by
          rw [classSet_insert, if_neg hTw]; exact Finset.insert_eq_of_mem hin
        refine ⟨T, hT, ?_, ?_, ?_⟩
        · rw [N_eq_card, e]; exact hlen
        · intro c hc; rw [e] at hc; exact hc1 c hc
        · intro x hx
          obtain ⟨c, hc, hr⟩ := hc2 x hx
          exact ⟨c, by rw [e]; exact hc, hr⟩
      · obtain ⟨x, hxr, hxc⟩ := new_table cfg hc1 hc2 op hu hv hTw hin
        have e : classSet (insert w S) = insert (norm w) (classSet S) := by
          rw [classSet_insert, if_neg hTw]
        refine ⟨x :: T, GoodT.cons hT hxc, ?_, ?_, ?_⟩
        · rw [N_eq_card, e, Finset.card_insert_of_notMem hin]
          simp [hlen, N_eq_card]
        · intro c hc
          rw [e] at hc
          rcases Finset.mem_insert.1 hc with rfl | hc
          · exact ⟨x, List.mem_cons_self, hxr⟩
          · obtain ⟨y, hy, hr⟩ := hc1 c hc
            exact ⟨y, List.mem_cons_of_mem _ hy, hr⟩
        · intro y hy
          rcases List.mem_cons.1 hy with rfl | hy
          · exact ⟨norm w, by rw [e]; exact Finset.mem_insert_self _ _, hxr⟩
          · obtain ⟨c, hc, hr⟩ := hc2 y hy
            exact ⟨c, by rw [e]; exact Finset.mem_insert_of_mem hc, hr⟩


/-! ### Concrete data -/

theorem cfg3 : TabCfg 3 V3 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold bitsOf; decide +kernel
  · intro v hv
    simp only [V3, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨0, by unfold Rep bitsOf; decide +kernel⟩
    · exact ⟨1, by unfold Rep bitsOf; decide +kernel⟩
    · exact ⟨2, by unfold Rep bitsOf; decide +kernel⟩
  · intro i
    fin_cases i
    · exact ⟨170, by simp [V3], by unfold Rep bitsOf; decide +kernel⟩
    · exact ⟨204, by simp [V3], by unfold Rep bitsOf; decide +kernel⟩
    · exact ⟨240, by simp [V3], by unfold Rep bitsOf; decide +kernel⟩

theorem cfg4 : TabCfg 4 V4 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold bitsOf; decide +kernel
  · intro v hv
    simp only [V4, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨0, by unfold Rep bitsOf; decide +kernel⟩
    · exact ⟨1, by unfold Rep bitsOf; decide +kernel⟩
    · exact ⟨2, by unfold Rep bitsOf; decide +kernel⟩
    · exact ⟨3, by unfold Rep bitsOf; decide +kernel⟩
  · intro i
    fin_cases i
    · exact ⟨43690, by simp [V4], by unfold Rep bitsOf; decide +kernel⟩
    · exact ⟨52428, by simp [V4], by unfold Rep bitsOf; decide +kernel⟩
    · exact ⟨61680, by simp [V4], by unfold Rep bitsOf; decide +kernel⟩
    · exact ⟨65280, by simp [V4], by unfold Rep bitsOf; decide +kernel⟩

theorem MM3 : MM 3 = 255 := by decide
theorem MM4 : MM 4 = 65535 := by decide

theorem rep_min : Rep fourInputMin 34944 := by
  unfold Rep bitsOf fourInputMin; decide +kernel
theorem rep_mid : Rep fourInputMid 61160 := by
  unfold Rep bitsOf fourInputMid; decide +kernel
theorem rep_max : Rep fourInputMax 61694 := by
  unfold Rep bitsOf fourInputMax; decide +kernel


/-! ### Restricting the last variable -/

theorem snocB_bits {i : Nat} (hi : i < 2 ^ 3) : snocB (bitsOf 3 i) false = bitsOf 4 i := by
  funext k
  cases k using Fin.lastCases with
  | last =>
    simp only [snocB_last, bitsOf]
    exact (Nat.testBit_lt_two_pow (by simpa using hi)).symm
  | cast j => simp [bitsOf]

theorem rep_r {f : BF 4} {x : Nat} (h : Rep f x) : Rep (r false f : BF 3) (x &&& 255) := by
  refine ⟨?_, fun i hi => ?_⟩
  · have : (2 : Nat) ^ (2 ^ 3) = 2 ^ 8 := by norm_num
    rw [this]
    exact Nat.and_lt_two_pow x (by norm_num)
  · rw [Nat.testBit_and]
    have h255 : (255 : Nat).testBit i = true := by
      have := Nat.testBit_two_pow_sub_one 8 i
      have e : (2 : Nat) ^ 8 - 1 = 255 := by norm_num
      rw [e] at this
      rw [this]
      simpa using hi
    rw [h255, Bool.and_true, h.2 i (by norm_num at hi ⊢; omega)]
    simp only [r]
    rw [snocB_bits hi]

theorem rep_r_norm {f : BF 4} {x : Nat} (h : Rep f x) :
    Rep (norm (r false f : BF 3)) (img x) := by
  have := rep_norm (rep_r h)
  rw [MM3] at this
  exact this

theorem atom_snoc (p : Fin 4) : Atom (fun y : Fin 3 → Bool => snocB y false p) := by
  cases p using Fin.lastCases with
  | last => exact Or.inl ⟨false, by funext y; exact snocB_last y false⟩
  | cast j => exact Or.inr ⟨j, by funext y; simp⟩

theorem not_triv_min : ¬Triv fourInputMin := fun h => by
  have := (triv_iff cfg4 rep_min).1 h
  rw [MM4] at this
  revert this; decide +kernel

theorem lost_one (S : Finset (BF 4)) (hS : SL S) (h1 : IsWire S fourInputMin) :
    N (S.image (r false : BF 4 → BF 3)) + 1 ≤ N S := by
  have hmem : fourInputMin ∈ S := h1.resolve_left fun h => not_triv_min (atom_triv h)
  have hB := stepB hS (3 : Fin 4) ⟨fourInputMin, hmem, not_triv_min, fun h => by
    have := h ![true, true, false, true] false
    revert this; decide +kernel⟩
  have hle := N_cmp_le (fun y : Fin 3 → Bool => snocB y false) atom_snoc
    (S.image (precomp (upd (3 : Fin 4) false)))
  have e : (S.image (precomp (upd (3 : Fin 4) false))).image
      (precomp (fun y : Fin 3 → Bool => snocB y false)) = S.image (r false : BF 4 → BF 3) := by
    rw [Finset.image_image]
    congr 1
    funext f y
    change f (upd (3 : Fin 4) false (snocB y false)) = f (snocB y false)
    exact congrArg f (upd_eq_self (t := (3 : Fin 4)) (snocB_last y false))
  rw [e] at hle
  omega

theorem tab_mem {n : Nat} {V : List Nat} (cfg : TabCfg n V) {S : Finset (BF n)} {T : List Nat}
    (hc1 : ∀ c ∈ classSet S, ∃ x ∈ T, Rep c x) {W : BF n} {x : Nat} (hr : Rep W x)
    (hw : IsWire S W) (hNT : ¬Triv W) (hz : x % 2 = 0) : x ∈ T := by
  have hW0 : W (fun _ => false) = false := by
    have := hr.2 0 (Nat.two_pow_pos _)
    rw [Nat.testBit_zero] at this
    have e : bitsOf n 0 = fun _ => false := by funext k; simp [bitsOf]
    rw [e] at this
    simpa [hz] using this.symm
  have hn : norm W = W := norm_eq_self_of hW0
  have hmem : W ∈ S := hw.resolve_left fun h => hNT (atom_triv h)
  have hc : W ∈ classSet S := mem_classSet.2 ⟨W, hmem, hn, hNT⟩
  obtain ⟨y, hy, hry⟩ := hc1 W hc
  rw [rep_ext hr hry]
  exact hy


/-! ### Assembly -/

theorem Flist_nodup : ∀ F ∈ Flist, F.Nodup := by decide

theorem four8_aux (hs3 : enum 255 okT V3 chk3 6 [] (initC 255 okT V3 V3) [] = true)
    (hs4 : ∀ F ∈ Flist,
      enum 65535 (allowed F) V4 (chk4 F) 7 [] (initC 65535 (allowed F) V4 V4) [] = true)
    (S : Finset (BF 4)) (hS : SL S) (h1 : IsWire S fourInputMin) (h2 : IsWire S fourInputMid)
    (h3 : IsWire S fourInputMax) : 8 ≤ N S := by
  by_contra hlt
  have hN7 : N S ≤ 7 := by omega
  have hlost := lost_one S hS h1
  have hS0 : SL (S.image (r false : BF 4 → BF 3)) := sl_r false hS
  obtain ⟨T4, hG4, hl4, hc41, hc42⟩ := sl_good cfg4 S hS
  obtain ⟨T3, hG3, hl3, hc31, hc32⟩ := sl_good cfg3 _ hS0
  rw [MM4] at hG4
  rw [MM3] at hG3
  have hT3 : T3.length ≤ 6 := by rw [hl3]; omega
  -- the three targets
  have mem3 : ∀ {W : BF 4} {x : Nat}, Rep W x → IsWire S W → x % 2 = 0 →
      ¬Triv (r false W : BF 3) → (x &&& 255) ∈ T3 := by
    intro W x hr hw hz hT
    refine tab_mem cfg3 hc31 (rep_r hr) (isWire_r false hw) hT ?_
    have : x &&& 255 = x % 256 := by
      have := Nat.and_two_pow_sub_one_eq_mod x 8
      simpa using this
    omega
  have nt3 : ∀ {W : BF 4} {x : Nat}, Rep W x → (Nat.beq (nrm 255 (x &&& 255)) 0 ||
      memN (nrm 255 (x &&& 255)) V3) = false → ¬Triv (r false W : BF 3) := by
    intro W x hr hb hT
    have := (triv_iff cfg3 (rep_r hr)).1 hT
    rw [MM3] at this
    rw [hb] at this
    exact absurd this (by simp)
  have t1 : 128 ∈ T3 := mem3 rep_min h1 (by decide) (nt3 rep_min (by decide))
  have t2 : 232 ∈ T3 := mem3 rep_mid h2 (by decide) (nt3 rep_mid (by decide))
  have t3 : 254 ∈ T3 := mem3 rep_max h3 (by decide) (nt3 rep_max (by decide))
  obtain ⟨F, hFl, hF1, hF2⟩ := classify3 T3 hG3 hT3 (by
    intro x hx
    simp only [tgt3, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact t1
    · exact t2
    · exact t3) hs3
  have hmem4 : ∀ {W : BF 4} {x : Nat}, Rep W x → IsWire S W → ¬Triv W → x % 2 = 0 → x ∈ T4 :=
    fun hr hw hT hz => tab_mem cfg4 hc41 hr hw hT hz
  have hv : Viol4 F T4 := by
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro x hx
      simp only [O4, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact hmem4 rep_min h1 not_triv_min (by decide)
      · exact hmem4 rep_mid h2 (fun h => by
          have := (triv_iff cfg4 rep_mid).1 h
          rw [MM4] at this; revert this; decide +kernel) (by decide)
      · exact hmem4 rep_max h3 (fun h => by
          have := (triv_iff cfg4 rep_max).1 h
          rw [MM4] at this; revert this; decide +kernel) (by decide)
    · -- every class has an allowed image
      intro x hx
      obtain ⟨c, hc, hrc⟩ := hc42 x hx
      have hrr : Rep (r false c : BF 3) (x &&& 255) := rep_r hrc
      have hn := rep_r_norm hrc
      by_cases hTr : Triv (r false c : BF 3)
      · have := (triv_iff cfg3 hrr).1 hTr
        rw [MM3] at this
        have : memN (img x) triv3 = true := by
          simpa [img, triv3, memN] using this
        simp [allowed, this]
      · obtain ⟨f, hf, hcf, hcT⟩ := mem_classSet.1 hc
        subst hcf
        have hnn : norm (r false (norm f) : BF 3) = norm (r false f : BF 3) := norm_r_norm false f
        have hTf : ¬Triv (norm (r false f : BF 3)) := by
          rw [← hnn]; exact fun h => hTr (triv_norm.1 h)
        have hcl : norm (r false f : BF 3) ∈ classSet (S.image (r false : BF 4 → BF 3)) :=
          mem_classSet.2 ⟨r false f, Finset.mem_image_of_mem _ hf, rfl, hTf⟩
        obtain ⟨y, hy, hry⟩ := hc31 _ hcl
        rw [← hnn] at hry
        have := rep_ext hry hn
        have hyF := hF1 y hy
        rw [this] at hyF
        simp [allowed, memN_iff, hyF]
    · intro y hy
      have hyT := hF2 y hy
      obtain ⟨c0, hc0, hr0⟩ := hc32 y hyT
      obtain ⟨g0, hg0, hgn, hc0T⟩ := mem_classSet.1 hc0
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hg0
      have hfT : ¬Triv f := fun h => hc0T (hgn ▸ triv_norm.2 (triv_r false h))
      have hcl : norm f ∈ classSet S := mem_classSet.2 ⟨f, hf, rfl, fun h => hfT (triv_norm.1 h)⟩
      obtain ⟨x, hx, hrx⟩ := hc41 _ hcl
      refine ⟨x, hx, ?_⟩
      have hn := rep_r_norm hrx
      rw [norm_r_norm, hgn] at hn
      exact rep_ext hn hr0
  exact noViol4 F (Flist_nodup F hFl) T4 hG4 hv (hs4 F hFl)


/-! ### The finite searches -/

def root3 : List (List Nat × List Nat × List Nat) :=
  kids 255 okT V3 [] [] (initC 255 okT V3 V3) []

theorem root3_eq : root3 =
  [([102], [150, 246, 144, 6, 96, 238, 34, 68, 136, 60, 252, 12, 48, 192, 90, 250, 10, 80, 160], []),
   ([238], [30, 254, 16, 14, 224, 34, 68, 136, 60, 252, 12, 48, 192, 90, 250, 10, 80, 160], [102]),
   ([34], [210, 242, 208, 2, 32, 68, 136, 60, 252, 12, 48, 192, 90, 250, 10, 80, 160], [238, 102]),
   ([68], [180, 244, 176, 4, 64, 136, 60, 252, 12, 48, 192, 90, 250, 10, 80, 160], [34, 238, 102]),
   ([136], [120, 248, 112, 8, 128, 60, 252, 12, 48, 192, 90, 250, 10, 80, 160], [68, 34, 238, 102]),
   ([60], [150, 190, 130, 20, 40, 252, 12, 48, 192, 90, 250, 10, 80, 160], [136, 68, 34, 238, 102]),
   ([252], [86, 254, 2, 84, 168, 12, 48, 192, 90, 250, 10, 80, 160], [60, 136, 68, 34, 238, 102]),
   ([12], [166, 174, 162, 4, 8, 48, 192, 90, 250, 10, 80, 160], [252, 60, 136, 68, 34, 238, 102]),
   ([48], [154, 186, 138, 16, 32, 192, 90, 250, 10, 80, 160], [12, 252, 60, 136, 68, 34, 238, 102]),
   ([192], [106, 234, 42, 64, 128, 90, 250, 10, 80, 160], [48, 12, 252, 60, 136, 68, 34, 238, 102]),
   ([90], [150, 222, 132, 18, 72, 250, 10, 80, 160], [192, 48, 12, 252, 60, 136, 68, 34, 238, 102]),
   ([250], [54, 254, 4, 50, 200, 10, 80, 160], [90, 192, 48, 12, 252, 60, 136, 68, 34, 238, 102]),
   ([10], [198, 206, 196, 2, 8, 80, 160], [250, 90, 192, 48, 12, 252, 60, 136, 68, 34, 238, 102]),
   ([80], [156, 220, 140, 16, 64, 160], [10, 250, 90, 192, 48, 12, 252, 60, 136, 68, 34, 238, 102]),
   ([160], [108, 236, 76, 32, 128], [80, 10, 250, 90, 192, 48, 12, 252, 60, 136, 68, 34, 238, 102])] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c3_0 : enum 255 okT V3 chk3 5 [102] [150, 246, 144, 6, 96, 238, 34, 68, 136, 60, 252, 12, 48, 192, 90, 250, 10, 80, 160] [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c3_1 : enum 255 okT V3 chk3 5 [238] [30, 254, 16, 14, 224, 34, 68, 136, 60, 252, 12, 48, 192, 90, 250, 10, 80, 160] [102] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c3_2 : enum 255 okT V3 chk3 5 [34] [210, 242, 208, 2, 32, 68, 136, 60, 252, 12, 48, 192, 90, 250, 10, 80, 160] [238, 102] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c3_3 : enum 255 okT V3 chk3 5 [68] [180, 244, 176, 4, 64, 136, 60, 252, 12, 48, 192, 90, 250, 10, 80, 160] [34, 238, 102] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c3_4 : enum 255 okT V3 chk3 5 [136] [120, 248, 112, 8, 128, 60, 252, 12, 48, 192, 90, 250, 10, 80, 160] [68, 34, 238, 102] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c3_5 : enum 255 okT V3 chk3 5 [60] [150, 190, 130, 20, 40, 252, 12, 48, 192, 90, 250, 10, 80, 160] [136, 68, 34, 238, 102] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c3_6 : enum 255 okT V3 chk3 5 [252] [86, 254, 2, 84, 168, 12, 48, 192, 90, 250, 10, 80, 160] [60, 136, 68, 34, 238, 102] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c3_7 : enum 255 okT V3 chk3 5 [12] [166, 174, 162, 4, 8, 48, 192, 90, 250, 10, 80, 160] [252, 60, 136, 68, 34, 238, 102] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c3_8 : enum 255 okT V3 chk3 5 [48] [154, 186, 138, 16, 32, 192, 90, 250, 10, 80, 160] [12, 252, 60, 136, 68, 34, 238, 102] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c3_9 : enum 255 okT V3 chk3 5 [192] [106, 234, 42, 64, 128, 90, 250, 10, 80, 160] [48, 12, 252, 60, 136, 68, 34, 238, 102] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c3_10 : enum 255 okT V3 chk3 5 [90] [150, 222, 132, 18, 72, 250, 10, 80, 160] [192, 48, 12, 252, 60, 136, 68, 34, 238, 102] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c3_11 : enum 255 okT V3 chk3 5 [250] [54, 254, 4, 50, 200, 10, 80, 160] [90, 192, 48, 12, 252, 60, 136, 68, 34, 238, 102] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c3_12 : enum 255 okT V3 chk3 5 [10] [198, 206, 196, 2, 8, 80, 160] [250, 90, 192, 48, 12, 252, 60, 136, 68, 34, 238, 102] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c3_13 : enum 255 okT V3 chk3 5 [80] [156, 220, 140, 16, 64, 160] [10, 250, 90, 192, 48, 12, 252, 60, 136, 68, 34, 238, 102] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c3_14 : enum 255 okT V3 chk3 5 [160] [108, 236, 76, 32, 128] [80, 10, 250, 90, 192, 48, 12, 252, 60, 136, 68, 34, 238, 102] = true := by
  decide +kernel

theorem hs3 : enum 255 okT V3 chk3 6 [] (initC 255 okT V3 V3) [] = true := by
  have hc : chk3 6 [] = none := by decide
  unfold enum
  rw [hc]
  show (root3.all (fun s => enum 255 okT V3 chk3 5 s.1 s.2.1 s.2.2)) = true
  rw [root3_eq]
  simp only [List.all_cons, List.all_nil, Bool.and_true, c3_0, c3_1, c3_2, c3_3, c3_4, c3_5, c3_6, c3_7, c3_8, c3_9, c3_10, c3_11, c3_12, c3_13, c3_14]

set_option maxRecDepth 100000 in
theorem s4_0 : enum 65535 (allowed [128, 168, 192, 232, 252, 254]) V4 (chk4 [128, 168, 192, 232, 252, 254]) 7 [] (initC 65535 (allowed [128, 168, 192, 232, 252, 254]) V4 V4) [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem s4_1 : enum 65535 (allowed [128, 136, 224, 232, 238, 254]) V4 (chk4 [128, 136, 224, 232, 238, 254]) 7 [] (initC 65535 (allowed [128, 136, 224, 232, 238, 254]) V4 V4) [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem s4_2 : enum 65535 (allowed [128, 136, 232, 238, 248, 254]) V4 (chk4 [128, 136, 232, 238, 248, 254]) 7 [] (initC 65535 (allowed [128, 136, 232, 238, 248, 254]) V4 V4) [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem s4_3 : enum 65535 (allowed [128, 160, 200, 232, 250, 254]) V4 (chk4 [128, 160, 200, 232, 250, 254]) 7 [] (initC 65535 (allowed [128, 160, 200, 232, 250, 254]) V4 V4) [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem s4_4 : enum 65535 (allowed [128, 192, 232, 234, 252, 254]) V4 (chk4 [128, 192, 232, 234, 252, 254]) 7 [] (initC 65535 (allowed [128, 192, 232, 234, 252, 254]) V4 V4) [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem s4_5 : enum 65535 (allowed [128, 160, 232, 236, 250, 254]) V4 (chk4 [128, 160, 232, 236, 250, 254]) 7 [] (initC 65535 (allowed [128, 160, 232, 236, 250, 254]) V4 V4) [] = true := by
  decide +kernel

theorem hs4 : ∀ F ∈ Flist,
    enum 65535 (allowed F) V4 (chk4 F) 7 [] (initC 65535 (allowed F) V4 V4) [] = true := by
  intro F hF
  simp only [Flist, List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [s4_0, s4_1, s4_2, s4_3, s4_4, s4_5]

end Chain27

/-- **Four-input truth tables need at least eight classes.** -/
theorem four8 : Four8 := fun S hS h1 h2 h3 => Chain27.four8_aux Chain27.hs3 Chain27.hs4 S hS h1 h2 h3

end SortVsCheck
#print axioms SortVsCheck.four8

import SortVsCheck.Cell33FourBridge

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

/-- number of demands `y ∈ D` not met by an element of `L` under `φ` -/
def missD (φ : Nat → Nat) (D L : List Nat) : Nat :=
  (D.filter (fun y => !(L.any (fun x => Nat.beq (φ x) y)))).length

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
  bif Nat.beq (missD id tgt3 L) 0 then
    some (Nat.beq L.length 6 && anyF Flist L)
  else bif Nat.blt f (missD id tgt3 L) then some true else none

def V4 : List Nat := [43690, 52428, 61680, 65280]
def O4 : List Nat := [34944, 61160, 61694]
def img (x : Nat) : Nat := nrm 255 (x &&& 255)
def triv3 : List Nat := 0 :: V3

def allowed (F : List Nat) (x : Nat) : Bool := memN (img x) F || memN (img x) triv3

def allB (p : Nat → Bool) : List Nat → Bool
  | [] => true
  | x :: l => p x && allB p l

def chk4 (F : List Nat) (f : Nat) (L : List Nat) : Option Bool :=
  bif !(allB (allowed F) L) then some true
  else bif Nat.blt f (missD id O4 L) then some true
  else bif Nat.blt f (missD img F L) then some true
  else bif Nat.beq (missD id O4 L) 0 && Nat.beq (missD img F L) 0 then some false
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

theorem missD_le (φ : Nat → Nat) (D L T : List Nat) (hD : D.Nodup) (hL : L.Nodup) (hT : T.Nodup)
    (hLT : ∀ x ∈ L, x ∈ T) (hcov : ∀ y ∈ D, ∃ x ∈ T, φ x = y) :
    missD φ D L + L.length ≤ T.length := by
  classical
  unfold missD
  set Dm := D.filter (fun y => !(L.any (fun x => Nat.beq (φ x) y))) with hDm
  have hDmn : Dm.Nodup := hD.filter _
  have hsurj : Set.SurjOn φ ((T.toFinset \ L.toFinset : Finset Nat) : Set Nat)
      (Dm.toFinset : Set Nat) := by
    intro y hy
    simp only [Finset.mem_coe, List.mem_toFinset, hDm, List.mem_filter, Bool.not_eq_true',
      List.any_eq_false] at hy
    obtain ⟨hyD, hyL⟩ := hy
    obtain ⟨x, hxT, hxy⟩ := hcov y hyD
    refine ⟨x, ?_, hxy⟩
    simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, List.mem_toFinset]
    refine ⟨hxT, fun hxL => ?_⟩
    have := hyL x hxL
    simp [hxy] at this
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

end Chain27
end SortVsCheck

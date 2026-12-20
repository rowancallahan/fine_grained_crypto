module

public import SortVsCheck.AstraPairPrefix
public import SortVsCheck.Relative

@[expose] public section

namespace SortVsCheck
open scoped Classical

/-- The prefix coordinates of the last key. -/
def lastPrefixCoords (n h s : ℕ) : Finset (Fin ((n+2)*(h+s))) :=
  Finset.univ.image (fun j : Fin h => pos (Fin.last (n+1)) (Fin.castAdd s j))

/-- The prescribed prefix, extended by zeros at all other coordinates. -/
def lastPrefixValues {n h s : ℕ} (p : Fin h → Bool) : Fin ((n+2)*(h+s)) → Bool :=
  ofKeys fun i => if i = Fin.last (n+1) then Fin.append p (fun _ => false) else fun _ => false

/-- The last key's prescribed prefix can be fixed at one class per bit,
even when some flips make the input sorted instead of unsorted. -/
theorem lastPrefix_loss {n h s : ℕ} (p : Fin h → Bool)
    {S : Finset (BF ((n+2)*(h+s)))} {f : BF ((n+2)*(h+s))}
    (hS : SL S) (hw : IsWire S f) (hspec : ∀ z, f z = true ↔ SortedKeys z)
    (hnt : ¬Triv (precomp (assignOn (lastPrefixCoords n h s) (lastPrefixValues p)) f)) :
    N (S.image (precomp (assignOn (lastPrefixCoords n h s) (lastPrefixValues p)))) + h ≤ N S := by
  let T := lastPrefixCoords n h s
  let d : Fin ((n+2)*(h+s)) → Bool := lastPrefixValues p
  let L : Fin (n+2) := Fin.last (n+1)
  let P : Fin (n+2) := ⟨n,by omega⟩
  have hpL : P ≠ L := by intro he; have hh := congrArg Fin.val he; change n = n+1 at hh; omega
  have hc : T.card = h := by
    dsimp [T,lastPrefixCoords]
    rw [Finset.card_image_of_injective _ ?_,Finset.card_univ,Fintype.card_fin]
    intro a b he
    exact Fin.ext (congrArg (fun j : Fin (h+s) => j.val) (pos_injective he).2)
  have hh : ∀ t ∈ T, ∃ z : Fin ((n+2)*(h+s)) → Bool,
      (∀ q ∈ T, z q = d q) ∧ f (upd t (!(d t)) z) ≠ f z := by
    intro t ht
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
    change ∃ z, (∀ q ∈ T, z q = d q) ∧
      f (upd (pos L (Fin.castAdd s j)) (!(d (pos L (Fin.castAdd s j)))) z) ≠ f z
    let b := Fin.castAdd s j
    let A : Fin (h+s) → Bool := Fin.append p (fun _ => false)
    let D := upd b (!(A b)) A
    have hne : val A ≠ val D := by
      intro e
      have he := congrFun (val_injective e) b
      simp [D] at he
    let M := if val A < val D then D else A
    let z : Fin ((n+2)*(h+s)) → Bool :=
      ofKeys fun i => if i = L then A else if i = P then M else fun _ => false
    have hdz : ∀ q ∈ T, z q = d q := by
      intro q hq
      obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hq
      change z (pos L _) = d (pos L _)
      simp [z,d,A,lastPrefixValues,L]
    refine ⟨z,hdz,?_⟩
    have hd : d (pos L b) = A b := by simp [d,lastPrefixValues,L,A]
    rw [hd]
    let z' := upd (pos L b) (!(A b)) z
    have hrepr : z' = ofKeys (fun i => if i = L then D else if i = P then M else fun _ => false) := by
      funext q
      obtain ⟨i,l,rfl⟩ := pos_surjective q
      by_cases hi : i = L
      · subst i
        by_cases hl : l = b
        · subst l; simp [z',D]
        · have hn : pos L l ≠ pos L b := fun he => hl (pos_injective he).2
          simp [z',D,z,upd_ne hn,upd_ne hl]
      · have hn : pos i l ≠ pos L b := fun he => hi (pos_injective he).1
        simp [z',z,hi,upd_ne hn]
    have htest (K : Fin (h+s) → Bool) :
        SortedKeys (ofKeys (fun i : Fin (n+2) =>
          if i = L then K else if i = P then M else fun _ => false)) ↔ val M ≤ val K := by
      constructor
      · intro h
        simpa [hpL] using h P L (show n ≤ n+1 by omega)
      · intro h i j hij
        simp only [key_ofKeys]
        by_cases hi : i = L
        · subst i
          have hj : j = L := Fin.ext (by have := j.isLt; change n+1 ≤ j.val at hij; change j.val = n+1; omega)
          subst j
          exact le_rfl
        · by_cases hip : i = P
          · subst i
            by_cases hj : j = L
            · subst j; simpa [hpL] using h
            · have hjp : j = P := Fin.ext (by
                have hjv : j.val ≠ n+1 := fun e => hj (Fin.ext e)
                have := j.isLt
                change n ≤ j.val at hij
                change j.val = n
                omega)
              subst j
              exact le_rfl
          · simp [hi,hip,val_const_false]
    have ha : f z = true ↔ val M ≤ val A := (hspec z).trans (htest A)
    have hb : f z' = true ↔ val M ≤ val D := (hspec z').trans (hrepr ▸ htest D)
    change f z' ≠ f z
    by_cases h : val A < val D
    · have hb' := hb.mpr (by simp [M,h])
      intro he
      have := ha.mp (he ▸ hb')
      simp [M,h] at this
      omega
    · have ha' := ha.mpr (by simp [M,h])
      intro he
      have := hb.mp (he.symm ▸ ha')
      simp [M,h] at this
      omega
  have loss := losses_of_assignment_changing_flips hS hw T d hnt hh T Finset.Subset.rfl
  rwa [hc] at loss

/-- A positive suffix width leaves two essential coordinates after the
last prefix is fixed. -/
theorem lastPrefix_not_triv {n h s : ℕ} (hs : 0 < s) (p : Fin h → Bool)
    {f : BF ((n+2)*(h+s))} (hspec : ∀ z, f z = true ↔ SortedKeys z) :
    ¬Triv (precomp (assignOn (lastPrefixCoords n h s) (lastPrefixValues p)) f) := by
  let L : Fin (n+2) := Fin.last (n+1)
  let P : Fin (n+2) := ⟨n,by omega⟩
  let b : Fin s := ⟨0,hs⟩
  let E (x : Fin 2 → Bool) : Fin ((n+2)*(h+s)) → Bool :=
    ofKeys fun i => if i = P then Fin.append p (upd b (x 0) (fun _ => false))
      else if i = L then Fin.append p (upd b (x 1) (fun _ => false))
      else fun _ => false
  have hn : P ≠ L := by intro he; have hh := congrArg Fin.val he; change n = n+1 at hh; omega
  have hE (q : Fin ((n+2)*(h+s))) : Atom (fun x => E x q) := by
    obtain ⟨i,j,rfl⟩ := pos_surjective q
    have hword (r : Fin 2) (j : Fin (h+s)) :
        Atom (fun x : Fin 2 → Bool => Fin.append p (upd b (x r) (fun _ => false)) j) := by
      refine Fin.addCases (fun l => ?_) (fun l => ?_) j
      · exact Or.inl ⟨p l,by funext x; simp [Fin.append_left]⟩
      · by_cases he : l = b
        · subst l
          exact Or.inr ⟨r,by funext x; simp [Fin.append_right]⟩
        · exact Or.inl ⟨false,by funext x; simp [Fin.append_right,upd_ne he]⟩
    by_cases hi : i = P
    · simpa [E,hi] using hword 0 j
    · by_cases hj : i = L
      · simpa [E,Ne.symm hn,hj] using hword 1 j
      · exact Or.inl ⟨false,by funext x; simp [E,hi,hj]⟩
  have hfix (x : Fin 2 → Bool) :
      assignOn (lastPrefixCoords n h s) (lastPrefixValues p) (E x) = E x := by
    funext q
    by_cases hq : q ∈ lastPrefixCoords n h s
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
      simp [assignOn,hq,lastPrefixValues,E,L,Ne.symm hn,Fin.append_left]
    · simp [assignOn,hq]
  have hsort (x : Fin 2 → Bool) : SortedKeys (E x) ↔
      val (upd b (x 0) (fun _ => false)) ≤ val (upd b (x 1) (fun _ => false)) := by
    have hp' : val (key (E x) P) = val p * 2^s + val (upd b (x 0) (fun _ => false)) := by
      simp [E,val_append]
    have hl' : val (key (E x) L) = val p * 2^s + val (upd b (x 1) (fun _ => false)) := by
      simp [E,Ne.symm hn,val_append]
    constructor
    · intro h
      have hh := h P L (show n ≤ n+1 by omega)
      rw [hp',hl'] at hh
      omega
    · intro h i j hij
      by_cases hi : i = L
      · subst i
        have hj : j = L := Fin.ext (by have := j.isLt; change n+1 ≤ j.val at hij; change j.val = n+1; omega)
        subst j
        exact le_rfl
      · by_cases hip : i = P
        · subst i
          by_cases hj : j = L
          · subst j; rw [hp',hl']; omega
          · have hjp : j = P := Fin.ext (by
              have hjv : j.val ≠ n+1 := fun e => hj (Fin.ext e)
              have := j.isLt
              change n ≤ j.val at hij
              change j.val = n
              omega)
            subst j
            exact le_rfl
        · simp [E,hi,hip,val_const_false]
  let g := precomp E (precomp (assignOn (lastPrefixCoords n h s) (lastPrefixValues p)) f)
  have hg (x : Fin 2 → Bool) : g x = true ↔ x 0 = false ∨ x 1 = true := by
    change f (assignOn _ _ (E x)) = true ↔ _
    rw [hfix,hspec,hsort]
    have hpos : 0 < val (upd b true (fun _ => false)) := val_pos (j := b) (upd_same _ _ _)
    have hz : val (upd b false (fun _ => false)) = 0 := by
      rw [upd_eq_self (t := b) (z := fun _ => false) rfl, val_const_false]
    cases x 0 <;> cases x 1 <;> simp [hz,not_le.mpr hpos]
  have hdep (i : Fin 2) : ¬IndepOf i g := by
    intro hi
    let z : Fin 2 → Bool := fun j => decide (j = 0)
    have hfalse : g z ≠ true := by simp [hg,z]
    have hv : g (upd i (decide (i = 1)) z) = true := by
      apply (hg _).mpr
      fin_cases i <;> simp [z]
    exact hfalse ((hi z (decide (i = 1))).symm.trans hv)
  intro ht
  have ht' : Triv g := triv_cmp _ hE ht
  rcases ht' with ⟨c,he⟩ | ⟨q,c,he⟩
  · exact hdep 0 (by rw [he]; intro _ _; rfl)
  · by_cases hq : q = 0
    · exact hdep 1 (by intro x v; rw [he]; simp [hq,upd_ne (by decide : (0 : Fin 2) ≠ 1)])
    · exact hdep 0 (by intro x v; rw [he]; simp [upd_ne hq])

theorem lastPrefix_loss_positive {n h s : ℕ} (hs : 0 < s) (p : Fin h → Bool)
    {S : Finset (BF ((n+2)*(h+s)))} {f : BF ((n+2)*(h+s))}
    (hS : SL S) (hw : IsWire S f) (hspec : ∀ z, f z = true ↔ SortedKeys z) :
    N (S.image (precomp (assignOn (lastPrefixCoords n h s) (lastPrefixValues p)))) + h ≤ N S :=
  lastPrefix_loss p hS hw hspec (lastPrefix_not_triv hs p hspec)

/-- Arity-polymorphic form of the last-prefix restriction. -/
theorem lastPrefix_loss_at {n h s : ℕ} (hn : 2 ≤ n) (hs : 0 < s)
    (L : Fin n) (hL : L.val = n-1) (p : Fin h → Bool)
    {S : Finset (BF (n*(h+s)))} {f : BF (n*(h+s))}
    (hS : SL S) (hw : IsWire S f) (hspec : ∀ z, f z = true ↔ SortedKeys z) :
    N (S.image (precomp (assignOn
      (Finset.univ.image (fun j : Fin h => pos L (Fin.castAdd s j)))
      (ofKeys fun i => if i = L then Fin.append p (fun _ => false) else fun _ => false)))) + h ≤ N S := by
  obtain ⟨a,rfl⟩ : ∃ a, n = a+2 := ⟨n-2,by omega⟩
  have he : L = Fin.last (a+1) := Fin.ext (by change L.val = a+1; omega)
  subst L
  exact lastPrefix_loss_positive hs p hS hw hspec

end SortVsCheck

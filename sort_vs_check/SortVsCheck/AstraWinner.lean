module

public import SortVsCheck.AstraMaskRank
public import SortVsCheck.IsolationOne
public import SortVsCheck.Phi
public import SortVsCheck.PhiBase
public import SortVsCheck.TwoKeyBase8

@[expose] public section
namespace SortVsCheck
open scoped Classical

def fullWinner {w : ℕ} (k : Fin 3) (z : Fin (3 * (w+2)) → Bool) :=
  ofKeys fun i j => if i = k then true else z (pos i j)

theorem fullWinner_atom {w : ℕ} (k : Fin 3) (p : Fin (3 * (w+2))) :
    Atom (fun z => fullWinner k z p) := by
  obtain ⟨i,j,rfl⟩ := pos_surjective p
  by_cases h : i = k
  · exact Or.inl ⟨true,by funext z; simp [fullWinner,h]⟩
  exact Or.inr ⟨pos i j,by funext z; simp [fullWinner,h]⟩

def patternWinner {w : ℕ} (k : Fin 3) (d : Fin (w+1) → Bool)
    (z : Fin (3 * (w+2)) → Bool) :=
  ofKeys fun i j => if i = k then Fin.cases true d j else z (pos i j)

theorem patternWinner_atom {w : ℕ} (k : Fin 3) (d : Fin (w+1) → Bool) (p : Fin (3 * (w+2))) :
    Atom (fun z => patternWinner k d z p) := by
  obtain ⟨i,j,rfl⟩ := pos_surjective p
  by_cases h : i = k
  · exact Or.inl ⟨Fin.cases true d j,by funext z; simp [patternWinner,h]⟩
  exact Or.inr ⟨pos i j,by funext z; simp [patternWinner,h]⟩

private theorem lowerRanks_agree {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k r : Fin 3) (hr : r.val < 2)
    (x y : Fin (3 * (w+2)) → Bool)
    (tx : ∀ i : Fin 3, x (pos i 0) = decide (i = k))
    (ty : ∀ i : Fin 3, y (pos i 0) = decide (i = k))
    (same : ∀ i, i ≠ k → key x i = key y i) :
    key (F x) r = key (F y) r := by
  have low (z : Fin (3 * (w+2)) → Bool) (tz : ∀ i : Fin 3, z (pos i 0) = decide (i = k)) :
      val (key (F z) r) < 2^(w+1) := by
    apply (val_lt_top _).mpr
    apply (hF.top z r).mpr
    have eq : (Finset.univ.filter fun i : Fin 3 => z (pos i 0) = false) = Finset.univ.erase k := by
      ext i
      simp [tz]
    rw [eq]
    simpa using hr
  have iff' (n : ℕ) (hn : n ≤ 2^(w+1)) :
      val (key (F x) r) < n ↔ val (key (F y) r) < n := by
    rw [rank_lemma (hF x).1 (hF x).2,rank_lemma (hF y).1 (hF y).2]
    suffices (Finset.univ.filter fun i : Fin 3 => val (key x i) < n) =
        (Finset.univ.filter fun i : Fin 3 => val (key y i) < n) by rw [this]
    ext i
    by_cases hi : i = k
    · subst i
      have hx : ¬val (key x k) < n := fun h => by
        have := (val_lt_top _).mp (lt_of_lt_of_le h hn)
        simp [key,tx] at this
      have hy : ¬val (key y k) < n := fun h => by
        have := (val_lt_top _).mp (lt_of_lt_of_le h hn)
        simp [key,ty] at this
      simp [hx,hy]
    simp [same i hi]
  apply val_injective
  have a := (iff' _ (low x tx)).mp (Nat.lt_succ_self _)
  have b := (iff' _ (low y ty)).mpr (Nat.lt_succ_self _)
  omega

noncomputable def winnerTwoKey {w : ℕ} (k : Fin 3) (d : Fin (w+1) → Bool)
    (T : Finset (BF (3 * (w+2)))) : Finset (BF (2 * (w+1))) :=
  ((((T.image (precomp (patternWinner k d))).image dual).image
    (precomp (permInp (w := w+2) (Equiv.swap k (Fin.last 2))))).image (precomp (isoE 2 (w+1))))

/-- Dualize the winner slice, place the isolated minimum last, and
restrict to the standard two-key embedding. -/
theorem patternWinner_twoKey {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3) (d : Fin (w+1) → Bool)
    {T : Finset (BF (3 * (w+2)))} (hT : SL T)
    (hW : ∀ p, IsWire T (fun z => F (zero {k} z) p)) :
    SL (winnerTwoKey k d T) ∧
      (∀ p, IsWire (winnerTwoKey k d T) (fun z => sort2 (w+1) z p)) ∧
      N (winnerTwoKey k d T) ≤ N (T.image (precomp (patternWinner k d))) := by
  let U := T.image (precomp (patternWinner k d))
  let σ := Equiv.swap k (Fin.last 2)
  let P := permInp (w := w+2) σ
  let E := isoE 2 (w+1)
  let G := fun z => dualSort F (P z)
  have hs : IsSort G := hF.dualSort.perm σ
  have fixed (z) (r : Fin 3) (hr : r.val < 2) :
      key (F (zero {k} (patternWinner k d (negIn (P (E z))))) ) r =
      key (F (negIn (P (E z)))) r := by
    have top (i : Fin 3) : negIn (P (E z)) (pos i 0) = decide (i = k) := by
      change (!key (permInp σ (E z)) i 0) = _
      rw [key_permInp]
      by_cases hi : i = k
      · subst i
        simp [key,σ,E,isoE]
        exact embK_last 2 (w+2) (emb1n 2 (w+1) z) 0
      have ne : σ i ≠ Fin.last 2 := by
        rw [← show σ k = Fin.last 2 from Equiv.swap_apply_left _ _]
        exact σ.injective.ne hi
      obtain ⟨j,hj⟩ := Fin.eq_castSucc_of_ne_last ne
      rw [← hj]
      simp [key,E,isoE,hi]
    apply lowerRanks_agree hF k r hr _ _ _ top
    · intro i hi
      funext j
      by_cases hj : j = 0
      · subst j; simp [key,patternWinner,hi,top]
      simp [key,patternWinner,hi,hj]
    · intro i
      by_cases h : i = k <;> simp [patternWinner,h]
  have sU : SL U := sl_cmp _ (patternWinner_atom k d) hT
  have pa : ∀ p, Atom (fun z => P z p) := fun p => Or.inr ⟨keyIdx σ (w+2) p,rfl⟩
  have ea : ∀ p, Atom (fun z => E z p) := isoE_atom 2 (w+1)
  refine ⟨sl_cmp E ea (sl_cmp P pa (sl_dual sU)),?_,
    (N_cmp_le E ea _).trans ((N_cmp_le P pa _).trans (N_dual_le U))⟩
  rw [← hs.dropMin.lowSort1.eq_sort2]
  intro p
  obtain ⟨i,j,rfl⟩ := pos_surjective p
  change IsWire (winnerTwoKey k d T) (fun z => isoF G z (pos i j))
  rw [isoF_pos]
  have wire := isWire_cmp E ea (isWire_cmp P pa (isWire_dual
    (isWire_cmp _ (patternWinner_atom k d) (hW (pos (Fin.rev i.succ) j.succ)))))
  have eq : precomp E (fun z => G z (pos i.succ j.succ)) =
      precomp E (precomp P (dual (precomp (patternWinner k d)
        (fun z => F (zero {k} z) (pos (Fin.rev i.succ) j.succ))))) := by
    funext z
    have hr : (Fin.rev i.succ).val < 2 := by fin_cases i <;> decide
    have h := congrFun (fixed z (Fin.rev i.succ) hr) j.succ
    simpa only [G,dualSort,ofKeys_pos,precomp,dual,key] using congrArg Bool.not h.symm
  rw [eq]
  exact wire

theorem patternWinner_lower {w L : ℕ} (hL : SortFamBound 2 (w+1) L)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3) (d : Fin (w+1) → Bool)
    {T : Finset (BF (3 * (w+2)))} (hT : SL T)
    (hW : ∀ p, IsWire T (fun z => F (zero {k} z) p)) :
    L ≤ N (T.image (precomp (patternWinner k d))) := by
  obtain ⟨sl,wires,le⟩ := patternWinner_twoKey hF k d hT hW
  exact (twoKeyN_iff.mp hL _ sl wires).trans le

/-- Every successive zero-top restriction down to width two is exact. -/
def TwoKeyExactChain : (m : ℕ) → Finset (BF (2 * m)) → Prop
  | 0, _ => False
  | 1, _ => False
  | 2, S => SL S ∧ (∀ p, IsWire S (fun z => sort2 2 z p)) ∧ N S = 8
  | w+3, S => SL S ∧ (∀ p, IsWire S (fun z => sort2 (w+3) z p)) ∧ N S = 4*(w+3) ∧
      TwoKeyExactChain (w+2) (S.image (precomp (emb0 (w+2))))

private theorem twoKey_dual_wires {m : ℕ} {S : Finset (BF (2*m))}
    (wires : ∀ p, IsWire S (fun z => sort2 m z p)) :
    ∀ p, IsWire (S.image dual) (fun z => sort2 m z p) := by
  intro p
  obtain ⟨i,j,rfl⟩ := pos_surjective p
  have e := dualSort_wire (n := 2) (w := m) (sort2 m) i j
  rw [(isSort_sort2 m).dualSort.eq_sort2] at e
  rw [e]
  exact isWire_dual (wires _)

private theorem twoKey_zero_step {w : ℕ} {S : Finset (BF (2*(w+3)))}
    (hs : SL S) (hW : ∀ p, IsWire S (fun z => sort2 (w+3) z p)) :
    let U := S.image (precomp (emb0 (w+2)))
    SL U ∧ (∀ p, IsWire U (fun z => sort2 (w+2) z p)) ∧ N U + 4 ≤ N S := by
    let U := S.image (precomp (emb0 (w+2)))
    have sl : SL U := sl_cmp _ (emb0_atom (w+2)) hs
    have wires (p) : IsWire U (fun z => sort2 (w+2) z p) := by
      obtain ⟨i,j,rfl⟩ := pos_surjective p
      have e : (fun z => sort2 (w+2) z (pos i j)) =
          precomp (emb0 (w+2)) (fun z => sort2 (w+3) z (pos i j.succ)) :=
        funext fun z => (sort2_emb0 (w+2) z i j).symm
      rw [e]
      exact isWire_cmp _ (emb0_atom (w+2)) (hW _)
    have drop : N U + 4 ≤ N S := step4 hs hW
    exact ⟨sl,wires,drop⟩

theorem twoKey_exact_chain {m : ℕ} (hw : 2 ≤ m) {S : Finset (BF (2*m))}
    (hs : SL S) (hW : ∀ p, IsWire S (fun z => sort2 m z p)) (cap : N S ≤ 4*m) :
    TwoKeyExactChain m S := by
  have eq := le_antisymm cap (twoKeyN_iff.mp (sortFamBound_two_4w hw) S hs hW)
  obtain ⟨w,rfl⟩ : ∃ w, m = w+2 := ⟨m-2,by omega⟩
  induction w with
  | zero => exact ⟨hs,hW,eq⟩
  | succ w ih =>
    refine ⟨hs,hW,eq,?_⟩
    let U := S.image (precomp (emb0 (w+2)))
    obtain ⟨sl,wires,drop⟩ := twoKey_zero_step hs hW
    change N U + 4 ≤ N S at drop
    have lo := twoKeyN_iff.mp (sortFamBound_two_4w (show 2 ≤ w+2 by omega)) U sl wires
    have eqU : N U = 4*(w+2) := by omega
    exact ih (by omega) sl wires eqU.le eqU

/-- Exactness forces a masked second top bit after a three-class first loss. -/
theorem twoKey_exact_mask {w : ℕ} {S : Finset (BF (2*(w+3)))}
    (hs : SL S) (hW : ∀ p, IsWire S (fun z => sort2 (w+3) z p)) (cap : N S ≤ 4*(w+3)) :
    ∃ t t' : Fin (2*(w+3)), (t = pos 0 0 ∨ t = pos 1 0) ∧
      (t' = pos 0 0 ∨ t' = pos 1 0) ∧ t ≠ t' ∧
      let U := S.image (precomp (upd t false))
      N U = 4*(w+2)+1 ∧ N (U.image (precomp (upd t' false))) = 4*(w+2) ∧
      Mask.Masked t' false U := by
  obtain ⟨sl,wires,_⟩ := twoKey_zero_step hs hW
  have lo := twoKeyN_iff.mp (sortFamBound_two_4w (show 2 ≤ w+2 by omega)) _ sl wires
  obtain ⟨t,t',ht,ht',ne,hex,hA,hC⟩ := step4_split hs hW
  change N (S.image (precomp (emb0 (w+2)))) ≤ _ at hC
  have su := sl_cmp _ (upd_atom t false) hs
  have hB := stepB su t' hex
  refine ⟨t,t',ht,ht',ne,by omega,by omega,?_⟩
  exact (Mask.masking_dichotomy su t' false hex).resolve_left (by omega)

private theorem strict_three_pairs {n : ℕ} {U : Finset (BF n)} {t : Fin n}
    (hm : Mask.Masked t false U) {f : BF n} (hf : IsWire U f)
    (a b c : Fin n → Bool)
    (ha : (f (upd t false a), f (upd t true a)) = (false,false))
    (hb : (f (upd t false b), f (upd t true b)) = (false,true))
    (hc : (f (upd t false c), f (upd t true c)) = (true,true)) :
    Mask.StrictMasked t false U := by
  have dep : ¬IndepOf t f := by
    intro h
    rw [h,h] at hb
    cases e : f b <;> simp [e] at hb
  have nt : ¬Triv f := by
    rintro (⟨d,rfl⟩ | ⟨i,d,rfl⟩)
    · exact dep fun _ _ => rfl
    by_cases e : i = t
    · subst i
      cases d <;> simp [upd_same] at ha
    exact dep fun z v => by simp [upd, e]
  apply hm.strict (hf.resolve_left fun h => nt (atom_triv h)) nt dep
  rintro ⟨op,h,hi,rfl⟩
  simp only [show ∀ z c, h (upd t c z) = h z from hi, upd_same, Prod.mk.injEq] at ha hb hc
  cases ea : h a <;> cases eb : h b <;> cases ec : h c <;> grind

theorem twoKey_strict_of_mask {w : ℕ} {S : Finset (BF (2*(w+2)))}
    (hW : ∀ p, IsWire S (fun z => sort2 (w+2) z p))
    {t u : Fin (2*(w+2))} (ht : t = pos 0 0 ∨ t = pos 1 0)
    (hu : u = pos 0 0 ∨ u = pos 1 0) (ne : t ≠ u)
    (hm : Mask.Masked u false (S.image (precomp (upd t false)))) :
    Mask.StrictMasked u false (S.image (precomp (upd t false))) := by
  let f := precomp (upd t false) (fun z => sort2 (w+2) z (pos 0 1))
  have hf : IsWire (S.image (precomp (upd t false))) f :=
    isWire_cmp _ (upd_atom t false) (hW _)
  have lo (z : Fin (2*(w+1)) → Bool) :
      f (upd u false (emb0 (w+1) z)) = (z (pos 0 0) && z (pos 1 0)) := by
    have eu : upd u false (emb0 (w+1) z) = emb0 (w+1) z :=
      upd_eq_self (by rcases hu with rfl | rfl <;> simp)
    have et : upd t false (emb0 (w+1) z) = emb0 (w+1) z :=
      upd_eq_self (by rcases ht with rfl | rfl <;> simp)
    simp only [f, precomp]
    rw [eu,et]
    exact (sort2_emb0 (w+1) z 0 0).trans (sort2_top0 z)
  obtain ⟨i,hi⟩ : ∃ i : Fin 2, ∀ z, f (upd u true (emb0 (w+1) z)) = z (pos i 0) := by
    simp only [f, precomp]
    rcases ht with rfl | rfl <;> rcases hu with rfl | rfl
    · contradiction
    · refine ⟨0, fun z => ?_⟩
      rw [low_lt (w := w) (by simp [upd]) (by simp [upd, pos_eq_iff])]
      simp [upd, pos_eq_iff]
      exact emb0_succ (w+1) z 0 0
    · refine ⟨1, fun z => ?_⟩
      rw [low_gt (w := w) (by simp [upd, pos_eq_iff]) (by simp [upd])]
      simp [upd, pos_eq_iff]
      exact emb0_succ (w+1) z 1 0
    · contradiction
  apply strict_three_pairs hm hf (emb0 (w+1) (fun _ => false))
    (emb0 (w+1) (fun p => decide (p = pos i 0))) (emb0 (w+1) (fun _ => true))
  all_goals simp only [lo,hi]
  all_goals fin_cases i <;> simp [pos_eq_iff]

theorem twoKey_exact_strict_mask {w : ℕ} {S : Finset (BF (2*(w+3)))}
    (hs : SL S) (hW : ∀ p, IsWire S (fun z => sort2 (w+3) z p)) (cap : N S ≤ 4*(w+3)) :
    ∃ t t' : Fin (2*(w+3)), (t = pos 0 0 ∨ t = pos 1 0) ∧
      (t' = pos 0 0 ∨ t' = pos 1 0) ∧ t ≠ t' ∧
      let U := S.image (precomp (upd t false))
      N U = 4*(w+2)+1 ∧ N (U.image (precomp (upd t' false))) = 4*(w+2) ∧
      Mask.StrictMasked t' false U := by
  obtain ⟨t,u,ht,hu,ne,n,n',hm⟩ := twoKey_exact_mask hs hW cap
  exact ⟨t,u,ht,hu,ne,n,n',twoKey_strict_of_mask hW ht hu ne hm⟩

/-- A gate transmitting the remaining top bit must switch on every strict inversion. -/
theorem twoKey_gate_inversion {w : ℕ} {S : Finset (BF (2*(w+1)))}
    (hW : ∀ p, IsWire S (fun z => sort2 (w+1) z p))
    {i k : Fin 2} (ne : i ≠ k) {g : BF (2*(w+1))}
    (th : ∀ f ∈ S.image (precomp (upd (pos i 0) false)), ¬Triv f → Mask.Thru (pos k 0) g f)
    (z : Fin (2*w) → Bool) (inv : val (key z k) < val (key z i)) :
    g (emb0 w z) ≠ g (upd (pos k 0) true (emb0 w z)) := by
  intro eg
  have eq : key z k = key z i := by
    funext j
    let f := precomp (upd (pos i 0) false) (fun x => sort2 (w+1) x (pos 0 j.succ))
    have low (y : Fin (2*w) → Bool) : f (emb0 w y) = sort2 w y (pos 0 j) := by
      have e : upd (pos i 0) false (emb0 w y) = emb0 w y := upd_eq_self (by simp)
      simp only [f,precomp,e,sort2_emb0]
    have nt : ¬Triv f := by
      intro h
      have e : precomp (emb0 w) f = fun y => sort2 w y (pos 0 j) := funext low
      have h' := triv_cmp _ (emb0_atom w) h
      rw [e] at h'
      exact sort2_out_nontriv _ h'
    have hf : IsWire (S.image (precomp (upd (pos i 0) false))) f :=
      isWire_cmp _ (upd_atom _ _) (hW _)
    obtain ⟨K,hK⟩ := th f (hf.resolve_left fun h => nt (atom_triv h)) nt
    have e : f (emb0 w z) = f (upd (pos k 0) true (emb0 w z)) := by
      rw [hK,hK,eg]
      simp [upd]
    rw [low] at e
    simp only [f,precomp] at e
    fin_cases i <;> fin_cases k <;> simp at ne
    · rw [sort2_of_gt inv, sort2_of_le (val_key_lt (by simp [upd])
        (by simp [upd,pos_eq_iff])).le] at e
      simpa [upd,pos_eq_iff,key] using e
    · rw [sort2_of_le inv.le, sort2_of_gt (val_key_lt (by simp [upd])
        (by simp [upd,pos_eq_iff]))] at e
      simpa [upd,pos_eq_iff,key] using e
  exact inv.ne (congrArg val eq)

/-- A constant true row forces a fixed value of the independent input
on the whole inversion region. -/
theorem twoKey_gate_parent {w : ℕ} {S : Finset (BF (2*(w+1)))}
    (hW : ∀ p, IsWire S (fun z => sort2 (w+1) z p))
    {i k : Fin 2} (ne : i ≠ k) {g h : BF (2*(w+1))}
    (th : ∀ f ∈ S.image (precomp (upd (pos i 0) false)), ¬Triv f → Mask.Thru (pos k 0) g f)
    {op : Bool → Bool → Bool} (gate : g = fun x => op (x (pos k 0)) (h x))
    (pass : op false = id ∨ op false = not) (fixed : op true false = op true true) :
    ∃ b, ∀ z : Fin (2*w) → Bool, val (key z k) < val (key z i) → h (emb0 w z) = b := by
  refine ⟨!(op false (op true false)), fun z inv => ?_⟩
  have e := twoKey_gate_inversion hW ne th z inv
  rw [gate] at e
  simp only [emb0_zero, upd_same] at e
  have row (v : Bool) : op true v = op true false := by cases v <;> simp [fixed]
  rw [row] at e
  rcases pass with p | p <;> rw [p] at e ⊢ <;>
    cases a : h (emb0 w z) <;> cases b : op true false <;> simp_all

theorem inversion_bit {w : ℕ} {i k : Fin 2} (ne : i ≠ k)
    (p : Fin (2*(w+2))) (b : Bool) :
    ∃ z : Fin (2*(w+2)) → Bool, val (key z k) < val (key z i) ∧ z p = b := by
  obtain ⟨a,j,rfl⟩ := pos_surjective p
  cases j using Fin.cases with
  | zero =>
    let y : Fin (2*(w+1)) → Bool := fun q => decide (q = pos i 0)
    have lt : val (key y k) < val (key y i) := val_key_lt (by simp [y,pos_eq_iff,ne.symm]) (by simp [y])
    cases b
    · exact ⟨emb0 (w+1) y, by simpa only [val_key_emb0] using lt, by simp⟩
    · exact ⟨emb1n 2 (w+1) y, by simpa only [val_key_emb1n, Nat.add_lt_add_iff_left] using lt, by simp⟩
  | succ j =>
    refine ⟨fun q => if q = pos a j.succ then b else decide (q = pos i 0), ?_, by simp⟩
    have hn : (0 : Fin (w+2)) ≠ j.succ := (Fin.succ_ne_zero j).symm
    exact val_key_lt (by simp [pos_eq_iff,hn,ne.symm]) (by simp [pos_eq_iff,hn])

/-- A constant true row forces a genuine gate class even after both tops are zero. -/
theorem twoKey_parent_nontriv {w : ℕ} {S : Finset (BF (2*(w+3)))}
    (hW : ∀ p, IsWire S (fun z => sort2 (w+3) z p))
    {i k : Fin 2} (ne : i ≠ k) {g h : BF (2*(w+3))}
    (hg : g ∈ S.image (precomp (upd (pos i 0) false))) (nt : ¬Triv g)
    (hi : IndepOf (pos k 0) h)
    (th : ∀ f ∈ S.image (precomp (upd (pos i 0) false)), ¬Triv f → Mask.Thru (pos k 0) g f)
    {op : Bool → Bool → Bool} (gate : g = fun x => op (x (pos k 0)) (h x))
    (pass : op false = id ∨ op false = not) (fixed : op true false = op true true) :
    ¬Triv (precomp (emb0 (w+2)) h) := by
  obtain ⟨b,hb⟩ := twoKey_gate_parent hW ne th gate pass fixed
  rintro (⟨d,hd⟩ | ⟨p,c,hp⟩)
  · have gi : IndepOf (pos i 0) g := by
      obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hg
      intro x v
      simp [precomp,upd]
    have e : g = fun x => op (x (pos k 0)) d := by
      funext x
      let z : Fin (2*(w+2)) → Bool := ofKeys fun a j => x (pos a j.succ)
      have ez : upd (pos k 0) false (upd (pos i 0) false x) = emb0 (w+2) z := by
        funext q
        obtain ⟨a,j,rfl⟩ := pos_surjective q
        cases j using Fin.cases with
        | zero =>
          have ha : a = i ∨ a = k := by fin_cases a <;> fin_cases i <;> fin_cases k <;> simp_all
          rcases ha with rfl | rfl <;> simp [upd,pos_eq_iff,ne]
        | succ j => simp [upd,pos_eq_iff,z]
      rw [← gi x false, gate]
      simp only [← hi (upd (pos i 0) false x) false, ez, show h (emb0 (w+2) z) = d from congrFun hd z]
      simp [upd,pos_eq_iff,ne.symm]
    apply nt
    rw [e]
    exact triv_comp (fun v => op v d) (Or.inr ⟨pos k 0,false,by funext x; simp⟩)
  · obtain ⟨x,hx,ex⟩ := inversion_bit (w := w) ne p false
    obtain ⟨y,hy,ey⟩ := inversion_bit (w := w) ne p true
    have e : precomp (emb0 (w+2)) h x = precomp (emb0 (w+2)) h y := (hb x hx).trans (hb y hy).symm
    rw [hp] at e
    cases c <;> simp [ex,ey] at e

theorem inversion_output_bit {w : ℕ} {i k : Fin 2} (ne : i ≠ k)
    (p : Fin (2*(w+2))) (b : Bool) :
    ∃ z : Fin (2*(w+2)) → Bool, val (key z k) < val (key z i) ∧ sort2 (w+2) z p = b := by
  obtain ⟨a,j,rfl⟩ := pos_surjective p
  fin_cases i <;> fin_cases k <;> simp at ne
  · obtain ⟨z,lt,e⟩ := inversion_bit (w := w) (i := 0) (k := 1) (by decide)
      (pos (Equiv.swap 0 1 a) j) b
    exact ⟨z,lt,(sort2_of_gt lt a j).trans e⟩
  · obtain ⟨z,lt,e⟩ := inversion_bit (w := w) (i := 1) (k := 0) (by decide) (pos a j) b
    exact ⟨z,lt,by rw [sort2_of_le lt.le]; exact e⟩

/-- The independent input survives in the actual smaller sorter outside its output classes. -/
theorem twoKey_parent_nonOut {w : ℕ} {S : Finset (BF (2*(w+3)))}
    (hW : ∀ p, IsWire S (fun z => sort2 (w+3) z p))
    {i k : Fin 2} (ne : i ≠ k) {g h : BF (2*(w+3))}
    (hg : g ∈ S.image (precomp (upd (pos i 0) false))) (nt : ¬Triv g)
    (hi : IndepOf (pos k 0) h)
    (th : ∀ f ∈ S.image (precomp (upd (pos i 0) false)), ¬Triv f → Mask.Thru (pos k 0) g f)
    {op : Bool → Bool → Bool} (gate : g = fun x => op (x (pos k 0)) (h x))
    (pass : op false = id ∨ op false = not) (fixed : op true false = op true true) :
    norm (precomp (emb0 (w+2)) h) ∈
      nonOut (S.image (precomp (emb0 (w+2)))) (outClasses (sort2 (w+2))) := by
  have hn := twoKey_parent_nontriv hW ne hg nt hi th gate pass fixed
  obtain ⟨b,hb⟩ := twoKey_gate_parent hW ne th gate pass fixed
  refine Finset.mem_filter.mpr ⟨?_,fun ht => hn (triv_norm.mp ht),?_⟩
  · obtain ⟨f,hf,ef⟩ := Finset.mem_image.mp hg
    refine Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem _ hf,?_⟩
    have e : precomp (emb0 (w+2)) f = fun z => op false (h (emb0 (w+2) z)) := by
      funext z
      have ez : upd (pos i 0) false (emb0 (w+2) z) = emb0 (w+2) z :=
        upd_eq_self (by simp)
      have he := congrFun (ef.trans gate) (emb0 (w+2) z)
      simpa only [precomp,ez,emb0_zero] using he
    rw [e]
    rcases pass with ep | ep
    · rw [ep]; rfl
    · rw [ep]; exact norm_not _
  · intro ho
    obtain ⟨p,_,e⟩ := Finset.mem_image.mp ho
    obtain ⟨x,hx,ex⟩ := inversion_output_bit (w := w) ne p false
    obtain ⟨y,hy,ey⟩ := inversion_output_bit (w := w) ne p true
    have eq : precomp (emb0 (w+2)) h x = precomp (emb0 (w+2)) h y := (hb x hx).trans (hb y hy).symm
    rcases norm_eq_cases e.symm with he | he <;> rw [he] at eq <;> simp [ex,ey] at eq

/-- Every input is the XOR of three strict inversions at width at least two. -/
theorem inversion_triple {w : ℕ} {i k : Fin 2} (ne : i ≠ k) (x : Fin (2*(w+2)) → Bool) :
    ∃ y z : Fin (2*(w+2)) → Bool, val (key y k) < val (key y i) ∧
      val (key z k) < val (key z i) ∧
      val (key (fun p => xor (x p) (xor (y p) (z p))) k) <
        val (key (fun p => xor (x p) (xor (y p) (z p))) i) := by
  let a : Fin (2*(w+1)) → Bool := fun p => decide (p = pos i 0)
  have ha : val (key a k) < val (key a i) := val_key_lt (by simp [a,pos_eq_iff,ne.symm]) (by simp [a])
  let u : Fin (2*(w+2)) → Bool := fun p => decide (p = pos i 0)
  have hu : val (key u k) < val (key u i) := val_key_lt (by simp [u,pos_eq_iff,ne.symm]) (by simp [u])
  have h0 : val (key (emb0 (w+1) a) k) < val (key (emb0 (w+1) a) i) := by simpa only [val_key_emb0] using ha
  have h1 : val (key (emb1n 2 (w+1) a) k) < val (key (emb1n 2 (w+1) a) i) := by
    simpa only [val_key_emb1n,Nat.add_lt_add_iff_left] using ha
  refine ⟨if x (pos i 0) then u else emb0 (w+1) a,
    if x (pos k 0) then emb1n 2 (w+1) a else u, by split <;> assumption, by split <;> assumption, ?_⟩
  apply val_key_lt <;> cases ei : x (pos i 0) <;> cases ek : x (pos k 0) <;>
    simp [u,pos_eq_iff,ne.symm]

theorem inversion_affine_constant {w : ℕ} {i k : Fin 2} (ne : i ≠ k)
    {v : PV (2*(w+2))} (hv : v ∈ baseSp _) {b : ZMod 2}
    (hb : ∀ z, val (key z k) < val (key z i) → v z = b) (x) : v x = b := by
  obtain ⟨y,z,hy,hz,ht⟩ := inversion_triple ne x
  let t := fun p => xor (x p) (xor (y p) (z p))
  have e : v x + v y = v z + v t := by
    unfold baseSp at hv
    clear hb
    induction hv using Submodule.span_induction with
    | mem f hf =>
      rcases hf with rfl | ⟨p,rfl⟩
      · rfl
      · simp only [zv,t]
        have aux (a b c : Bool) : (if a then (1 : ZMod 2) else 0) + (if b then 1 else 0) =
            (if c then 1 else 0) + (if xor a (xor b c) then 1 else 0) := by revert a b c; decide
        exact aux (x p) (y p) (z p)
    | zero => rfl
    | add a b _ _ ha hb =>
      simp only [Pi.add_apply]
      rw [add_add_add_comm,ha,hb,add_add_add_comm]
    | smul r a _ ha =>
      simp only [Pi.smul_apply,← smul_add,ha]
  rw [hb y hy,hb z hz,hb t ht] at e
  exact add_right_cancel e

theorem twoKey_parent_nonAffine {w : ℕ} {S : Finset (BF (2*(w+3)))}
    (hW : ∀ p, IsWire S (fun z => sort2 (w+3) z p))
    {i k : Fin 2} (ne : i ≠ k) {g h : BF (2*(w+3))}
    (hg : g ∈ S.image (precomp (upd (pos i 0) false))) (nt : ¬Triv g)
    (hi : IndepOf (pos k 0) h)
    (th : ∀ f ∈ S.image (precomp (upd (pos i 0) false)), ¬Triv f → Mask.Thru (pos k 0) g f)
    {op : Bool → Bool → Bool} (gate : g = fun x => op (x (pos k 0)) (h x))
    (pass : op false = id ∨ op false = not) (fixed : op true false = op true true) :
    zv (precomp (emb0 (w+2)) h) ∉ baseSp _ := by
  intro hv
  obtain ⟨b,hb⟩ := twoKey_gate_parent hW ne th gate pass fixed
  apply twoKey_parent_nontriv hW ne hg nt hi th gate pass fixed
  refine Or.inl ⟨b,?_⟩
  funext x
  have he := inversion_affine_constant ne hv (b := if b then 1 else 0)
    (fun z hz => by simp only [zv,precomp,hb z hz]) x
  unfold zv at he
  cases e : precomp (emb0 (w+2)) h x <;> cases b <;> simp_all

/-- Affine functions of the sorted outputs are determined by either strict orientation. -/
theorem inversion_output_affine_constant {w : ℕ} {i k : Fin 2} (ne : i ≠ k)
    {v : PV (2*(w+2))} (hv : v ∈ baseSp _) {b : ZMod 2}
    (hb : ∀ z, val (key z k) < val (key z i) → v (sort2 (w+2) z) = b) (x) : v x = b := by
  apply inversion_affine_constant (i := 1) (k := 0) (by decide) hv _ x
  intro z hz
  fin_cases i <;> fin_cases k <;> simp at ne
  · let y : Fin (2*(w+2)) → Bool := ofKeys fun a => key z (Equiv.swap 0 1 a)
    have h : val (key y 1) < val (key y 0) := by simpa [y,key] using hz
    have e : sort2 (w+2) y = z := by
      funext p
      obtain ⟨a,j,rfl⟩ := pos_surjective p
      rw [sort2_of_gt h]
      simp [y,key]
    rw [← e]
    exact hb y h
  · simpa only [sort2_of_le hz.le] using hb z hz

theorem twoKey_parent_not_output_affine {w : ℕ} {S : Finset (BF (2*(w+3)))}
    (hW : ∀ p, IsWire S (fun z => sort2 (w+3) z p))
    {i k : Fin 2} (ne : i ≠ k) {g h : BF (2*(w+3))}
    (hg : g ∈ S.image (precomp (upd (pos i 0) false))) (nt : ¬Triv g)
    (hi : IndepOf (pos k 0) h)
    (th : ∀ f ∈ S.image (precomp (upd (pos i 0) false)), ¬Triv f → Mask.Thru (pos k 0) g f)
    {op : Bool → Bool → Bool} (gate : g = fun x => op (x (pos k 0)) (h x))
    (pass : op false = id ∨ op false = not) (fixed : op true false = op true true) :
    ¬∃ v ∈ baseSp (2*(w+2)), zv (precomp (emb0 (w+2)) h) = v ∘ sort2 (w+2) := by
  rintro ⟨v,hv,e⟩
  obtain ⟨b,hb⟩ := twoKey_gate_parent hW ne th gate pass fixed
  have he := inversion_output_affine_constant ne hv (b := if b then 1 else 0) (by
    intro z hz
    exact (congrFun e z).symm.trans (by simp only [zv,precomp,hb z hz]))
  apply twoKey_parent_nonAffine hW ne hg nt hi th gate pass fixed
  rw [e, show v ∘ sort2 (w+2) = zv (fun _ => b) from funext fun x => he _]
  exact zv_const_mem b

/-- Constancy on inversions alone cannot exclude sums mixing an input and an output. -/
theorem inversion_mixed_example (w : ℕ) :
    ∃ a ∈ baseSp (2*(w+2)), ∃ v ∈ baseSp (2*(w+2)),
      (∀ z, val (key z 1) < val (key z 0) → a z + v (sort2 (w+2) z) = 0) ∧
      ∃ z, a z + v (sort2 (w+2) z) = 1 := by
  refine ⟨_,input_mem_baseSp (pos 1 0),_,input_mem_baseSp (pos 0 0),?_,?_⟩
  · intro z hz
    simp only [zv,sort2_of_gt hz,Equiv.swap_apply_left]
    have aux : ∀ b : Bool, (if b then (1 : ZMod 2) else 0) + (if b then 1 else 0) = 0 := by decide
    exact aux _
  · let z : Fin (2*(w+2)) → Bool := fun p => decide (p = pos 1 0)
    have hz : val (key z 0) < val (key z 1) :=
      val_key_lt (by simp [z,pos_eq_iff]) (by simp [z])
    refine ⟨z,?_⟩
    rw [sort2_of_le hz.le]
    simp [zv,z,pos_eq_iff]

/-- Put key k first, independent of the values. -/
def keyFirst {m : ℕ} (k : Fin 2) (z : Fin (2*m) → Bool) : Fin (2*m) → Bool :=
  ofKeys fun a => key z (Equiv.swap 0 k a)

theorem sort2_keyFirst {m : ℕ} {i k : Fin 2} (ne : i ≠ k)
    {z : Fin (2*m) → Bool} (le : val (key z k) ≤ val (key z i)) :
    sort2 m z = keyFirst k z := by
  funext p
  obtain ⟨a,j,rfl⟩ := pos_surjective p
  fin_cases i <;> fin_cases k <;> simp at ne
  · rcases le.eq_or_lt with e | lt
    · rw [sort2_of_le e.ge]
      have h := val_injective e
      fin_cases a <;> simp [keyFirst,← show ∀ t, z (pos 0 t) = z (pos 1 t) from fun t => congrFun h.symm t,key]
    · simpa [keyFirst,key] using sort2_of_gt lt a j
  · rw [sort2_of_le le]
    simp [keyFirst,key]

/-- On inversions the output contribution uniquely fixes the input contribution
once the common value b is specified. -/
theorem inversion_mixed_iff {w : ℕ} {i k : Fin 2} (ne : i ≠ k)
    {a v : PV (2*(w+2))} (ha : a ∈ baseSp _) (hv : v ∈ baseSp _) (b : ZMod 2) :
    (∀ z, val (key z k) < val (key z i) → a z + v (sort2 (w+2) z) = b) ↔
    ∀ z, a z + v (keyFirst k z) = b := by
  have hm := map_baseSp (keyFirst (m := w+2) k) (by
    intro p
    obtain ⟨r,j,rfl⟩ := pos_surjective p
    exact Or.inr ⟨pos (Equiv.swap 0 k r) j, by funext z; simp [keyFirst,key]⟩) (by
    intro p
    obtain ⟨r,j,rfl⟩ := pos_surjective p
    exact ⟨pos (Equiv.swap 0 k r) j, by intro z; simp [keyFirst,key]⟩)
  have h : Lψ (keyFirst k) v ∈ baseSp (2*(w+2)) := hm ▸ Submodule.mem_map_of_mem hv
  constructor
  · intro hc
    apply inversion_affine_constant ne ((baseSp _).add_mem ha h)
    intro z l
    change a z + v (keyFirst k z) = b
    simpa only [sort2_keyFirst ne l.le] using hc z l
  · intro hc z l
    rw [sort2_keyFirst ne l.le]
    exact hc z

theorem twoKey_parent_mixed {w : ℕ} {S : Finset (BF (2*(w+3)))}
    (hW : ∀ p, IsWire S (fun z => sort2 (w+3) z p))
    {i k : Fin 2} (ne : i ≠ k) {g h : BF (2*(w+3))}
    (th : ∀ f ∈ S.image (precomp (upd (pos i 0) false)), ¬Triv f → Mask.Thru (pos k 0) g f)
    {op : Bool → Bool → Bool} (gate : g = fun x => op (x (pos k 0)) (h x))
    (pass : op false = id ∨ op false = not) (fixed : op true false = op true true)
    {a v : PV (2*(w+2))} (ha : a ∈ baseSp _) (hv : v ∈ baseSp _)
    (mixed : ∀ z, zv (precomp (emb0 (w+2)) h) z = a z + v (sort2 (w+2) z)) :
    ∃ b : ZMod 2, (∀ z, zv (precomp (emb0 (w+2)) h) z =
      b + (v (sort2 (w+2) z) - v (keyFirst k z))) ∧
      ∀ z, val (key z k) ≤ val (key z i) → zv (precomp (emb0 (w+2)) h) z = b := by
  obtain ⟨c,hc⟩ := twoKey_gate_parent hW ne th gate pass fixed
  let b : ZMod 2 := if c then 1 else 0
  have eq := (inversion_mixed_iff ne ha hv b).mp (by
    intro z l
    rw [← mixed]
    simp only [zv,precomp,hc z l,b])
  refine ⟨b,?_,?_⟩
  · intro z
    rw [mixed,← eq z]
    abel
  · intro z l
    rw [mixed,sort2_keyFirst ne l]
    exact eq z

/-- A mixed parity constant on each strict orientation must be constant everywhere.
The two constants are allowed to differ in the hypotheses. -/
theorem mixed_both_constant {w : ℕ} {i k : Fin 2} (ne : i ≠ k)
    {a v : PV (2*(w+2))} (ha : a ∈ baseSp _) (hv : v ∈ baseSp _)
    {b c : ZMod 2}
    (hb : ∀ z, val (key z k) < val (key z i) → a z + v (sort2 (w+2) z) = b)
    (hc : ∀ z, val (key z i) < val (key z k) → a z + v (sort2 (w+2) z) = c) :
    b = c ∧ ∀ z, a z + v (sort2 (w+2) z) = b := by
  have left := (inversion_mixed_iff ne ha hv b).mp hb
  have right := (inversion_mixed_iff ne.symm ha hv c).mp hc
  have eq : b = c := by
    let z : Fin (2*(w+2)) → Bool := fun _ => false
    have tie : val (key z k) = val (key z i) := rfl
    have l := left z
    have r := right z
    rw [← sort2_keyFirst ne tie.le] at l
    rw [← sort2_keyFirst ne.symm tie.ge] at r
    exact l.symm.trans r
  refine ⟨eq,fun z => ?_⟩
  rcases le_total (val (key z k)) (val (key z i)) with h | h
  · rw [sort2_keyFirst ne h]
    exact left z
  · rw [sort2_keyFirst ne.symm h]
    exact (right z).trans eq.symm

/-- Opposite constant-row masks cannot share a restricted parent class if
the first parent is a mixed parity. No representation of the second is assumed. -/
theorem twoKey_opposite_parent_ne {w : ℕ} {S : Finset (BF (2*(w+3)))}
    (hW : ∀ p, IsWire S (fun z => sort2 (w+3) z p))
    {i k : Fin 2} (ne : i ≠ k) {g h : BF (2*(w+3))}
    (hg : g ∈ S.image (precomp (upd (pos i 0) false))) (nt : ¬Triv g)
    (hi : IndepOf (pos k 0) h)
    (th : ∀ f ∈ S.image (precomp (upd (pos i 0) false)), ¬Triv f → Mask.Thru (pos k 0) g f)
    {op : Bool → Bool → Bool} (gate : g = fun x => op (x (pos k 0)) (h x))
    (pass : op false = id ∨ op false = not) (fixed : op true false = op true true)
    {a v : PV (2*(w+2))} (ha : a ∈ baseSp _) (hv : v ∈ baseSp _)
    (mixed : ∀ z, zv (precomp (emb0 (w+2)) h) z = a z + v (sort2 (w+2) z))
    {g' h' : BF (2*(w+3))}
    (th' : ∀ f ∈ S.image (precomp (upd (pos k 0) false)), ¬Triv f → Mask.Thru (pos i 0) g' f)
    {op' : Bool → Bool → Bool} (gate' : g' = fun x => op' (x (pos i 0)) (h' x))
    (pass' : op' false = id ∨ op' false = not) (fixed' : op' true false = op' true true) :
    norm (precomp (emb0 (w+2)) h) ≠ norm (precomp (emb0 (w+2)) h') := by
  intro he
  obtain ⟨b,hb⟩ := twoKey_gate_parent hW ne th gate pass fixed
  obtain ⟨c,hc⟩ := twoKey_gate_parent hW ne.symm th' gate' pass' fixed'
  obtain ⟨d,hd⟩ : ∃ d, ∀ z, val (key z i) < val (key z k) →
      precomp (emb0 (w+2)) h z = d := by
    rcases norm_eq_cases he with e | e
    · exact ⟨c,fun z l => (congrFun e z).trans (hc z l)⟩
    · exact ⟨!c,fun z l => (congrFun e z).trans (congrArg Bool.not (hc z l))⟩
  have eq := mixed_both_constant ne ha hv (b := if b then 1 else 0) (c := if d then 1 else 0)
    (fun z l => by rw [← mixed]; simp only [zv,precomp,hb z l])
    (fun z l => by rw [← mixed]; simp only [zv,hd z l])
  apply twoKey_parent_nonAffine hW ne hg nt hi th gate pass fixed
  have e : zv (precomp (emb0 (w+2)) h) = zv (fun _ => b) :=
    funext fun z => (mixed z).trans (eq.2 z)
  rw [e]
  exact zv_const_mem b

private theorem ignored_min {m : ℕ} {f : BF (2*m)} {i k : Fin 2} (ne : i ≠ k)
    {b d : Bool} (bd : b ≠ d)
    (hb : ∀ z, val (key z k) < val (key z i) → f z = b)
    (hd : ∀ z, val (key z i) < val (key z k) → f z = d)
    {j : Fin m} (h : IndepOf (pos i j) f) :
    f (fun _ => false) = b ∧ ∀ l : Fin m,
      val (fun r => decide (r = j)) ≤ val (fun r => decide (r = l)) := by
  have step (a : Fin m → Bool) :
      ∀ x : Fin (2*m) → Bool, key x i = (fun _ => false) → key x k = a →
        val a < val (fun r => decide (r = j)) → f x = b := by
    intro x xi xk lt
    rw [← h x true]
    apply hb
    have e : key (upd (pos i j) true x) i = fun r => decide (r = j) := by
      funext r
      by_cases e : r = j
      · subst r; simp [key]
      have xr : x (pos i r) = false := congrFun xi r
      simp [key,upd,pos_eq_iff,e,xr]
    have e' : key (upd (pos i j) true x) k = a := by
      rw [← xk]; funext r; simp [key,upd,pos_eq_iff,ne.symm]
    rw [e,e']
    exact lt
  constructor
  · exact step (fun _ => false) _ rfl rfl (by rw [val_const_false]; exact val_pos (j := j) (by simp))
  intro l
  by_contra! lt
  let x : Fin (2*m) → Bool := fun p => decide (p = pos k l)
  have xi : key x i = fun _ => false := by funext r; simp [key,x,pos_eq_iff,ne]
  have xk : key x k = fun r => decide (r = l) := by funext r; simp [key,x,pos_eq_iff]
  exact bd ((step _ x xi xk lt).symm.trans (hd x (by
    rw [xi,xk,val_const_false]; exact val_pos (j := l) (by simp))))

/-- A nonconstant function constant on each strict ordering can ignore at most one bit. -/
theorem both_order_ignore_unique {m : ℕ} {f : BF (2*m)} {i k : Fin 2} (ne : i ≠ k)
    (nt : ¬Triv f) {b d : Bool}
    (hb : ∀ z, val (key z k) < val (key z i) → f z = b)
    (hd : ∀ z, val (key z i) < val (key z k) → f z = d)
    {p q : Fin (2*m)} (hp : IndepOf p f) (hq : IndepOf q f) : p = q := by
  have bd : b ≠ d := by
    rintro rfl
    apply nt
    refine Or.inl ⟨b,?_⟩
    funext x
    have hu := hp x (!x p)
    obtain ⟨a,j,rfl⟩ := pos_surjective p
    rcases lt_trichotomy (val (key x k)) (val (key x i)) with l | e | l
    · exact hb x l
    · let y := upd (pos a j) (!x (pos a j)) x
      have diff : val (key y k) ≠ val (key y i) := by
        intro ey
        have h1 := congrFun (val_injective ey) j
        have h2 := congrFun (val_injective e) j
        have ha : a = i ∨ a = k := by omega
        rcases ha with rfl | rfl <;> simp [key,y,upd,pos_eq_iff,ne,ne.symm] at h1 h2 <;> grind
      rw [← hu]
      exact diff.lt_or_gt.elim (hb y) (hd y)
    · exact hd x l
  obtain ⟨a,j,rfl⟩ := pos_surjective p
  obtain ⟨c,l,rfl⟩ := pos_surjective q
  have aux (r : Fin 2) (s : Fin m) (h : IndepOf (pos r s) f) :
      (r = i ∧ f (fun _ => false) = b ∨ r = k ∧ f (fun _ => false) = d) ∧
      ∀ t : Fin m, val (fun u => decide (u = s)) ≤ val (fun u => decide (u = t)) := by
    have hr : r = i ∨ r = k := by omega
    rcases hr with rfl | rfl
    · obtain ⟨v,w⟩ := ignored_min ne bd hb hd h
      exact ⟨Or.inl ⟨rfl,v⟩,w⟩
    · obtain ⟨v,w⟩ := ignored_min ne.symm bd.symm hd hb h
      exact ⟨Or.inr ⟨rfl,v⟩,w⟩
  obtain ⟨u,v⟩ := aux a j hp
  obtain ⟨s,t⟩ := aux c l hq
  have ej := congrFun (val_injective (le_antisymm (v l) (t j))) j
  have e : j = l := by simpa using ej
  rw [e,show a = c by grind]

theorem twoKey_shared_parent_ignore_unique {w : ℕ} {S : Finset (BF (2*(w+3)))}
    (hW : ∀ p, IsWire S (fun z => sort2 (w+3) z p))
    {i k : Fin 2} (ne : i ≠ k) {g h : BF (2*(w+3))}
    (hg : g ∈ S.image (precomp (upd (pos i 0) false))) (nt : ¬Triv g)
    (hi : IndepOf (pos k 0) h)
    (th : ∀ f ∈ S.image (precomp (upd (pos i 0) false)), ¬Triv f → Mask.Thru (pos k 0) g f)
    {op : Bool → Bool → Bool} (gate : g = fun x => op (x (pos k 0)) (h x))
    (pass : op false = id ∨ op false = not) (fixed : op true false = op true true)
    {g' h' : BF (2*(w+3))}
    (th' : ∀ f ∈ S.image (precomp (upd (pos k 0) false)), ¬Triv f → Mask.Thru (pos i 0) g' f)
    {op' : Bool → Bool → Bool} (gate' : g' = fun x => op' (x (pos i 0)) (h' x))
    (pass' : op' false = id ∨ op' false = not) (fixed' : op' true false = op' true true)
    (he : norm (precomp (emb0 (w+2)) h) = norm (precomp (emb0 (w+2)) h'))
    {p q : Fin (2*(w+2))} (hp : IndepOf p (precomp (emb0 (w+2)) h))
    (hq : IndepOf q (precomp (emb0 (w+2)) h)) : p = q := by
  obtain ⟨b,hb⟩ := twoKey_gate_parent hW ne th gate pass fixed
  obtain ⟨c,hc⟩ := twoKey_gate_parent hW ne.symm th' gate' pass' fixed'
  obtain ⟨d,hd⟩ : ∃ d, ∀ z, val (key z i) < val (key z k) →
      precomp (emb0 (w+2)) h z = d := by
    rcases norm_eq_cases he with e | e
    · exact ⟨c,fun z l => (congrFun e z).trans (hc z l)⟩
    · exact ⟨!c,fun z l => (congrFun e z).trans (congrArg Bool.not (hc z l))⟩
  exact both_order_ignore_unique ne (twoKey_parent_nontriv hW ne hg nt hi th gate pass fixed)
    hb hd hp hq

private theorem norm_ignore {m : ℕ} {p : Fin m} (f : BF m) :
    IndepOf p (norm f) ↔ IndepOf p f := by
  rcases norm_cases f with e | e <;> simp [e,IndepOf]

/-- A family of normalized targets needs at most one supporting input per
target plus one per distinct nontrivial gate class in the derivation. -/
theorem sl_target_support {m : ℕ} {S : Finset (BF m)} (hs : SL S)
    (F : Finset (BF m)) (hf : ∀ f ∈ F, Triv f ∨ f ∈ S.image norm) :
    ∃ D : Finset (Fin m), D.card ≤ N S + F.card ∧
      ∀ p ∉ D, ∀ f ∈ F, IndepOf p f := by
  induction hs generalizing F with
  | empty =>
    induction F using Finset.induction_on with
    | empty => exact ⟨∅,by simp,by simp⟩
    | @insert f F hn ih =>
      obtain ⟨D,hD,hI⟩ := ih (fun g hg => hf g (Finset.mem_insert_of_mem hg))
      have ht : Triv f := by simpa using hf f (by simp)
      rw [Finset.card_insert_of_notMem hn]
      rcases ht with ⟨b,rfl⟩ | ⟨i,b,rfl⟩
      · refine ⟨D,by omega,?_⟩
        intro p hp g hg
        rcases Finset.mem_insert.mp hg with rfl | h
        · exact fun _ _ => rfl
        exact hI p hp g h
      · refine ⟨insert i D,by have := Finset.card_insert_le i D; omega,?_⟩
        intro p hp g hg
        simp at hp
        rcases Finset.mem_insert.mp hg with rfl | h
        · intro z c; simp [upd,Ne.symm hp.1]
        exact hI p hp.2 g h
  | @step S op u v _ hu hv ih =>
    let g : BF m := fun x => op (u x) (v x)
    have old (f) (h : f ∈ F) (ne : f ≠ norm g) : Triv f ∨ f ∈ S.image norm := by
      simpa [Finset.image_insert,← show g = (fun x => op (u x) (v x)) from rfl,ne] using hf f h
    by_cases good : ∀ f ∈ F, Triv f ∨ f ∈ S.image norm
    · obtain ⟨D,d,t⟩ := ih F good
      exact ⟨D,d.trans (Nat.add_le_add_right (N_insert_ge S g) _),t⟩
    push Not at good
    obtain ⟨f,hf',nt,nm⟩ := good
    have eq : f = norm g := by by_contra n; exact nm ((old f hf' n).resolve_left nt)
    subst f
    have drop := N_insert_new (S := S) (h := g) (fun h => nt (triv_norm.mpr h))
      (fun f h e => nm (Finset.mem_image.mpr ⟨f,h,e⟩))
    let A := F.erase (norm g)
    have wire (w) (hw : IsWire S w) : Triv (norm w) ∨ norm w ∈ S.image norm :=
      hw.imp (fun h => triv_norm.mpr (atom_triv h)) (fun h => Finset.mem_image_of_mem _ h)
    obtain ⟨D,d,t⟩ := ih (insert (norm u) (insert (norm v) A)) (by
      intro w hw
      simp only [Finset.mem_insert,A,Finset.mem_erase] at hw
      rcases hw with rfl | rfl | ⟨ne,h⟩
      · exact wire u hu
      · exact wire v hv
      exact old w h ne)
    refine ⟨D,?_,?_⟩
    · have := Finset.card_insert_le (norm u) (insert (norm v) A)
      have := Finset.card_insert_le (norm v) A
      have size : A.card + 1 = F.card := Finset.card_erase_add_one hf'
      change D.card ≤ N (insert g S) + F.card
      omega
    intro p hp f h
    by_cases e : f = norm g
    · rw [e,norm_ignore]
      exact indepOf_op op u v ((norm_ignore u).mp (t p hp _ (by simp)))
        ((norm_ignore v).mp (t p hp _ (by simp)))
    exact t p hp f (by simp [A,h,e])

theorem sl_ignore_unique_lower {m : ℕ} {S : Finset (BF m)} (hs : SL S)
    {f : BF m} (hf : norm f ∈ S.image norm)
    (hu : ∀ p q, IndepOf p f → IndepOf q f → p = q) : m ≤ N S + 2 := by
  obtain ⟨D,d,t⟩ := sl_target_support hs {norm f} (by intro g hg; rw [Finset.mem_singleton.mp hg]; exact Or.inr hf)
  have hc : Dᶜ.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    exact hu p q ((norm_ignore f).mp (t p (Finset.mem_compl.mp hp) _ (by simp)))
      ((norm_ignore f).mp (t q (Finset.mem_compl.mp hq) _ (by simp)))
  simp only [Finset.card_singleton] at d
  rw [Finset.card_compl,Fintype.card_fin] at hc
  omega

/-- Any straight-line subfamily realizing the shared restricted class
already pays at least 2m−2 classes for low width m. -/
theorem twoKey_shared_parent_lower {w : ℕ} {S : Finset (BF (2*(w+3)))}
    (hW : ∀ p, IsWire S (fun z => sort2 (w+3) z p))
    {i k : Fin 2} (ne : i ≠ k) {g h : BF (2*(w+3))}
    (hg : g ∈ S.image (precomp (upd (pos i 0) false))) (nt : ¬Triv g)
    (hi : IndepOf (pos k 0) h)
    (th : ∀ f ∈ S.image (precomp (upd (pos i 0) false)), ¬Triv f → Mask.Thru (pos k 0) g f)
    {op : Bool → Bool → Bool} (gate : g = fun x => op (x (pos k 0)) (h x))
    (pass : op false = id ∨ op false = not) (fixed : op true false = op true true)
    {g' h' : BF (2*(w+3))}
    (th' : ∀ f ∈ S.image (precomp (upd (pos k 0) false)), ¬Triv f → Mask.Thru (pos i 0) g' f)
    {op' : Bool → Bool → Bool} (gate' : g' = fun x => op' (x (pos i 0)) (h' x))
    (pass' : op' false = id ∨ op' false = not) (fixed' : op' true false = op' true true)
    (he : norm (precomp (emb0 (w+2)) h) = norm (precomp (emb0 (w+2)) h'))
    {U : Finset (BF (2*(w+2)))} (su : SL U)
    (hu : norm (precomp (emb0 (w+2)) h) ∈ U.image norm) :
    2*(w+2)-2 ≤ N U := by
  have lower := sl_ignore_unique_lower su hu (fun _ _ hp hq =>
    twoKey_shared_parent_ignore_unique hW ne hg nt hi th gate pass fixed th' gate' pass' fixed' he hp hq)
  omega

private theorem first_dep_prefix {m : ℕ} {T : Finset (BF m)} (hs : SL T) (t : Fin m)
    (hex : ∃ f ∈ T, ¬Triv f ∧ ¬IndepOf t f) :
    ∃ A ⊆ T, SL A ∧ (∀ f ∈ A, ¬Triv f → IndepOf t f) ∧
      ∃ g ∈ T, ¬Triv g ∧ ¬IndepOf t g ∧
        (Triv (precomp (upd t false) g) ∨ ∃ h ∈ A, ¬Triv h ∧ IndepOf t h ∧
          norm (precomp (upd t false) h) = norm (precomp (upd t false) g)) := by
  induction hs with
  | empty => simp at hex
  | @step S op u v hs hu hv ih =>
    by_cases e : ∃ f ∈ S, ¬Triv f ∧ ¬IndepOf t f
    · obtain ⟨A,sub,sl,all,g,hg,rest⟩ := ih e
      exact ⟨A,sub.trans (Finset.subset_insert _ _),sl,all,g,Finset.mem_insert_of_mem hg,rest⟩
    obtain ⟨g,hg,nt,dep,r,hr,kill⟩ :=
      first_bad (.step op u v hs hu hv) (IndepOf t) (fun _ _ _ => rfl) indepOf_op hex
    have er : r = t := by
      by_contra n
      exact hr fun z c => upd_ne n c z
    subst r
    push Not at e
    refine ⟨S,Finset.subset_insert _ _,hs,e,g,hg,nt,dep,?_⟩
    rcases kill false with h | ⟨h,hh,ht,hi,eq⟩
    · exact Or.inl h
    have gn : g ∉ S := fun h => dep (e g h nt)
    have ge := (Finset.mem_insert.mp hg).resolve_right gn
    refine Or.inr ⟨h,(Finset.mem_insert.mp hh).resolve_left ?_,ht,hi,eq⟩
    intro he
    exact dep ((he.trans ge.symm) ▸ hi)

/-- Under one-class loss, a surviving mask class has an independent derivation. -/
theorem tight_mask_prefix {m : ℕ} {T : Finset (BF m)} (hs : SL T) {t : Fin m}
    {g h : BF m} (hg : g ∈ T) (nt : ¬Triv g) (dep : ¬IndepOf t g)
    (hw : IsWire T h) (hi : IndepOf t h) {op : Bool → Bool → Bool}
    (gate : g = fun x => op (x t) (h x))
    (live : ¬Triv (precomp (upd t false) g))
    (tight : N (T.image (precomp (upd t false))) + 1 = N T) :
    ∃ A ⊆ T, SL A ∧ (∀ f ∈ A, ¬Triv f → IndepOf t f) ∧
      norm (precomp (upd t false) g) ∈ A.image norm := by
  obtain ⟨A,sub,sl,all,u,hu,ut,ud,uk⟩ := first_dep_prefix hs t ⟨g,hg,nt,dep⟩
  have eq : norm g = norm u := by
    by_contra ne
    have kill : Mask.TwoKill t false T := by
      refine ⟨g,hg,u,hu,nt,ut,ne,?_⟩
      intro f hf
      have safe (w) (wi : IndepOf t w) : norm w ≠ norm g ∧ norm w ≠ norm u :=
        ⟨fun e => dep (Mask.indepOf_congr e wi),fun e => ud (Mask.indepOf_congr e wi)⟩
      rcases hf with rfl | rfl
      · rcases Mask.kill_g false hw hi gate with ht | ⟨w,wm,wt,wi,we⟩
        · exact Or.inl ht
        exact Or.inr ⟨w,wm,wt,(safe w wi).1,(safe w wi).2,we⟩
      · rcases uk with ht | ⟨w,wm,wt,wi,we⟩
        · exact Or.inl ht
        exact Or.inr ⟨w,sub wm,wt,(safe w wi).1,(safe w wi).2,we⟩
    have := kill.drop
    omega
  have e := cmp_congr (upd t false) eq
  refine ⟨A,sub,sl,all,?_⟩
  rcases uk with ht | ⟨w,wm,_,wi,we⟩
  · exact absurd ((triv_congr e).2 ht) live
  have ew : precomp (upd t false) w = w := funext fun z => wi z false
  rw [ew] at we
  exact Finset.mem_image.mpr ⟨w,wm,we.trans e.symm⟩
theorem twoKey_shared_independent_lower {w : ℕ} {S : Finset (BF (2*(w+3)))}
    (hW : ∀ p, IsWire S (fun z => sort2 (w+3) z p))
    {i k : Fin 2} (ne : i ≠ k) {g h : BF (2*(w+3))}
    (hg : g ∈ S.image (precomp (upd (pos i 0) false))) (nt : ¬Triv g)
    (hi : IndepOf (pos k 0) h)
    (th : ∀ f ∈ S.image (precomp (upd (pos i 0) false)), ¬Triv f → Mask.Thru (pos k 0) g f)
    {op : Bool → Bool → Bool} (gate : g = fun x => op (x (pos k 0)) (h x))
    (pass : op false = id ∨ op false = not) (fixed : op true false = op true true)
    {g' h' : BF (2*(w+3))}
    (th' : ∀ f ∈ S.image (precomp (upd (pos k 0) false)), ¬Triv f → Mask.Thru (pos i 0) g' f)
    {op' : Bool → Bool → Bool} (gate' : g' = fun x => op' (x (pos i 0)) (h' x))
    (pass' : op' false = id ∨ op' false = not) (fixed' : op' true false = op' true true)
    (he : norm (precomp (emb0 (w+2)) h) = norm (precomp (emb0 (w+2)) h'))
    (hw : IsWire (S.image (precomp (upd (pos i 0) false))) h)
    (dep : ¬IndepOf (pos k 0) g)
    (sl : SL (S.image (precomp (upd (pos i 0) false))))
    (tight : N ((S.image (precomp (upd (pos i 0) false))).image
      (precomp (upd (pos k 0) false))) + 1 = N (S.image (precomp (upd (pos i 0) false)))) :
    ∃ A ⊆ S.image (precomp (upd (pos i 0) false)), SL A ∧
      (∀ f ∈ A, ¬Triv f → IndepOf (pos k 0) f) ∧ 2*(w+2)-2 ≤ N A := by
  let e := emb0 (w+2)
  let u := upd (pos k 0 : Fin (2*(w+3))) false
  have eq : norm (precomp e (precomp u g)) = norm (precomp e h) := by
    have a : precomp e (precomp u g) = fun z => op false (h (e z)) := by
      funext z
      have ez : u (e z) = e z := upd_eq_self (by simp [e])
      simp only [precomp,gate,ez,e,emb0_zero]
    rw [a]
    rcases pass with p | p
    · rw [p]; rfl
    · rw [p]; exact norm_not _
  have live : ¬Triv (precomp u g) := fun ht =>
    twoKey_parent_nontriv hW ne hg nt hi th gate pass fixed
      ((triv_congr eq).mp (triv_cmp e (emb0_atom _) ht))
  obtain ⟨A,sub,sa,all,mem⟩ := tight_mask_prefix sl hg nt dep hw hi gate live tight
  refine ⟨A,sub,sa,all,?_⟩
  obtain ⟨f,hf,ef⟩ := Finset.mem_image.mp mem
  have hu : norm (precomp e h) ∈ (A.image (precomp e)).image norm :=
    Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem _ hf,(cmp_congr e ef).trans eq⟩
  exact (twoKey_shared_parent_lower hW ne hg nt hi th gate pass fixed th' gate' pass' fixed' he
    (sl_cmp e (emb0_atom _) sa) hu).trans (N_cmp_le e (emb0_atom _) A)

theorem independent_add_dependent {m : ℕ} {T A : Finset (BF m)} (sub : A ⊆ T)
    {t : Fin m} (all : ∀ f ∈ A, ¬Triv f → IndepOf t f) :
    N A + ((T.image norm).filter fun f => ¬Triv f ∧ ¬IndepOf t f).card ≤ N T := by
  let I := (A.image norm).filter fun f => ¬Triv f
  let D := (T.image norm).filter fun f => ¬Triv f ∧ ¬IndepOf t f
  have dis : Disjoint I D := by
    apply Finset.disjoint_left.mpr
    intro f fi fd
    obtain ⟨fm,nt⟩ := Finset.mem_filter.mp fi
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp fm
    exact (Finset.mem_filter.mp fd).2.2 ((norm_ignore u).mpr
      (all u hu (fun ht => nt (triv_norm.mpr ht))))
  change I.card + D.card ≤ _
  rw [← Finset.card_union_of_disjoint dis]
  apply Finset.card_le_card
  intro f hf
  rcases Finset.mem_union.mp hf with hi | hd
  · obtain ⟨fm,nt⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.image_mono norm sub fm,nt⟩
  obtain ⟨fm,nt,_⟩ := Finset.mem_filter.mp hd
  exact Finset.mem_filter.mpr ⟨fm,nt⟩

noncomputable def topDependent {m : ℕ} (T : Finset (BF m)) (t : Fin m) :=
  (T.image norm).filter fun f => ¬Triv f ∧ ¬IndepOf t f

def IsLowClass (m : ℕ) (i : Fin 2) (f : BF (2*(m+1))) : Prop :=
  ∃ (r : Fin 2) (j : Fin m), f = norm (precomp (upd (pos i 0) false)
    (fun x => sort2 (m+1) x (pos r j.succ)))

/-- After fixing one top bit to zero, the remaining top affects all low outputs. -/
theorem twoKey_dependent_outputs {m : ℕ} {S : Finset (BF (2*(m+1)))}
    (hW : ∀ p, IsWire S (fun z => sort2 (m+1) z p))
    {i k : Fin 2} (ne : i ≠ k) :
    let T := S.image (precomp (upd (pos i 0) false))
    let D := topDependent T (pos k 0)
    outClasses (sort2 m) ⊆ (D.filter (IsLowClass m i)).image (fun f => norm (precomp (emb0 m) f)) := by
  intro T D a ha
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨r,j,rfl⟩ := pos_surjective p
  let f := precomp (upd (pos i 0) false) (fun x => sort2 (m+1) x (pos r j.succ))
  have lo : precomp (emb0 m) f = fun z => sort2 m z (pos r j) := by
    funext z
    have e : upd (pos i 0) false (emb0 m z) = emb0 m z := upd_eq_self (by simp)
    simp only [f,precomp,e,sort2_emb0]
  have nt : ¬Triv (precomp (emb0 m) f) := by rw [lo]; exact sort2_out_nontriv _
  have nf : ¬Triv f := fun h => nt (triv_cmp _ (emb0_atom m) h)
  have hf : IsWire T f := isWire_cmp _ (upd_atom _ _) (hW _)
  refine Finset.mem_image.mpr ⟨norm f,?_,by rw [norm_cmp_norm,lo]⟩
  refine Finset.mem_filter.mpr ⟨?_,r,j,rfl⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (hf.resolve_left fun h => nf (atom_triv h)),
    fun h => nf (triv_norm.mp h),?_⟩
  intro h
  have dep : IndepOf (pos k 0) f := (norm_ignore f).mp h
  apply nt
  right
  refine ⟨pos (Equiv.swap 0 i r) j,false,?_⟩
  funext z
  change f (emb0 m z) = _
  rw [← dep (emb0 m z) true]
  simp only [f,precomp,Bool.false_xor]
  fin_cases i <;> fin_cases k <;> simp at ne
  · rw [sort2_of_le (val_key_lt (by simp [upd]) (by simp [upd,pos_eq_iff])).le]
    simp [upd,pos_eq_iff]
  · rw [sort2_of_gt (val_key_lt (by simp [upd]) (by simp [upd,pos_eq_iff]))]
    simp [upd,pos_eq_iff]

/-- Apart from the mask and low outputs, at most two dependent classes remain. -/
theorem twoKey_shared_dependent_budget {w : ℕ} {S : Finset (BF (2*(w+3)))}
    (hW : ∀ p, IsWire S (fun z => sort2 (w+3) z p))
    {i k : Fin 2} (ne : i ≠ k) {g h : BF (2*(w+3))}
    (hg : g ∈ S.image (precomp (upd (pos i 0) false))) (nt : ¬Triv g)
    (hi : IndepOf (pos k 0) h)
    (th : ∀ f ∈ S.image (precomp (upd (pos i 0) false)), ¬Triv f → Mask.Thru (pos k 0) g f)
    {op : Bool → Bool → Bool} (gate : g = fun x => op (x (pos k 0)) (h x))
    (pass : op false = id ∨ op false = not) (fixed : op true false = op true true)
    {g' h' : BF (2*(w+3))}
    (th' : ∀ f ∈ S.image (precomp (upd (pos k 0) false)), ¬Triv f → Mask.Thru (pos i 0) g' f)
    {op' : Bool → Bool → Bool} (gate' : g' = fun x => op' (x (pos i 0)) (h' x))
    (pass' : op' false = id ∨ op' false = not) (fixed' : op' true false = op' true true)
    (he : norm (precomp (emb0 (w+2)) h) = norm (precomp (emb0 (w+2)) h'))
    (hw : IsWire (S.image (precomp (upd (pos i 0) false))) h)
    (dep : ¬IndepOf (pos k 0) g)
    (sl : SL (S.image (precomp (upd (pos i 0) false))))
    (tight : N ((S.image (precomp (upd (pos i 0) false))).image
      (precomp (upd (pos k 0) false))) + 1 = N (S.image (precomp (upd (pos i 0) false))))
    (cap : N (S.image (precomp (upd (pos i 0) false))) ≤ 4*(w+2)+1) :
    let T := S.image (precomp (upd (pos i 0) false))
    let D := topDependent T (pos k 0)
    ((D.filter fun f => ¬IsLowClass (w+2) i f).erase (norm g)).card ≤ 2 := by
  intro T D
  obtain ⟨A,sub,_,all,lower⟩ := twoKey_shared_independent_lower hW ne hg nt hi th gate pass fixed
    th' gate' pass' fixed' he hw dep sl tight
  have total : N A + D.card ≤ N T := independent_add_dependent sub all
  have outputs := Finset.card_le_card (twoKey_dependent_outputs hW ne)
  rw [card_outClasses_sort2] at outputs
  have lo : 2*(w+2) ≤ (D.filter (IsLowClass (w+2) i)).card := outputs.trans Finset.card_image_le
  have gm : norm g ∈ D.filter (fun f => ¬IsLowClass (w+2) i f) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hg,
      fun h => nt (triv_norm.mp h),fun h => dep ((norm_ignore g).mp h)⟩,?_⟩
    rintro ⟨r,j,e⟩
    have no := (Finset.mem_filter.mp (twoKey_parent_nonOut hW ne hg nt hi th gate pass fixed)).2.2
    apply no
    refine Finset.mem_image.mpr ⟨pos r j,Finset.mem_univ _,?_⟩
    have eq := cmp_congr (emb0 (w+2)) e
    have ez (z) : upd (pos i 0) false (emb0 (w+2) z) = emb0 (w+2) z := upd_eq_self (by simp)
    unfold precomp at eq
    simp only [gate,emb0_zero,ez,sort2_emb0] at eq
    rw [← eq]
    rcases pass with p | p
    · rw [p]; rfl
    · rw [p]; exact norm_not _
  have split : (D.filter (IsLowClass (w+2) i)).card + (D.filter fun f => ¬IsLowClass (w+2) i f).card = D.card := Finset.card_filter_add_card_filter_not _
  have er := Finset.card_erase_add_one gm
  change N T ≤ _ at cap
  omega

/-- Both keys may share any prefix leaving at least two bits. -/
def TwoKeyExactTree : (m : ℕ) → Finset (BF (2*m)) → Prop
  | 0, _ => False
  | 1, _ => False
  | 2, S => TwoKeyExactChain 2 S
  | w+3, S => TwoKeyExactChain (w+3) S ∧
      TwoKeyExactTree (w+2) (S.image (precomp (emb0 (w+2)))) ∧
      TwoKeyExactTree (w+2) (S.image (precomp (emb1n 2 (w+2))))

theorem twoKey_exact_tree {m : ℕ} (hw : 2 ≤ m) {S : Finset (BF (2*m))}
    (hs : SL S) (hW : ∀ p, IsWire S (fun z => sort2 m z p)) (cap : N S ≤ 4*m) :
    TwoKeyExactTree m S := by
  obtain ⟨w,rfl⟩ : ∃ w, m = w+2 := ⟨m-2,by omega⟩
  induction w with
  | zero => exact twoKey_exact_chain hw hs hW cap
  | succ w ih =>
    refine ⟨twoKey_exact_chain hw hs hW cap,?_,?_⟩
    · obtain ⟨sl,wires,drop⟩ := twoKey_zero_step hs hW
      exact ih (by omega) sl wires (by omega)
    let V := (S.image dual).image (precomp (emb0 (w+2)))
    obtain ⟨sv,wv,dropv⟩ := twoKey_zero_step (sl_dual hs) (twoKey_dual_wires hW)
    have equ : V.image dual = S.image (precomp (emb1n 2 (w+2))) := by
      unfold V
      rw [Finset.image_image, Finset.image_image]
      have neg (z : Fin (2*(w+2)) → Bool) :
          negIn (emb0 (w+2) (negIn z)) = emb1n 2 (w+2) z := by
        funext p
        obtain ⟨i,j,rfl⟩ := pos_surjective p
        cases j using Fin.cases <;> simp [negIn]
      congr 1
      funext f z
      simp only [Function.comp_apply, dual, precomp, neg, Bool.not_not]
    rw [← equ]
    apply ih (by omega) (sl_dual sv) (twoKey_dual_wires wv)
    rw [N_dual] at dropv ⊢
    omega

theorem patternWinner_all {w : ℕ} (k : Fin 3) :
    patternWinner (w := w) k (fun _ => true) = fullWinner k := by
  funext z p
  obtain ⟨i,j,rfl⟩ := pos_surjective p
  cases j using Fin.cases <;> simp [patternWinner,fullWinner]

/-- Dualize the winner slice, place the isolated minimum last, and
restrict to the standard two-key embedding. -/
theorem fullWinner_lower {w L : ℕ} (hL : SortFamBound 2 (w+1) L)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (hT : SL T)
    (hW : ∀ p, IsWire T (fun z => F (zero {k} z) p)) :
    L ≤ N (T.image (precomp (fullWinner k))) := by
  rw [← patternWinner_all]
  exact patternWinner_lower hL hF k _ hT hW

/-- Dualize the winner slice, place the isolated minimum last, and
restrict to the standard two-key embedding. -/
theorem lastTop_one_lower {w L : ℕ} (hL : SortFamBound 2 (w+1) L)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (hT : SL T)
    (hW : ∀ p, IsWire T (fun z => F (zero {k} z) p)) :
    L ≤ N (T.image (precomp (upd (pos k 0) true))) := by
  have eq : (T.image (precomp (upd (pos k 0) true))).image (precomp (fullWinner k)) =
      T.image (precomp (fullWinner k)) := by
    rw [Finset.image_image]
    congr 1
    funext f z
    exact congrArg f (upd_eq_self (by simp [fullWinner]))
  have h := N_cmp_le _ (fullWinner_atom k) (T.image (precomp (upd (pos k 0) true)))
  rw [eq] at h
  exact (fullWinner_lower hL hF k hT hW).trans h

/-- Combine the two-key base bound and the masked loss on the same slice. -/
theorem muxResidual_tight_winner_interval {w B : ℕ} (hw : 2 ≤ w+1)
    (hB : SortFamBound 3 (w+1) B)
    {S : Finset (BF (3 * (w+2)))} {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hN : N (twoTopZeroW S i j) = B + 1) :
    let n := N ((twoTopZeroW S i j).image (precomp (upd (pos k 0) true)))
    4 * (w+1) ≤ n ∧ n + (w+1) ≤ B := by
  refine ⟨?_,muxResidual_tight_one_bound hw hB hF hS hW hij hik hjk hN⟩
  have ht : twoTopZeroW S i j = S.image (precomp (zero ({k} : Finset (Fin 3)))) := by
    have hR := univ_erase_pair i j k hjk hij hik
    have hz : ({j,k} : Finset (Fin 3)).erase j = {k} := by ext a; simp [hjk]
    rw [← hz, ← image_zero_upd, zero_pair_eq S hR]
    rfl
  rw [ht]
  exact lastTop_one_lower (sortFamBound_two_4w hw) hF k (sl_cmp _ (zero_atom {k}) hS)
    (fun p => isWire_cmp _ (zero_atom {k}) (hW p))

/-- Fixing the entire winner makes each direct XOR partner a signed copy
of the mask, while every maximum low output becomes constant. -/
private theorem fullWinner_direct_rigidity {w : ℕ} (hw : 3 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} {g : BF (3 * (w+2))} (D : Finset (Fin (w+1))) (v : Fin (w+1) → BF (3 * (w+2)))
    (hg : ∀ s, Mask.Thru (pos k 0) g (maxLowResidual F k s)) (gm : g ∈ T)
    (hv : ∀ i, IsWire T (v i)) (op : Fin (w+1) → Bool → Bool → Bool)
    (gate : ∀ i, maxLowResidual F k i = fun z => op i (g z) (v i z))
    (essential : ∀ i ∈ D, ∃ c, op i false c ≠ op i true c)
    (hW : ∀ i, IsWire T (maxLowResidual F k i)) :
    N (T.image (precomp (fullWinner k))) + ((w+1) + D.card) ≤ N T ∧
    (N (T.image (precomp (fullWinner k))) + ((w+1) + D.card) = N T → ¬Triv g →
      ¬Triv (precomp (fullWinner k) g) ∧
      ∀ u ∈ T, ¬Triv u → IndepOf (pos k 0) u →
        norm (precomp (fullWinner k) u) = norm (precomp (fullWinner k) g) →
        norm u = norm g) := by
  have : Nontrivial (Fin (w+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let e := fullWinner (w := w) k
  let f := maxLowResidual F k
  let A := Finset.univ.image (fun i => norm (f i))
  let C := D.image (fun i => norm (v i))
  have nt (i) : ¬Triv (f i) := fun a =>
    (maxLowResidual_zero_classes hF k).1 i (triv_cmp _ (upd_atom (pos k 0) false) a)
  have fi : Function.Injective (fun i => norm (f i)) :=
    fun _ _ a => (maxLowResidual_zero_classes hF k).2 (cmp_congr (upd (pos k 0) false) a)
  have vi := lastTop_direct_partners_injective hw hF k hg v op gate
  have dis : Disjoint A C := by
    apply Finset.disjoint_left.mpr
    intro q hq hq'
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨i,di,he⟩ := Finset.mem_image.mp hq'
    exact lastTop_partner_not_rank hw hF k 2 i j hg (op i) (gate i) (essential i di) he
  have card : (A ∪ C).card = ((w+1) + D.card) := by
    rw [Finset.card_union_of_disjoint dis]
    simp [A,C,Finset.card_image_of_injective _ fi,Finset.card_image_of_injective _ vi]
  have outside : norm g ∉ A ∪ C := by
    intro a
    rcases Finset.mem_union.mp a with ha | hc
    · obtain ⟨i,_,eq⟩ := Finset.mem_image.mp ha
      obtain ⟨s,hs⟩ := exists_ne i
      obtain ⟨x,hx,ox⟩ := lastTop_mask_pattern hF k s (hg s) (fun _ => false) true
      obtain ⟨y,hy,oy⟩ := lastTop_mask_pattern hF k s (hg s) (fun _ => false) false
      have x0 : f i x = false := ox i hs.symm
      have y0 : f i y = false := oy i hs.symm
      rcases norm_eq_cases eq with he | he
      · simp [he,hx] at x0
      · simp [he,hy] at y0
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp hc
    have thru : ∀ j, Mask.Thru (pos k 0) (v i) (f j) := by
      intro j
      obtain ⟨K,hK⟩ := hg j
      rcases norm_eq_cases eq with h | h
      · exact ⟨K,by simpa [h,f] using hK⟩
      · exact ⟨fun b => K (!b),by simpa [h,f] using hK⟩
    exact lastTop_no_two_transmitting_parents (by omega) hF k i hg thru (op i) (gate i)
  have nv (i) : ¬Triv (v i) := by
    intro tr
    have mixed := lastTop_direct_partner_mixed (by omega) hF k i hg (op i) (gate i)
    obtain ⟨z,_,ne⟩ := mixed false
    rcases tr with ⟨b,hb⟩ | ⟨p,b,hb⟩
    · simp [hb] at ne
    by_cases hp : p = pos k 0
    · obtain ⟨y,_,ny⟩ := mixed true
      subst p
      cases b <;> simp [hb] at ny
    simp [hb,upd_ne hp] at ne
  have constant (i) (z) : f i (e z) = true := by
    have a := congrFun (maxLowResidual_one_literal hF k i) (e z)
    simp only [precomp,upd_eq_self (show e z (pos k 0) = true by simp [e,fullWinner])] at a
    exact a.trans (by simp [e,fullWinner])
  have merge (i) (di : i ∈ D) : norm (precomp e (v i)) = norm (precomp e g) := by
    obtain ⟨s,hs⟩ := exists_ne i
    obtain ⟨b,hb⟩ := lastTop_direct_xor hF k hs.symm (hg s) (op i) (gate i) (essential i di)
    have eq : precomp e (v i) = fun z => xor (!b) (precomp e g z) := by
      funext z
      have a := constant i z
      simp only [f,gate,hb] at a
      simp only [precomp]
      revert a; generalize g (e z) = x; generalize v i (e z) = y; cases b <;> cases x <;> cases y <;> decide
    rw [eq]
    cases b <;> simp [norm_not]
  have present : ∀ q ∈ A ∪ C, ∃ u ∈ T, ¬Triv u ∧ norm u = q := by
    intro q hq
    rcases Finset.mem_union.mp hq with a | c
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp a
      exact ⟨f i,(hW i).resolve_left (fun h => nt i (atom_triv h)),nt i,rfl⟩
    obtain ⟨i,di,rfl⟩ := Finset.mem_image.mp c
    exact ⟨v i,(hv i).resolve_left (fun h => nv i (atom_triv h)),nv i,rfl⟩
  have killed : ∀ u ∈ T, norm u ∈ A ∪ C → Triv (precomp e u) ∨
      ∃ r ∈ T, ¬Triv r ∧ norm r ∉ A ∪ C ∧ norm (precomp e r) = norm (precomp e u) := by
    intro u _ hu
    rcases Finset.mem_union.mp hu with a | c
    · obtain ⟨i,_,eq⟩ := Finset.mem_image.mp a
      exact Or.inl ((triv_congr (cmp_congr e eq)).mp (.inl ⟨true,funext (constant i)⟩))
    obtain ⟨i,di,eq⟩ := Finset.mem_image.mp c
    have ge := (merge i di).symm.trans (cmp_congr e eq)
    by_cases tr : Triv g
    · exact Or.inl ((triv_congr ge).mp (triv_cmp e (fullWinner_atom k) tr))
    exact Or.inr ⟨g,gm,tr,outside,ge⟩

  constructor
  · have h := drop_set e (fullWinner_atom k) _ present killed
    rwa [card] at h
  intro eq ng
  have rigid := drop_set_tight e (fullWinner_atom k) _ present killed
    (by rw [card]; exact eq) gm ng outside
  refine ⟨rigid.1,?_⟩
  intro u hu nu iu
  apply rigid.2 u hu nu
  intro bad
  rcases Finset.mem_union.mp bad with a | c
  · obtain ⟨i,_,hi⟩ := Finset.mem_image.mp a
    have ind := Mask.indepOf_congr hi.symm iu
    have low := (maxLowResidual_zero_classes hF k).1 i
    have high := maxLowResidual_one_literal hF k i
    change precomp (upd (pos k 0) true) (f i) = _ at high
    rw [precomp_upd_of_indep ind true] at high
    change ¬Triv (precomp (upd (pos k 0) false) (f i)) at low
    rw [precomp_upd_of_indep ind false,high] at low
    exact low (atom_triv (.inr ⟨_,rfl⟩))
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp c
  have ind := Mask.indepOf_congr hi.symm iu
  obtain ⟨z,_,ne⟩ := lastTop_direct_partner_mixed (by omega) hF k i hg (op i) (gate i) false
  simp [ind z true,ind z false] at ne

/-- The maximum outputs and their direct partners disappear together. -/
theorem fullWinner_direct_loss {w : ℕ} (hw : 3 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} {g : BF (3 * (w+2))} (v : Fin (w+1) → BF (3 * (w+2)))
    (hg : ∀ s, Mask.Thru (pos k 0) g (maxLowResidual F k s)) (gm : g ∈ T)
    (hv : ∀ i, IsWire T (v i)) (op : Fin (w+1) → Bool → Bool → Bool)
    (gate : ∀ i, maxLowResidual F k i = fun z => op i (g z) (v i z))
    (essential : ∀ i, ∃ c, op i false c ≠ op i true c)
    (hW : ∀ i, IsWire T (maxLowResidual F k i)) :
    N (T.image (precomp (fullWinner k))) + 2 * (w+1) ≤ N T := by
  have loss := (fullWinner_direct_rigidity hw hF k Finset.univ v hg gm hv op gate
    (fun i _ => essential i) hW).1
  simpa [two_mul] using loss

/-- A nontrivial mask read from the top and an independent wire costs one
additional class, including when the reader merges with its partner. -/
private theorem fullWinner_selected_loss {w : ℕ} (hw : 3 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} {g : BF (3 * (w+2))} (D : Finset (Fin (w+1))) (v : Fin (w+1) → BF (3 * (w+2)))
    (hg : ∀ s, Mask.Thru (pos k 0) g (maxLowResidual F k s)) (gm : g ∈ T)
    (ng : ¬Triv g) (dg : ¬IndepOf (pos k 0) g)
    {r : BF (3 * (w+2))} (wr : IsWire T r) (ir : IndepOf (pos k 0) r)
    (readOp : Bool → Bool → Bool) (reader : g = fun z => readOp (z (pos k 0)) (r z))
    (hv : ∀ i, IsWire T (v i)) (op : Fin (w+1) → Bool → Bool → Bool)
    (gate : ∀ i, maxLowResidual F k i = fun z => op i (g z) (v i z))
    (essential : ∀ i ∈ D, ∃ c, op i false c ≠ op i true c)
    (hW : ∀ i, IsWire T (maxLowResidual F k i)) :
    N (T.image (precomp (fullWinner k))) + ((w+1) + D.card) + 1 ≤ N T := by
  obtain ⟨le,rigid⟩ := fullWinner_direct_rigidity hw hF k D v hg gm hv op gate essential hW
  by_contra bad
  obtain ⟨surv,inj⟩ := rigid (by omega) ng
  let e := fullWinner (w := w) k
  have eq : precomp e g = fun z => readOp true (precomp e r z) := by
    funext z
    simp [precomp,reader,e,fullWinner]
  rcases comp_bool (readOp true) (precomp e r) with ⟨b,hb⟩ | h
  · exact surv (.inl ⟨b,eq.trans hb⟩)
  rw [← eq] at h
  have nr : ¬Triv r := fun tr => surv ((triv_congr h).mpr (triv_cmp e (fullWinner_atom k) tr))
  exact dg (Mask.indepOf_congr (inj r (wr.resolve_left (fun a => nr (atom_triv a))) nr ir h.symm) ir)

/-- Each selected essential direct output adds a loss, with no decoding
assumption on the remaining maximum bits. -/
theorem fullWinner_partial_loss {w : ℕ} (hw : 3 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} {g : BF (3 * (w+2))} (D : Finset (Fin (w+1))) (v : Fin (w+1) → BF (3 * (w+2)))
    (hg : ∀ s, Mask.Thru (pos k 0) g (maxLowResidual F k s)) (gm : g ∈ T)
    (ng : ¬Triv g) (dg : ¬IndepOf (pos k 0) g)
    {r : BF (3 * (w+2))} (wr : IsWire T r) (ir : IndepOf (pos k 0) r)
    (readOp : Bool → Bool → Bool) (reader : g = fun z => readOp (z (pos k 0)) (r z))
    (hv : ∀ i ∈ D, IsWire T (v i)) (op : Fin (w+1) → Bool → Bool → Bool)
    (gate : ∀ i ∈ D, maxLowResidual F k i = fun z => op i (g z) (v i z))
    (essential : ∀ i ∈ D, ∃ c, op i false c ≠ op i true c)
    (hW : ∀ i, IsWire T (maxLowResidual F k i)) :
    N (T.image (precomp (fullWinner k))) + ((w+1) + D.card) + 1 ≤ N T := by
  -- Outside D use the output itself and the second projection as a
  -- bookkeeping identity. No gate or partner is charged there.
  let u := fun i => if i ∈ D then v i else maxLowResidual F k i
  let p := fun i => if i ∈ D then op i else fun _ y => y
  apply fullWinner_selected_loss hw hF k D u hg gm ng dg wr ir readOp reader _ p _ _ hW
  · intro i
    by_cases hi : i ∈ D
    · simpa [u,hi] using hv i hi
    simpa [u,hi] using hW i
  · intro i
    by_cases hi : i ∈ D
    · simpa [p,u,hi] using gate i hi
    simp [p,u,hi]
  · intro i hi
    simpa [p,hi] using essential i hi

/-- A nontrivial mask read from the top and an independent wire costs one
additional class, including when the reader merges with its partner. -/
theorem fullWinner_reader_loss {w : ℕ} (hw : 3 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} {g : BF (3 * (w+2))} (v : Fin (w+1) → BF (3 * (w+2)))
    (hg : ∀ s, Mask.Thru (pos k 0) g (maxLowResidual F k s)) (gm : g ∈ T)
    (ng : ¬Triv g) (dg : ¬IndepOf (pos k 0) g)
    {r : BF (3 * (w+2))} (wr : IsWire T r) (ir : IndepOf (pos k 0) r)
    (readOp : Bool → Bool → Bool) (reader : g = fun z => readOp (z (pos k 0)) (r z))
    (hv : ∀ i, IsWire T (v i)) (op : Fin (w+1) → Bool → Bool → Bool)
    (gate : ∀ i, maxLowResidual F k i = fun z => op i (g z) (v i z))
    (essential : ∀ i, ∃ c, op i false c ≠ op i true c)
    (hW : ∀ i, IsWire T (maxLowResidual F k i)) :
    N (T.image (precomp (fullWinner k))) + 2 * (w+1) + 1 ≤ N T := by
  have loss := fullWinner_selected_loss hw hF k Finset.univ v hg gm ng dg wr ir readOp reader
    hv op gate (fun i _ => essential i) hW
  simpa [two_mul] using loss

/-- The two-key sorter and the two lost groups give a joint lower bound. -/
theorem fullWinner_direct_lower {w : ℕ} (hw : 3 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} {g : BF (3 * (w+2))} (v : Fin (w+1) → BF (3 * (w+2)))
    (hg : ∀ s, Mask.Thru (pos k 0) g (maxLowResidual F k s)) (gm : g ∈ T)
    (hv : ∀ i, IsWire T (v i)) (op : Fin (w+1) → Bool → Bool → Bool)
    (gate : ∀ i, maxLowResidual F k i = fun z => op i (g z) (v i z))
    (essential : ∀ i, ∃ c, op i false c ≠ op i true c)
    (hT : SL T) (hW : ∀ p, IsWire T (fun z => F (zero {k} z) p)) :
    6 * (w+1) ≤ N T := by
  have lower := fullWinner_lower (sortFamBound_two_4w (by omega : 2 ≤ w+1)) hF k hT hW
  have loss := fullWinner_direct_loss hw hF k v hg gm hv op gate essential
    (fun i => hW (pos 2 i.succ))
  omega

/-- Any lower bound for two-key sorting adds to the reader, direct
partners and maximum outputs. -/
theorem fullWinner_reader_lower {w L : ℕ} (hL : SortFamBound 2 (w+1) L) (hw : 3 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} {g : BF (3 * (w+2))} (v : Fin (w+1) → BF (3 * (w+2)))
    (hg : ∀ s, Mask.Thru (pos k 0) g (maxLowResidual F k s)) (gm : g ∈ T)
    (ng : ¬Triv g) (dg : ¬IndepOf (pos k 0) g)
    {r : BF (3 * (w+2))} (wr : IsWire T r) (ir : IndepOf (pos k 0) r)
    (readOp : Bool → Bool → Bool) (reader : g = fun z => readOp (z (pos k 0)) (r z))
    (hv : ∀ i, IsWire T (v i)) (op : Fin (w+1) → Bool → Bool → Bool)
    (gate : ∀ i, maxLowResidual F k i = fun z => op i (g z) (v i z))
    (essential : ∀ i, ∃ c, op i false c ≠ op i true c)
    (hT : SL T) (hW : ∀ p, IsWire T (fun z => F (zero {k} z) p)) :
    L + 2 * (w+1) + 1 ≤ N T := by
  have lower := fullWinner_lower hL hF k hT hW
  have loss := fullWinner_reader_loss hw hF k v hg gm ng dg wr ir readOp reader hv op gate
    essential (fun i => hW (pos 2 i.succ))
  omega

/-- The two-key lower bound adds to all maximum outputs, the selected
direct partners and the masking reader. -/
theorem fullWinner_partial_lower {w L : ℕ} (hL : SortFamBound 2 (w+1) L) (hw : 3 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} {g : BF (3 * (w+2))} (D : Finset (Fin (w+1))) (v : Fin (w+1) → BF (3 * (w+2)))
    (hg : ∀ s, Mask.Thru (pos k 0) g (maxLowResidual F k s)) (gm : g ∈ T)
    (ng : ¬Triv g) (dg : ¬IndepOf (pos k 0) g)
    {r : BF (3 * (w+2))} (wr : IsWire T r) (ir : IndepOf (pos k 0) r)
    (readOp : Bool → Bool → Bool) (reader : g = fun z => readOp (z (pos k 0)) (r z))
    (hv : ∀ i ∈ D, IsWire T (v i)) (op : Fin (w+1) → Bool → Bool → Bool)
    (gate : ∀ i ∈ D, maxLowResidual F k i = fun z => op i (g z) (v i z))
    (essential : ∀ i ∈ D, ∃ c, op i false c ≠ op i true c)
    (hT : SL T) (hW : ∀ p, IsWire T (fun z => F (zero {k} z) p)) :
    L + (w+1) + D.card + 1 ≤ N T := by
  have lower := fullWinner_lower hL hF k hT hW
  have loss := fullWinner_partial_loss hw hF k D v hg gm ng dg wr ir readOp reader
    hv op gate essential (fun i => hW (pos 2 i.succ))
  omega

/-- Each selected coordinate separates a pair that agrees on the base
map and every other coordinate. Adding the coordinates one at a time
therefore recovers at least one class per coordinate. -/
private theorem split_pairs {α β ι : Type} [DecidableEq β] [DecidableEq ι] (S : Finset α) (D : Finset ι)
    (rank : ι → ℕ) (base : α → β) (bit : α → ι → Bool)
    (pairs : ∀ i ∈ D, ∃ a ∈ S, ∃ b ∈ S, base a = base b ∧ bit a i ≠ bit b i ∧
      ∀ j ∈ D, rank i ≤ rank j → j ≠ i → bit a j = bit b j)
    (extra : ℕ) (collision : (extra = 0 ∨ (extra = 1 ∧ ∃ a ∈ S, ∃ b ∈ S,
      a ≠ b ∧ base a = base b ∧ ∀ i ∈ D, bit a i = bit b i)) ∨
      ∃ C : Finset α, C ⊆ S ∧ C.card = extra ∧ ∃ o ∈ S, o ∉ C ∧
        ∀ a ∈ C, base a = base o ∧ ∀ i ∈ D, bit a i = bit o i) :
    (S.image base).card + D.card + extra ≤ S.card := by
  let tag := fun (J : Finset ι) (a : α) => (base a, fun i => if i ∈ J then bit a i else false)
  have cap : (S.image (tag D)).card + extra ≤ S.card := by
    rcases collision with collision | ⟨C,sub,size,o,ho,no,same⟩
    case inr =>
      have bound : (S.image (tag D)).card ≤ (S \ C).card := by
        refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := tag D))
        intro x hx
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
        by_cases h : a ∈ C
        · obtain ⟨eq,agree⟩ := same a h
          refine Finset.mem_image.mpr ⟨o,Finset.mem_sdiff.mpr ⟨ho,no⟩,Prod.ext eq.symm ?_⟩
          funext i
          by_cases hi : i ∈ D
          · simp [tag,hi,agree i hi]
          simp [tag,hi]
        exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨ha,h⟩)
      have total := Finset.card_sdiff_add_card_eq_card sub
      omega
    rcases collision with h | ⟨h,a,ha,b,hb,ne,eq,same⟩
    · rw [h,Nat.add_zero]
      exact Finset.card_image_le
    rw [h]
    apply Nat.succ_le_of_lt
    apply lt_of_le_of_ne Finset.card_image_le
    intro e
    apply ne
    apply Finset.card_image_iff.mp e ha hb
    apply Prod.ext eq
    funext i
    by_cases hi : i ∈ D
    · simp [tag,hi,same i hi]
    simp [tag,hi]
  suffices ∀ J : Finset ι, J ⊆ D → (S.image base).card + J.card ≤ (S.image (tag J)).card from
    (Nat.add_le_add_right (this D (Finset.Subset.refl _)) extra).trans cap
  intro J
  induction J using Finset.strongInductionOn with
  | _ K ihK =>
    rcases K.eq_empty_or_nonempty with h | h
    · subst K
      intro _
      have eq : (S.image (tag ∅)).image Prod.fst = S.image base := by rw [Finset.image_image]; rfl
      rw [Finset.card_empty,Nat.add_zero,← eq]
      exact Finset.card_image_le
    obtain ⟨i,mem,least⟩ := Finset.exists_min_image K rank h
    let J := K.erase i
    have hi : i ∉ J := Finset.notMem_erase _ _
    have ih := ihK J (Finset.erase_ssubset mem)
    have ins : insert i J = K := Finset.insert_erase mem
    rw [← ins]
    intro sub
    obtain ⟨a,ha,b,hb,eq,ne,same⟩ := pairs i (sub (Finset.mem_insert_self _ _))
    let forget := fun p : β × (ι → Bool) => (p.1,fun j => if j ∈ J then p.2 j else false)
    let U := S.image (tag (insert i J))
    have fe (x) : forget (tag (insert i J) x) = tag J x := by
      refine Prod.ext ?_ ?_
      · rfl
      funext j
      by_cases h : j ∈ J <;> simp [forget,tag,h]
    have image : U.image forget = S.image (tag J) := by
      unfold U
      rw [Finset.image_image]
      exact congrArg (fun f => S.image f) (funext fe)
    have lt : (U.image forget).card < U.card := by
      apply lt_of_le_of_ne Finset.card_image_le
      intro h
      have inj := Finset.card_image_iff.mp h
      have coll : forget (tag (insert i J) a) = forget (tag (insert i J) b) := by
        rw [fe,fe]
        apply Prod.ext eq
        funext j
        by_cases hj : j ∈ J
        · simp [tag,hj,same j (sub (Finset.mem_insert_of_mem hj)) (least j (Finset.mem_of_mem_erase hj)) (fun e => hi (e ▸ hj))]
        simp [tag,hj]
      have h' := inj (Finset.mem_image_of_mem _ ha) (Finset.mem_image_of_mem _ hb) coll
      exact ne (by simpa [tag] using congrFun (congrArg Prod.snd h') i)
    rw [image] at lt
    rw [Finset.card_insert_of_notMem hi,← Nat.add_assoc]
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (fun _ h => sub (Finset.mem_insert_of_mem h))) lt)

/-- Count all class mergers on top-one outside the maximum outputs.
The constant class is included once before and after restriction. -/
noncomputable def winnerMergerCount {w : ℕ}
    (F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool)
    (k : Fin 3) (T : Finset (BF (3 * (w+2)))) : ℕ :=
  let R := insert (fun _ => false) (((T.image norm).filter (fun u => ¬Triv u)) \
    Finset.univ.image (fun i => norm (maxLowResidual F k i)))
  R.card - (R.image (fun a => norm (precomp (upd (pos k 0) true) a))).card

/-- Any set of distinct non-output classes merging with the constant
class on top-one can be charged simultaneously. -/
theorem winnerMergerCount_constants {w : ℕ}
    (F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool)
    (k : Fin 3) (T C : Finset (BF (3 * (w+2))))
    (members : ∀ u ∈ C, u ∈ T ∧ ¬Triv u ∧ (∀ i, norm u ≠ norm (maxLowResidual F k i)) ∧
      ∃ b, precomp (upd (pos k 0) true) u = fun _ => b) :
    (C.image norm).card ≤ winnerMergerCount F k T := by
  let O : BF (3 * (w+2)) := fun _ => false
  let R := insert O (((T.image norm).filter (fun u => ¬Triv u)) \
    Finset.univ.image (fun i => norm (maxLowResidual F k i)))
  let project := fun a => norm (precomp (upd (pos k (0 : Fin (w+2))) true) a)
  have sub : C.image norm ⊆ R := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ht,nt,out,_⟩ := members u hu
    refine Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ ht,fun h => nt (triv_norm.mp h)⟩,?_⟩)
    intro h
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp h
    exact out i he.symm
  have keep : O ∈ R \ C.image norm := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self _ _,?_⟩
    intro h
    obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp h
    exact (members u hu).2.1 (triv_norm.mp (.inl ⟨false,eq⟩))
  have bound : (R.image project).card ≤ (R \ C.image norm).card := by
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := project))
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    by_cases h : a ∈ C.image norm
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨b,hb⟩ := (members u hu).2.2.2
      refine Finset.mem_image.mpr ⟨O,keep,?_⟩
      simp only [project,norm_cmp_norm,hb]
      cases b <;> rfl
    exact Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨ha,h⟩)
  change _ ≤ R.card - (R.image project).card
  have total := Finset.card_sdiff_add_card_eq_card sub
  omega

/-- Two distinct classes outside the maximum outputs coincide up to
complement on the entire top-one slice. Include the constant class. -/
def WinnerPair {w : ℕ}
    (F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool)
    (k : Fin 3) (T : Finset (BF (3 * (w+2)))) : Prop :=
  let R := insert (fun _ => false) (((T.image norm).filter (fun u => ¬Triv u)) \
    Finset.univ.image (fun i => norm (maxLowResidual F k i)))
  ∃ a ∈ R, ∃ b ∈ R, a ≠ b ∧
    norm (precomp (upd (pos k 0) true) a) = norm (precomp (upd (pos k 0) true) b)

theorem lastTop_reader_ne_maxLow {w : ℕ} (hw : 2 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {g : BF (3 * (w+2))} (th : ∀ l, Mask.Thru (pos k 0) g (maxLowResidual F k l))
    (l : Fin (w+1)) : norm g ≠ norm (maxLowResidual F k l) := by
  intro eq
  have : Nontrivial (Fin (w+1)) := Fin.nontrivial_iff_two_le.mpr hw
  obtain ⟨s,hs⟩ := exists_ne l
  obtain ⟨x,hx,ox⟩ := lastTop_mask_pattern hF k s (th s) (fun _ => false) true
  obtain ⟨y,hy,oy⟩ := lastTop_mask_pattern hF k s (th s) (fun _ => false) false
  have x0 := ox l hs.symm
  have y0 := oy l hs.symm
  rcases norm_eq_cases eq.symm with he | he
  · simp [he,hx] at x0
  · simp [he,hy] at y0

/-- A literal on the one slice forces the binary reader to toggle on every row. -/
theorem lastTop_reader_literal_xor {w : ℕ} (hw : 2 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {g h : BF (3 * (w+2))} {op : Bool → Bool → Bool}
    (ih : IndepOf (pos k 0) h) (ge : g = fun z => op (z (pos k 0)) (h z))
    (th : ∀ l, Mask.Thru (pos k 0) g (maxLowResidual F k l))
    {p : Fin (3 * (w+2))} {b : Bool}
    (lit : precomp (upd (pos k 0) true) g = fun z => xor b (z p)) :
    ∀ z, g z = xor (!b) (xor (z (pos k 0)) (z p)) := by
  have row (z) (c) : g (upd (pos k 0) c z) = op c (h z) := by
    simp only [ge,upd_same,ih z c]
  have one (z) : op true (h z) = xor b (z p) :=
    (row z true).symm.trans (congrFun lit z)
  have ne : op true false ≠ op true true := by
    intro eq
    have flat (a : Bool) : op true a = op true true := by cases a <;> simp [eq]
    have h0 := one (fun _ => false)
    have h1 := one (fun _ => true)
    rw [flat] at h0 h1
    exact absurd (h0.symm.trans h1) (by cases b <;> decide)
  have inj : Function.Injective (op true) := by
    intro a d e
    cases a <;> cases d <;> first | rfl | exact (ne e).elim | exact (ne e.symm).elim
  intro z
  obtain ⟨x,hx,hn⟩ := lastTop_nonmax_at_coordinate hw k p (z p)
  have same : h x = h z := inj (by rw [one,one,hx])
  have flip := lastTop_mask_transmits_of_nonmax hF k g th x hn
  rw [row,row,same,one] at flip
  simp only [ge]
  have high := one z
  cases z (pos k 0)
  · have aux (a c d : Bool) (hf : a ≠ xor c d) : a = xor (!c) (xor false d) := by
      revert hf
      cases a <;> cases c <;> cases d <;> decide
    exact aux _ _ _ flip
  · rw [high]
    cases b <;> cases z p <;> rfl

/-- A masked reader supplies the persistent pair unless its top-one
restriction is a signed input literal. -/
theorem lastTop_masked_pair_or_literal_xor {w : ℕ} (hw : 2 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (hm : Mask.Masked (pos k 0) false T)
    (hW : ∀ l, IsWire T (maxLowResidual F k l)) :
    WinnerPair F k T ∨ ∃ g ∈ T, ¬Triv g ∧ ¬IndepOf (pos k 0) g ∧
      (∀ l, Mask.Thru (pos k 0) g (maxLowResidual F k l)) ∧
      ∃ p b, (precomp (upd (pos k 0) true) g = fun z => xor b (z p)) ∧
          ∀ z, g z = xor (!b) (xor (z (pos k 0)) (z p)) := by
  let t := pos k (0 : Fin (w+2))
  let e := upd t true
  let f := maxLowResidual F k
  obtain ⟨g,hg,op,h,wh,ih,ge,ng,dg,th,_⟩ := hm
  have nt (l) : ¬Triv (f l) :=
    fun a => (maxLowResidual_zero_classes hF k).1 l (triv_cmp _ (upd_atom t false) a)
  have mem (l) : f l ∈ T := (hW l).resolve_left (fun a => nt l (atom_triv a))
  let K := Finset.univ.image (fun l => norm (f l))
  have outside : norm g ∉ K := by
    intro a
    obtain ⟨l,_,eq⟩ := Finset.mem_image.mp a
    exact lastTop_reader_ne_maxLow hw hF k (fun s => th _ (mem s) (nt s)) l eq.symm
  let R := insert (fun _ => false) (((T.image norm).filter (fun u => ¬Triv u)) \ K)
  have memR (u) (hu : u ∈ T) (nu : ¬Triv u) (out : norm u ∉ K) : norm u ∈ R :=
    Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ hu,fun a => nu (triv_norm.mp a)⟩,out⟩)
  by_cases tr : Triv (precomp e g)
  · rcases tr with ⟨b,he⟩ | lit
    · refine Or.inl ⟨norm g,memR g hg ng outside,fun _ => false,Finset.mem_insert_self _ _,
        fun h => ng (triv_norm.mp (.inl ⟨false,h⟩)),?_⟩
      rw [norm_cmp_norm,show precomp (upd (pos k 0) true) g = _ from he]
      cases b <;> rfl
    obtain ⟨p,b,hp⟩ := lit
    have through := fun l => th _ (mem l) (nt l)
    exact Or.inr ⟨g,hg,ng,dg,through,p,b,hp,lastTop_reader_literal_xor hw hF k ih ge through hp⟩
  obtain ⟨v,hv,nv,iv,ve⟩ := (Mask.kill_g true wh ih ge).resolve_left tr
  have out : norm v ∉ K := by
    intro bad
    obtain ⟨l,_,vf⟩ := Finset.mem_image.mp bad
    apply tr
    apply (triv_congr ve).mp
    apply (triv_congr (cmp_congr e vf)).mp
    rw [show precomp e (f l) = _ from maxLowResidual_one_literal hF k l]
    exact atom_triv (.inr ⟨pos k l.succ,rfl⟩)
  refine Or.inl ⟨norm v,memR v hv nv out,norm g,memR g hg ng outside,
    fun eq => dg (Mask.indepOf_congr eq iv),?_⟩
  rw [norm_cmp_norm,norm_cmp_norm]
  exact ve

theorem lastTop_masked_pair_or_literal {w : ℕ} (hw : 2 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (hm : Mask.Masked (pos k 0) false T)
    (hW : ∀ l, IsWire T (maxLowResidual F k l)) :
    WinnerPair F k T ∨ ∃ g ∈ T, ¬Triv g ∧ ¬IndepOf (pos k 0) g ∧
      (∀ l, Mask.Thru (pos k 0) g (maxLowResidual F k l)) ∧
      ∃ p b, precomp (upd (pos k 0) true) g = fun z => xor b (z p) := by
  rcases lastTop_masked_pair_or_literal_xor hw hF k hm hW with h | ⟨g,hg,ng,dg,th,p,b,lit,_⟩
  · exact Or.inl h
  exact Or.inr ⟨g,hg,ng,dg,th,p,b,lit⟩

/-- Nonconstant literal classes surviving a winner restriction. -/
noncomputable def winnerLiterals {w : ℕ} (k : Fin 3) (d : Fin (w+1) → Bool)
    (T : Finset (BF (3 * (w+2)))) : Finset (BF (3 * (w+2))) :=
  (((T.filter (fun u => ¬Triv u)).image (precomp (patternWinner k d))).image norm).filter
    (fun u => Triv u ∧ u ≠ fun _ => false)

theorem winnerLiterals_pos {w : ℕ} (k : Fin 3) (d : Fin (w+1) → Bool)
    {T : Finset (BF (3 * (w+2)))} {g : BF (3 * (w+2))} (hg : g ∈ T) (ng : ¬Triv g)
    {i : Fin 3} (hi : i ≠ k) (j : Fin (w+2)) (b : Bool)
    (lit : precomp (upd (pos k 0) true) g = fun z => xor b (z (pos i j))) :
    0 < (winnerLiterals k d T).card := by
  let e := patternWinner k d
  have eq : precomp e g = fun z => xor b (z (pos i j)) := by
    funext z
    have h := congrFun lit (e z)
    simp only [precomp,upd_eq_self (show e z (pos k 0) = true by simp [e,patternWinner])] at h
    exact h.trans (by simp [e,patternWinner,hi])
  refine Finset.card_pos.mpr ⟨norm (precomp e g),Finset.mem_filter.mpr
    ⟨Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hg,ng⟩)),
      triv_norm.mpr (.inr ⟨pos i j,b,eq⟩),?_⟩⟩
  rw [eq]
  intro h
  have h0 := congrFun h (fun _ => false)
  have h1 := congrFun h (fun _ => true)
  rcases norm_cases (fun z : Fin (3 * (w+2)) → Bool => xor b (z (pos i j))) with he | he <;>
    rw [he] at h0 h1 <;> cases b <;> simp at h0 h1

/-- Classes constant across all winner patterns supported in D. -/
def WinnerFixed {w : ℕ}
    (F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool) (k : Fin 3)
    (D : Finset (Fin (w+1))) (T : Finset (BF (3 * (w+2)))) (y : BF (3 * (w+2))) : Prop :=
  y ∈ T ∧ ¬Triv y ∧ (∀ j, norm y ≠ norm (maxLowResidual F k j)) ∧
    ∃ b, ∀ t : Fin (w+1) → Bool, (∀ i, i ∉ D → t i = false) → ∀ z, y (patternWinner k t z) = b

/-- Choose the winner bit that forces both parents, independently at
each selected non-XOR gate. -/
private theorem ordered_mixed_mergers {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3) (d : Fin (w+1) → Bool)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1))) (rank : Fin (w+1) → ℕ)
    (hW : ∀ i, IsWire T (maxLowResidual F k i))
    (idx : Fin (w+1)) (extra : ℕ) (bonus : (((extra = 0 ∨ (extra = 1 ∧ idx ∉ D ∧ d idx = false ∧
      ∃ y ∈ T, ¬Triv y ∧ (∀ j, norm y ≠ norm (maxLowResidual F k j)) ∧
        ∃ b, ∀ t : Fin (w+1) → Bool, t idx = false → ∀ z, y (patternWinner k t z) = b)) ∨ (extra = 1 ∧ WinnerPair F k T)) ∨
      ∃ more, extra = winnerMergerCount F k T + more ∧
        (more = 0 ∨ (more = 1 ∧ idx ∉ D ∧ d idx = false ∧
          ∃ y ∈ T, ¬Triv y ∧ (∀ j, norm y ≠ norm (maxLowResidual F k j)) ∧
            norm (precomp (upd (pos k 0) true) y) ≠ (fun _ => false) ∧
            ∃ b, ∀ t : Fin (w+1) → Bool, t idx = false → ∀ z, y (patternWinner k t z) = b))) ∨
      ((∀ i, i ∉ D → d i = false) ∧ ∃ C : Finset (BF (3 * (w+2))), (C.image norm).card = extra ∧
        ∀ u ∈ C, WinnerFixed F k D T u))
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ((∃ c : Bool, ∀ z, maxLowResidual F k i z = xor c (xor (a z) (b z))) ∨
       (∃ u v : Bool, ∀ z, maxLowResidual F k i z = d i ↔ a z = u ∧ b z = v))) :
    N (T.image (precomp (patternWinner k d))) + (w+1) + D.card + extra + (winnerLiterals k d T).card ≤ N T := by
  let e := patternWinner k d
  let f := maxLowResidual F k
  let A := Finset.univ.image (fun i => norm (f i))
  let S := (T.image norm).filter (fun u => ¬Triv u)
  let base := fun u => norm (precomp e u)
  have mem (u) (hu : u ∈ T) (nt : ¬Triv u) : norm u ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hu,fun h => nt (triv_norm.mp h)⟩
  have sub : A ⊆ S := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    have nt : ¬Triv (f i) := fun a =>
      (maxLowResidual_zero_classes hF k).1 i (triv_cmp _ (upd_atom (pos k 0) false) a)
    exact mem _ ((hW i).resolve_left (fun a => nt (atom_triv a))) nt
  have card : A.card = w+1 := by
    have inj : Function.Injective (fun i => norm (f i)) :=
      fun _ _ h => (maxLowResidual_zero_classes hF k).2 (cmp_congr (upd (pos k 0) false) h)
    simp [A,Finset.card_image_of_injective _ inj]
  have const (i) (z) : f i (e z) = d i := by
    have a := congrFun (maxLowResidual_one_literal hF k i) (e z)
    simp only [precomp,upd_eq_self (show e z (pos k 0) = true by simp [e,patternWinner])] at a
    exact a.trans (by simp [e,patternWinner])
  let O : BF (3 * (w+2)) := fun _ => false
  let R := insert O (S \ A)
  let B := ((T.image (precomp e)).image norm).filter (fun u => ¬Triv u)
  have bound : N (T.image (precomp e)) + 1 + (winnerLiterals k d T).card ≤ (R.image base).card := by
    have out : (fun _ => false) ∉ B := fun h =>
      (Finset.mem_filter.mp h).2 (.inl ⟨false,rfl⟩)
    change B.card + 1 + (winnerLiterals k d T).card ≤ _
    have dis : Disjoint (insert O B) (winnerLiterals k d T) := by
      apply Finset.disjoint_left.mpr
      intro u hu hl
      obtain ⟨_,tr,ne⟩ := Finset.mem_filter.mp hl
      rcases Finset.mem_insert.mp hu with he | hb
      · exact ne he
      exact (Finset.mem_filter.mp hb).2 tr
    rw [← Finset.card_insert_of_notMem out,← Finset.card_union_of_disjoint dis]
    apply Finset.card_le_card
    intro q hq
    rcases Finset.mem_union.mp hq with hq | hl
    case inr =>
      obtain ⟨h,_,ne⟩ := Finset.mem_filter.mp hl
      obtain ⟨_,hu,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨u,hm,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨hu,nu⟩ := Finset.mem_filter.mp hm
      refine Finset.mem_image.mpr ⟨norm u,Finset.mem_insert_of_mem
        (Finset.mem_sdiff.mpr ⟨mem u hu nu,?_⟩),norm_cmp_norm e u⟩
      intro bad
      obtain ⟨i,_,he⟩ := Finset.mem_image.mp bad
      apply ne
      change norm (precomp e u) = _
      rw [← cmp_congr e he,show precomp e (f i) = fun _ => d i from funext (const i)]
      cases d i <;> rfl
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact Finset.mem_image.mpr ⟨O,Finset.mem_insert_self _ _,rfl⟩
    unfold B at hq
    simp only [Finset.mem_filter,Finset.mem_image] at hq
    obtain ⟨⟨_,⟨u,hu,rfl⟩,rfl⟩,nt⟩ := hq
    have nv : ¬Triv (precomp e u) := fun h => nt (triv_norm.mpr h)
    refine Finset.mem_image.mpr ⟨norm u,Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨mem u hu
      (fun h => nv (triv_cmp e (patternWinner_atom k d) h)),?_⟩),norm_cmp_norm e u⟩
    intro h
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp h
    exact nv ((triv_congr (cmp_congr e eq)).mp (.inl ⟨d i,funext (const i)⟩))
  let z := e (fun _ => false)
  let x := fun j : Fin (w+1) => patternWinner k (fun i => xor (d i) (decide (i = j))) (fun _ => false)
  have high (i) : f i z = d i := const i _
  have low (i j) : f i (x j) = xor (d i) (decide (i = j)) := by
    have h := congrFun (maxLowResidual_one_literal hF k i) (x j)
    simp only [precomp,upd_eq_self (show x j (pos k 0) = true by simp [x,patternWinner])] at h
    exact h.trans (by simp [x,patternWinner])
  let bit := fun (u : BF (3 * (w+2))) j => xor (u z) (u (x j))
  have bn (u) (j) : bit (norm u) j = bit u j := by
    rcases norm_cases u with h | h
    · rw [h]
    simp only [bit,h]
    cases u z <;> cases u (x j) <;> rfl
  let later := fun i => D.filter (fun j => rank i ≤ rank j)
  let Q := fun i => insert O (S \ (later i).image (fun j => norm (f j)))
  have inside (i u) (hu : u ∈ T) (nt : ¬Triv u)
      (out : ∀ j ∈ D, rank i ≤ rank j → norm u ≠ norm (f j)) : norm u ∈ Q i := by
    refine Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨mem u hu nt,?_⟩)
    intro h
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp h
    obtain ⟨hd,hr⟩ := Finset.mem_filter.mp hj
    exact out j hd hr eq.symm
  have raw (i) (hi : i ∈ D) : ∃ a ∈ Q i, ∃ b ∈ Q i, base a = base b ∧
      bit a i ≠ bit b i ∧ ∀ j, j ≠ i → bit a j = bit b j := by
    obtain ⟨a,ha,b,hb,na,nb,oa,ob,gate⟩ := gates i hi
    have am : norm a ∈ Q i := inside i a ha na oa
    have bm : norm b ∈ Q i := inside i b hb nb ob
    rcases gate with ⟨c,gate⟩ | ⟨u,v,gate⟩
    · refine ⟨norm a,am,norm b,bm,?_,?_⟩
      · simp only [base,norm_cmp_norm]
        have eq : precomp e a = fun y => xor (xor c (d i)) (precomp e b y) := by
          funext y
          have h := (gate (e y)).symm.trans (const i y)
          simp only [precomp]
          revert h
          generalize a (e y) = p
          generalize b (e y) = q
          generalize d i = t
          cases t <;> cases c <;> cases p <;> cases q <;> decide
        rw [eq]
        cases xor c (d i) <;> simp [norm_not]
      have sig (j) : xor (bit (norm a) j) (bit (norm b) j) = decide (i = j) := by
        rw [bn,bn]
        have h0 := high i
        have h1 := low i j
        simp only [bit,f,gate] at h0 h1 ⊢
        rw [← h0] at h1
        revert h1
        generalize a z = p
        generalize b z = q
        generalize a (x j) = r
        generalize b (x j) = s
        generalize decide (i = j) = t
        cases t <;> cases c <;> cases p <;> cases q <;> cases r <;> cases s <;> decide
      constructor
      · intro eq
        have h := sig i
        simp [eq] at h
      intro j hj
      simpa [Ne.symm hj] using sig j
    have forced (y) (hy : f i y = d i) := (gate y).mp hy
    have pick : ∃ r : BF (3 * (w+2)), norm r ∈ Q i ∧ r (x i) ≠ r z ∧
        ∀ y, f i y = d i → r y = r z := by
      obtain ⟨az,bz⟩ := forced z (high i)
      by_cases h : a (x i) = u
      · refine ⟨b,bm,?_,fun y hy => (forced y hy).2.trans bz.symm⟩
        intro eq
        have hbad : f i (x i) = d i := (gate _).mpr ⟨h,eq.trans bz⟩
        cases hd : d i <;> simp [low,hd] at hbad
      exact ⟨a,am,fun eq => h (eq.trans az),fun y hy => (forced y hy).1.trans az.symm⟩
    obtain ⟨r,rm,ne,fix⟩ := pick
    refine ⟨norm r,rm,O,Finset.mem_insert_self _ _,?_,?_,?_⟩
    · have eq : precomp e r = fun _ => r z := funext fun y => fix _ (const i y)
      simp only [base,norm_cmp_norm,eq]
      cases h : r z <;> rfl
    · rw [bn]
      simp [bit,O,Ne.symm ne]
    intro j hj
    rw [bn]
    simp [bit,O,fix (x j) (by simp [low,Ne.symm hj])]
  -- Earlier outputs are constant on the slice and invisible to later flips.
  have repr (i u) (hu : u ∈ Q i) : ∃ r ∈ R, base r = base u ∧
      ∀ j ∈ D, rank i ≤ rank j → bit r j = bit u j := by
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact ⟨O,Finset.mem_insert_self _ _,rfl,fun _ _ _ => rfl⟩
    obtain ⟨hs,out⟩ := Finset.mem_sdiff.mp hu
    by_cases h : u ∈ A
    · obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp h
      refine ⟨O,Finset.mem_insert_self _ _,?_,?_⟩
      · have eq : precomp e (f s) = fun _ => d s := funext (const s)
        simp only [base,norm_cmp_norm,eq]
        cases d s <;> rfl
      intro j hj hr
      have ne : s ≠ j := by
        rintro rfl
        exact out (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hj,hr⟩))
      rw [bn]
      simp [bit,O,high,low,ne]
    exact ⟨u,Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hs,h⟩),rfl,fun _ _ _ => rfl⟩
  have count : (R.image base).card + D.card + extra ≤ R.card := by
    have pairs (i) (hi : i ∈ D) : ∃ a ∈ R, ∃ b ∈ R, base a = base b ∧ bit a i ≠ bit b i ∧
        ∀ j ∈ D, rank i ≤ rank j → j ≠ i → bit a j = bit b j := by
      obtain ⟨a,ha,b,hb,eq,ne,same⟩ := raw i hi
      obtain ⟨p,hp,ep,bp⟩ := repr i a ha
      obtain ⟨q,hq,eq',bq⟩ := repr i b hb
      refine ⟨p,hp,q,hq,ep.trans (eq.trans eq'.symm),?_,?_⟩
      · rwa [bp i hi le_rfl,bq i hi le_rfl]
      intro j hj hr hne
      rw [bp j hj hr,bq j hj hr,same j hne]
    rcases bonus with bonus | ⟨hd,C,sz,fix⟩
    case inr =>
      refine split_pairs R D rank base bit pairs extra (.inr ⟨C.image norm,?_,sz,O,
        Finset.mem_insert_self _ _,?_,?_⟩)
      · intro a ha
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨ht,nt,out,_⟩ := fix u hu
        refine Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨mem u ht nt,?_⟩)
        intro bad
        obtain ⟨i,_,he⟩ := Finset.mem_image.mp bad
        exact out i he.symm
      · intro bad
        obtain ⟨u,hu,he⟩ := Finset.mem_image.mp bad
        exact (fix u hu).2.1 (triv_norm.mp (.inl ⟨false,he⟩))
      intro a ha
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨_,_,_,b,dead⟩ := fix u hu
      constructor
      · have eq : precomp e u = fun _ => b := funext (dead d hd)
        simp only [base,norm_cmp_norm,eq]
        cases b <;> rfl
      intro j hj
      have hx : u (x j) = b := dead (fun i => xor (d i) (decide (i = j))) (by
        intro i hi
        have ne : i ≠ j := fun h => hi (h.symm ▸ hj)
        simp [hd i hi,ne]) _
      have hz : u z = b := dead d hd _
      rw [bn]
      simp [bit,O,hx,hz]
    rcases bonus with bonus | many
    case inr =>
      let top := upd (pos k (0 : Fin (w+2))) true
      let project := fun a => norm (precomp top a)
      have pb (u) : base (project u) = base u := by
        have fix : precomp e (precomp top u) = precomp e u := by
          funext y
          simp only [precomp,top,upd_eq_self (show e y (pos k 0) = true by simp [e,patternWinner])]
        simp only [base,project,norm_cmp_norm,fix]
      have pt (u) (j) : bit (project u) j = bit u j := by
        unfold project
        rw [bn]
        simp only [bit,precomp,top,upd_eq_self (show z (pos k 0) = true by simp [z,e,patternWinner]),
          upd_eq_self (show x j (pos k 0) = true by simp [x,patternWinner])]
      obtain ⟨more,many,bonus'⟩ := many
      have bound : ((R.image project).image base).card + D.card + more ≤ (R.image project).card := by
        refine split_pairs _ D rank base bit ?_ more (.inl ?collision)
        case collision =>
          rcases bonus' with h | ⟨h,hD,hd,y,hy,ny,out,survive,b,dead⟩
          · exact Or.inl h
          have ym : norm y ∈ R := by
            refine Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨mem y hy ny,?_⟩)
            intro a
            obtain ⟨j,_,he⟩ := Finset.mem_image.mp a
            exact out j he.symm
          refine Or.inr ⟨h,project (norm y),Finset.mem_image_of_mem _ ym,
            project O,Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _),?_,?_,?_⟩
          · unfold project
            rw [norm_cmp_norm]
            exact survive
          · rw [pb,pb]
            have eqy : precomp e y = fun _ => b := funext (dead d hd)
            simp only [base,norm_cmp_norm,eqy]
            cases b <;> rfl
          intro j hj
          have ne : idx ≠ j := fun he => hD (he.symm ▸ hj)
          have hx : y (x j) = b := dead (fun i => xor (d i) (decide (i = j))) (by simp [hd,ne]) _
          have hz : y z = b := dead d hd _
          rw [pt,pt,bn]
          simp [bit,O,hx,hz]
        intro i hi
        obtain ⟨a,ha,b,hb,eq,ne,same⟩ := pairs i hi
        refine ⟨project a,Finset.mem_image_of_mem _ ha,project b,Finset.mem_image_of_mem _ hb,
          ?_,?_,?_⟩
        · rwa [pb,pb]
        · rwa [pt,pt]
        intro j hj hr hn
        rw [pt,pt,same j hj hr hn]
      rw [Finset.image_image,show base ∘ project = base from funext pb] at bound
      change extra = R.card - (R.image project).card + more at many
      have cap : (R.image project).card ≤ R.card := Finset.card_image_le
      omega
    refine split_pairs R D rank base bit pairs extra (.inl ?_)
    rcases bonus with bonus | ⟨h,a,ha,b,hb,ne,eq⟩
    case inr =>
      refine Or.inr ⟨h,a,ha,b,hb,ne,?_,?_⟩
      · have fix (u : BF (3 * (w+2))) :
            precomp e (precomp (upd (pos k 0) true) u) = precomp e u := by
          funext y
          simp only [precomp,upd_eq_self (show e y (pos k 0) = true by simp [e,patternWinner])]
        simpa only [fix] using cmp_congr e eq
      intro j _
      have fix (u : BF (3 * (w+2))) :
          bit (precomp (upd (pos k 0) true) u) j = bit u j := by
        simp only [bit,precomp,upd_eq_self (show z (pos k 0) = true by simp [z,e,patternWinner]),
          upd_eq_self (show x j (pos k 0) = true by simp [x,patternWinner])]
      rw [← fix a,← fix b,← bn,← bn (precomp _ b),eq]
    rcases bonus with h | ⟨h,hD,hd,y,hy,ny,out,b,dead⟩
    · exact Or.inl h
    have ym : norm y ∈ R := by
      refine Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨mem y hy ny,?_⟩)
      intro a
      obtain ⟨j,_,he⟩ := Finset.mem_image.mp a
      exact out j he.symm
    refine Or.inr ⟨h,norm y,ym,O,Finset.mem_insert_self _ _,?_,?_,?_⟩
    · exact fun he => ny (triv_norm.mp (.inl ⟨false,he⟩))
    · have eqy : precomp e y = fun _ => b := funext (dead d hd)
      simp only [base,norm_cmp_norm,eqy]
      cases b <;> rfl
    intro j hj
    have ne : idx ≠ j := fun he => hD (he.symm ▸ hj)
    have hx : y (x j) = b := dead (fun i => xor (d i) (decide (i = j))) (by simp [hd,ne]) _
    have hz : y z = b := dead d hd _
    rw [bn]
    simp [bit,O,hx,hz]
  have cap : R.card ≤ (S \ A).card + 1 := Finset.card_insert_le _ _
  have total := Finset.card_sdiff_add_card_eq_card sub
  change N (T.image (precomp e)) + (w+1) + D.card + extra + (winnerLiterals k d T).card ≤ S.card
  omega

theorem patternWinner_ordered_mixed_extra_pair_literals_at {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3) (d : Fin (w+1) → Bool)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1))) (rank : Fin (w+1) → ℕ)
    (hW : ∀ i, IsWire T (maxLowResidual F k i))
    (idx : Fin (w+1)) (extra : ℕ) (bonus : (extra = 0 ∨ (extra = 1 ∧ idx ∉ D ∧ d idx = false ∧
      ∃ y ∈ T, ¬Triv y ∧ (∀ j, norm y ≠ norm (maxLowResidual F k j)) ∧
        ∃ b, ∀ t : Fin (w+1) → Bool, t idx = false → ∀ z, y (patternWinner k t z) = b)) ∨ (extra = 1 ∧ WinnerPair F k T))
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ((∃ c : Bool, ∀ z, maxLowResidual F k i z = xor c (xor (a z) (b z))) ∨
       (∃ u v : Bool, ∀ z, maxLowResidual F k i z = d i ↔ a z = u ∧ b z = v))) :
    N (T.image (precomp (patternWinner k d))) + (w+1) + D.card + extra + (winnerLiterals k d T).card ≤ N T := by
  exact ordered_mixed_mergers hF k d D rank hW idx extra (.inl (.inl bonus)) gates

theorem patternWinner_ordered_mixed_extra_pair_literals {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3) (d : Fin (w+1) → Bool)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1))) (rank : Fin (w+1) → ℕ)
    (hW : ∀ i, IsWire T (maxLowResidual F k i))
    (extra : ℕ) (bonus : (extra = 0 ∨ (extra = 1 ∧ 0 ∉ D ∧ d 0 = false ∧
      ∃ y ∈ T, ¬Triv y ∧ (∀ j, norm y ≠ norm (maxLowResidual F k j)) ∧
        ∃ b, ∀ t : Fin (w+1) → Bool, t 0 = false → ∀ z, y (patternWinner k t z) = b)) ∨ (extra = 1 ∧ WinnerPair F k T))
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ((∃ c : Bool, ∀ z, maxLowResidual F k i z = xor c (xor (a z) (b z))) ∨
       (∃ u v : Bool, ∀ z, maxLowResidual F k i z = d i ↔ a z = u ∧ b z = v))) :
    N (T.image (precomp (patternWinner k d))) + (w+1) + D.card + extra + (winnerLiterals k d T).card ≤ N T := by
  exact patternWinner_ordered_mixed_extra_pair_literals_at hF k d D rank hW 0 extra bonus gates

theorem patternWinner_ordered_mixed_extra_pair {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3) (d : Fin (w+1) → Bool)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1))) (rank : Fin (w+1) → ℕ)
    (hW : ∀ i, IsWire T (maxLowResidual F k i))
    (extra : ℕ) (bonus : (extra = 0 ∨ (extra = 1 ∧ 0 ∉ D ∧ d 0 = false ∧
      ∃ y ∈ T, ¬Triv y ∧ (∀ j, norm y ≠ norm (maxLowResidual F k j)) ∧
        ∃ b, ∀ t : Fin (w+1) → Bool, t 0 = false → ∀ z, y (patternWinner k t z) = b)) ∨ (extra = 1 ∧ WinnerPair F k T))
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ((∃ c : Bool, ∀ z, maxLowResidual F k i z = xor c (xor (a z) (b z))) ∨
       (∃ u v : Bool, ∀ z, maxLowResidual F k i z = d i ↔ a z = u ∧ b z = v))) :
    N (T.image (precomp (patternWinner k d))) + (w+1) + D.card + extra ≤ N T := by
  exact (Nat.le_add_right _ _).trans (patternWinner_ordered_mixed_extra_pair_literals hF k d D rank hW extra bonus gates)

theorem patternWinner_ordered_mixed_extra {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3) (d : Fin (w+1) → Bool)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1))) (rank : Fin (w+1) → ℕ)
    (hW : ∀ i, IsWire T (maxLowResidual F k i))
    (extra : ℕ) (bonus : extra = 0 ∨ (extra = 1 ∧ 0 ∉ D ∧ d 0 = false ∧
      ∃ y ∈ T, ¬Triv y ∧ (∀ j, norm y ≠ norm (maxLowResidual F k j)) ∧
        ∃ b, ∀ t : Fin (w+1) → Bool, t 0 = false → ∀ z, y (patternWinner k t z) = b))
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ((∃ c : Bool, ∀ z, maxLowResidual F k i z = xor c (xor (a z) (b z))) ∨
       (∃ u v : Bool, ∀ z, maxLowResidual F k i z = d i ↔ a z = u ∧ b z = v))) :
    N (T.image (precomp (patternWinner k d))) + (w+1) + D.card + extra ≤ N T := by
  exact patternWinner_ordered_mixed_extra_pair hF k d D rank hW extra (.inl bonus) gates

theorem patternWinner_ordered_mixed_loss {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3) (d : Fin (w+1) → Bool)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1))) (rank : Fin (w+1) → ℕ)
    (hW : ∀ i, IsWire T (maxLowResidual F k i))
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ((∃ c : Bool, ∀ z, maxLowResidual F k i z = xor c (xor (a z) (b z))) ∨
       (∃ u v : Bool, ∀ z, maxLowResidual F k i z = d i ↔ a z = u ∧ b z = v))) :
    N (T.image (precomp (patternWinner k d))) + (w+1) + D.card ≤ N T := by
  exact patternWinner_ordered_mixed_extra hF k d D rank hW 0 (.inl rfl) gates

theorem patternWinner_mixed_loss {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3) (d : Fin (w+1) → Bool)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1)))
    (hW : ∀ i, IsWire T (maxLowResidual F k i))
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j, norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j, norm b ≠ norm (maxLowResidual F k j)) ∧
      ((∃ c : Bool, ∀ z, maxLowResidual F k i z = xor c (xor (a z) (b z))) ∨
       (∃ u v : Bool, ∀ z, maxLowResidual F k i z = d i ↔ a z = u ∧ b z = v))) :
    N (T.image (precomp (patternWinner k d))) + (w+1) + D.card ≤ N T := by
  apply patternWinner_ordered_mixed_loss hF k d D (fun _ => 0) hW
  intro i hi
  obtain ⟨a,ha,b,hb,na,nb,oa,ob,g⟩ := gates i hi
  exact ⟨a,ha,b,hb,na,nb,fun j _ _ => oa j,fun j _ _ => ob j,g⟩

/-- Count XOR/XNOR and signed AND outputs together. The dummy constant
represents the class to which a forced AND parent collapses. -/
theorem fullWinner_mixed_loss {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1)))
    (hW : ∀ i, IsWire T (maxLowResidual F k i))
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j, norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j, norm b ≠ norm (maxLowResidual F k j)) ∧
      ((∃ c : Bool, ∀ z, maxLowResidual F k i z = xor c (xor (a z) (b z))) ∨
       (∃ u v : Bool, ∀ z, maxLowResidual F k i z = true ↔ a z = u ∧ b z = v))) :
    N (T.image (precomp (fullWinner k))) + (w+1) + D.card ≤ N T := by
  rw [← patternWinner_all]
  exact patternWinner_mixed_loss hF k _ D hW gates

/-- Specialization to XOR/XNOR only. -/
theorem fullWinner_xor_loss {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1)))
    (hW : ∀ i, IsWire T (maxLowResidual F k i))
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j, norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j, norm b ≠ norm (maxLowResidual F k j)) ∧
      ∃ c : Bool, ∀ z, maxLowResidual F k i z = xor c (xor (a z) (b z))) :
    N (T.image (precomp (fullWinner k))) + (w+1) + D.card ≤ N T := by
  apply fullWinner_mixed_loss hF k D hW
  intro i hi
  obtain ⟨a,ha,b,hb,na,nb,oa,ob,h⟩ := gates i hi
  exact ⟨a,ha,b,hb,na,nb,oa,ob,Or.inl h⟩

/-- Add the two-key bound to the losses from mixed gate types. -/
theorem fullWinner_mixed_lower {w L : ℕ} (hL : SortFamBound 2 (w+1) L)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1)))
    (hT : SL T) (hW : ∀ p, IsWire T (fun z => F (zero {k} z) p))
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j, norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j, norm b ≠ norm (maxLowResidual F k j)) ∧
      ((∃ c : Bool, ∀ z, maxLowResidual F k i z = xor c (xor (a z) (b z))) ∨
       (∃ u v : Bool, ∀ z, maxLowResidual F k i z = true ↔ a z = u ∧ b z = v))) :
    L + (w+1) + D.card ≤ N T := by
  have lo := fullWinner_lower hL hF k hT hW
  have loss := fullWinner_mixed_loss hF k D (fun i => hW (pos 2 i.succ)) gates
  omega

/-- Add the two-key bound to the losses from arbitrary XOR parent pairs. -/
theorem fullWinner_xor_lower {w L : ℕ} (hL : SortFamBound 2 (w+1) L)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1)))
    (hT : SL T) (hW : ∀ p, IsWire T (fun z => F (zero {k} z) p))
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j, norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j, norm b ≠ norm (maxLowResidual F k j)) ∧
      ∃ c : Bool, ∀ z, maxLowResidual F k i z = xor c (xor (a z) (b z))) :
    L + (w+1) + D.card ≤ N T := by
  have lo := fullWinner_lower hL hF k hT hW
  have loss := fullWinner_xor_loss hF k D (fun i => hW (pos 2 i.succ)) gates
  omega

private theorem binary_essential_cases (op : Bool → Bool → Bool)
    (left : ∃ y, op false y ≠ op true y) (right : ∃ x, op x false ≠ op x true) :
    (∃ c : Bool, ∀ x y, op x y = xor c (xor x y)) ∨
    (∃ d u v : Bool, ∀ x y, op x y = d ↔ x = u ∧ y = v) := by
  revert left right
  have tab : op = fun a c => if a then (if c then op true true else op true false)
      else (if c then op false true else op false false) := by
    funext a c
    cases a <;> cases c <;> rfl
  rw [tab]
  generalize op true true = x
  generalize op true false = y
  generalize op false true = z
  generalize op false false = t
  cases x <;> cases y <;> cases z <;> cases t <;> decide

private theorem ordered_essential_mergers {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1))) (rank : Fin (w+1) → ℕ)
    (hW : ∀ i, IsWire T (maxLowResidual F k i))
    (idx : Fin (w+1)) (extra : ℕ) (bonus : (((extra = 0 ∨ (extra = 1 ∧ idx ∉ D ∧
      ∃ y ∈ T, ¬Triv y ∧ (∀ j, norm y ≠ norm (maxLowResidual F k j)) ∧
        ∃ b, ∀ t : Fin (w+1) → Bool, t idx = false → ∀ z, y (patternWinner k t z) = b)) ∨ (extra = 1 ∧ WinnerPair F k T)) ∨
      ∃ more, extra = winnerMergerCount F k T + more ∧
        (more = 0 ∨ (more = 1 ∧ idx ∉ D ∧
          ∃ y ∈ T, ¬Triv y ∧ (∀ j, norm y ≠ norm (maxLowResidual F k j)) ∧
            norm (precomp (upd (pos k 0) true) y) ≠ (fun _ => false) ∧
            ∃ b, ∀ t : Fin (w+1) → Bool, t idx = false → ∀ z, y (patternWinner k t z) = b))) ∨
      (∃ C : Finset (BF (3 * (w+2))), (C.image norm).card = extra ∧
        ∀ u ∈ C, WinnerFixed F k D T u))
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ∃ op : Bool → Bool → Bool, (∃ y, op false y ≠ op true y) ∧
        (∃ x, op x false ≠ op x true) ∧ ∀ z, maxLowResidual F k i z = op (a z) (b z)) :
    ∃ d, N (T.image (precomp (patternWinner k d))) + (w+1) + D.card + extra + (winnerLiterals k d T).card ≤ N T := by
  have choose (i : Fin (w+1)) : ∃ d : Bool, i ∈ D → ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ((∃ c : Bool, ∀ z, maxLowResidual F k i z = xor c (xor (a z) (b z))) ∨
       (∃ u v : Bool, ∀ z, maxLowResidual F k i z = d ↔ a z = u ∧ b z = v)) := by
    by_cases hi : i ∈ D
    · obtain ⟨a,ha,b,hb,na,nb,oa,ob,op,hl,hr,h⟩ := gates i hi
      rcases binary_essential_cases op hl hr with ⟨c,hc⟩ | ⟨d,u,v,hd⟩
      · exact ⟨true,fun _ => ⟨a,ha,b,hb,na,nb,oa,ob,Or.inl ⟨c,fun z => (h z).trans (hc _ _)⟩⟩⟩
      exact ⟨d,fun _ => ⟨a,ha,b,hb,na,nb,oa,ob,Or.inr ⟨u,v,fun z => by rw [h,hd]⟩⟩⟩
    exact ⟨false,fun h => (hi h).elim⟩
  choose d hd using choose
  let t := fun i => if i ∈ D then d i else false
  refine ⟨t,ordered_mixed_mergers hF k t D rank hW idx extra ?_ ?_⟩
  · rcases bonus with bonus | fixed
    case inr => exact Or.inr ⟨fun i hi => by simp [t,hi],fixed⟩
    apply Or.inl
    rcases bonus with bonus | many
    case inr =>
      obtain ⟨more,he,hm⟩ := many
      refine Or.inr ⟨more,he,?_⟩
      rcases hm with h | ⟨h,hD,rest⟩
      · exact Or.inl h
      exact Or.inr ⟨h,hD,by simp [t,hD],rest⟩
    apply Or.inl
    rcases bonus with bonus | pair
    case inr => exact Or.inr pair
    apply Or.inl
    rcases bonus with h | ⟨h,hD,rest⟩
    · exact Or.inl h
    exact Or.inr ⟨h,hD,by simp [t,hD],rest⟩
  intro i hi
  simpa only [t,hi,ite_true] using hd i hi

theorem patternWinner_ordered_essential_extra_pair_literals_at {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1))) (rank : Fin (w+1) → ℕ)
    (hW : ∀ i, IsWire T (maxLowResidual F k i))
    (idx : Fin (w+1)) (extra : ℕ) (bonus : (extra = 0 ∨ (extra = 1 ∧ idx ∉ D ∧
      ∃ y ∈ T, ¬Triv y ∧ (∀ j, norm y ≠ norm (maxLowResidual F k j)) ∧
        ∃ b, ∀ t : Fin (w+1) → Bool, t idx = false → ∀ z, y (patternWinner k t z) = b)) ∨ (extra = 1 ∧ WinnerPair F k T))
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ∃ op : Bool → Bool → Bool, (∃ y, op false y ≠ op true y) ∧
        (∃ x, op x false ≠ op x true) ∧ ∀ z, maxLowResidual F k i z = op (a z) (b z)) :
    ∃ d, N (T.image (precomp (patternWinner k d))) + (w+1) + D.card + extra + (winnerLiterals k d T).card ≤ N T := by
  exact ordered_essential_mergers hF k D rank hW idx extra (.inl (.inl bonus)) gates

theorem patternWinner_ordered_fixed_loss {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1))) (rank : Fin (w+1) → ℕ)
    (hW : ∀ i, IsWire T (maxLowResidual F k i))
    (C : Finset (BF (3 * (w+2)))) (fixed : ∀ u ∈ C, WinnerFixed F k D T u)
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ∃ op : Bool → Bool → Bool, (∃ y, op false y ≠ op true y) ∧
        (∃ x, op x false ≠ op x true) ∧ ∀ z, maxLowResidual F k i z = op (a z) (b z)) :
    ∃ d, N (T.image (precomp (patternWinner k d))) + (w+1) + D.card + (C.image norm).card + (winnerLiterals k d T).card ≤ N T := by
  exact ordered_essential_mergers hF k D rank hW 0 _ (.inr ⟨C,rfl,fixed⟩) gates

theorem patternWinner_ordered_merger_loss {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1))) (rank : Fin (w+1) → ℕ)
    (hW : ∀ i, IsWire T (maxLowResidual F k i))
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ∃ op : Bool → Bool → Bool, (∃ y, op false y ≠ op true y) ∧
        (∃ x, op x false ≠ op x true) ∧ ∀ z, maxLowResidual F k i z = op (a z) (b z)) :
    ∃ d, N (T.image (precomp (patternWinner k d))) + (w+1) + D.card + winnerMergerCount F k T + (winnerLiterals k d T).card ≤ N T := by
  exact ordered_essential_mergers hF k D rank hW 0 _ (.inl (.inr ⟨0,rfl,.inl rfl⟩)) gates

/-- A class still nonconstant on top-one, but constant when an unselected
bit is zero, supplies a loss beyond all top-one mergers. -/
theorem patternWinner_ordered_merger_plus_one {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1))) (rank : Fin (w+1) → ℕ)
    (hW : ∀ i, IsWire T (maxLowResidual F k i))
    (idx : Fin (w+1)) (hi : idx ∉ D)
    {y : BF (3 * (w+2))} (hy : y ∈ T) (ny : ¬Triv y)
    (out : ∀ j, norm y ≠ norm (maxLowResidual F k j))
    (survive : norm (precomp (upd (pos k 0) true) y) ≠ (fun _ => false))
    (dead : ∃ b, ∀ t : Fin (w+1) → Bool, t idx = false → ∀ z, y (patternWinner k t z) = b)
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ∃ op : Bool → Bool → Bool, (∃ y, op false y ≠ op true y) ∧
        (∃ x, op x false ≠ op x true) ∧ ∀ z, maxLowResidual F k i z = op (a z) (b z)) :
    ∃ d, N (T.image (precomp (patternWinner k d))) + (w+1) + D.card + (winnerMergerCount F k T + 1) + (winnerLiterals k d T).card ≤ N T := by
  exact ordered_essential_mergers hF k D rank hW idx _
    (.inl (.inr ⟨1,rfl,.inr ⟨rfl,hi,y,hy,ny,out,survive,dead⟩⟩)) gates

/-- Reserve one class for an unselected bit. Count all other mergers
after removing that class, even if the reserved class itself dies on top-one. -/
theorem patternWinner_ordered_independent_mergers {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1))) (rank : Fin (w+1) → ℕ)
    (hW : ∀ i, IsWire T (maxLowResidual F k i))
    (idx : Fin (w+1)) (hi : idx ∉ D)
    {y : BF (3 * (w+2))} (hy : y ∈ T) (ny : ¬Triv y)
    (out : ∀ j, norm y ≠ norm (maxLowResidual F k j))
    (dead : ∃ b, ∀ t : Fin (w+1) → Bool, t idx = false → ∀ z, y (patternWinner k t z) = b)
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ∃ op : Bool → Bool → Bool, (∃ y, op false y ≠ op true y) ∧
        (∃ x, op x false ≠ op x true) ∧ ∀ z, maxLowResidual F k i z = op (a z) (b z)) :
    ∃ d, N (T.image (precomp (patternWinner k d))) + (w+1) + D.card + (winnerMergerCount F k (T.filter (fun u => norm u ≠ norm y)) + 1) + (winnerLiterals k d T).card ≤ N T := by
  let O : BF (3 * (w+2)) := fun _ => false
  let R (U : Finset (BF (3 * (w+2)))) := insert O (((U.image norm).filter (fun u => ¬Triv u)) \
    Finset.univ.image (fun i => norm (maxLowResidual F k i)))
  let U := T.filter (fun u => norm u ≠ norm y)
  let P := fun a => norm (precomp (upd (pos k (0 : Fin (w+2))) true) a)
  have ne : norm y ≠ O := fun h => ny (triv_norm.mp (.inl ⟨false,h⟩))
  have absent : norm y ∉ R U := by
    intro h
    rcases Finset.mem_insert.mp h with eq | h
    · exact ne eq
    obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1
    exact (Finset.mem_filter.mp hv).2 eq
  have eq : R T = insert (norm y) (R U) := by
    ext x
    simp only [R,Finset.mem_insert,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_image,U]
    by_cases h : x = norm y
    · subst x
      exact iff_of_true (Or.inr ⟨⟨⟨y,hy,rfl⟩,fun ht => ny (triv_norm.mp ht)⟩,
        fun ⟨i,_,he⟩ => out i he.symm⟩) (Or.inl rfl)
    grind
  have counts : (R T).card = (R U).card + 1 := by rw [eq,Finset.card_insert_of_notMem absent]
  have le : ((R U).image P).card ≤ (R U).card := Finset.card_image_le
  by_cases dies : norm (precomp (upd (pos k 0) true) y) = O
  · have mem : P (norm y) ∈ (R U).image P := by
      refine Finset.mem_image.mpr ⟨O,Finset.mem_insert_self _ _,?_⟩
      simp only [P,norm_cmp_norm,dies]
      rfl
    have same : (R T).image P = (R U).image P := by rw [eq,Finset.image_insert,Finset.insert_eq_of_mem mem]
    have he : winnerMergerCount F k U + 1 = winnerMergerCount F k T := by
      change (R U).card - ((R U).image P).card + 1 = (R T).card - ((R T).image P).card
      rw [same,counts]
      omega
    rw [show T.filter (fun u => norm u ≠ norm y) = U from rfl,he]
    exact patternWinner_ordered_merger_loss hF k D rank hW gates
  have mono : winnerMergerCount F k U ≤ winnerMergerCount F k T := by
    have cap : ((R T).image P).card ≤ ((R U).image P).card + 1 := by
      rw [eq,Finset.image_insert]
      exact Finset.card_insert_le _ _
    change (R U).card - ((R U).image P).card ≤ (R T).card - ((R T).image P).card
    omega
  obtain ⟨d,h⟩ := patternWinner_ordered_merger_plus_one hF k D rank hW idx hi hy ny out dies dead gates
  exact ⟨d,le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_right mono 1) _) _) h⟩

theorem patternWinner_ordered_essential_extra_pair_literals {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1))) (rank : Fin (w+1) → ℕ)
    (hW : ∀ i, IsWire T (maxLowResidual F k i))
    (extra : ℕ) (bonus : (extra = 0 ∨ (extra = 1 ∧ 0 ∉ D ∧
      ∃ y ∈ T, ¬Triv y ∧ (∀ j, norm y ≠ norm (maxLowResidual F k j)) ∧
        ∃ b, ∀ t : Fin (w+1) → Bool, t 0 = false → ∀ z, y (patternWinner k t z) = b)) ∨ (extra = 1 ∧ WinnerPair F k T))
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ∃ op : Bool → Bool → Bool, (∃ y, op false y ≠ op true y) ∧
        (∃ x, op x false ≠ op x true) ∧ ∀ z, maxLowResidual F k i z = op (a z) (b z)) :
    ∃ d, N (T.image (precomp (patternWinner k d))) + (w+1) + D.card + extra + (winnerLiterals k d T).card ≤ N T := by
  exact patternWinner_ordered_essential_extra_pair_literals_at hF k D rank hW 0 extra bonus gates

theorem patternWinner_ordered_essential_extra_pair {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1))) (rank : Fin (w+1) → ℕ)
    (hW : ∀ i, IsWire T (maxLowResidual F k i))
    (extra : ℕ) (bonus : (extra = 0 ∨ (extra = 1 ∧ 0 ∉ D ∧
      ∃ y ∈ T, ¬Triv y ∧ (∀ j, norm y ≠ norm (maxLowResidual F k j)) ∧
        ∃ b, ∀ t : Fin (w+1) → Bool, t 0 = false → ∀ z, y (patternWinner k t z) = b)) ∨ (extra = 1 ∧ WinnerPair F k T))
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ∃ op : Bool → Bool → Bool, (∃ y, op false y ≠ op true y) ∧
        (∃ x, op x false ≠ op x true) ∧ ∀ z, maxLowResidual F k i z = op (a z) (b z)) :
    ∃ d, N (T.image (precomp (patternWinner k d))) + (w+1) + D.card + extra ≤ N T := by
  obtain ⟨d,h⟩ := patternWinner_ordered_essential_extra_pair_literals hF k D rank hW extra bonus gates
  exact ⟨d,(Nat.le_add_right _ _).trans h⟩

theorem patternWinner_ordered_masked_loss_xor {w : ℕ} (hw : 2 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1))) (rank : Fin (w+1) → ℕ)
    (hW : ∀ i, IsWire T (maxLowResidual F k i))
    (hm : Mask.Masked (pos k 0) false T)
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ∃ op : Bool → Bool → Bool, (∃ y, op false y ≠ op true y) ∧
        (∃ x, op x false ≠ op x true) ∧ ∀ z, maxLowResidual F k i z = op (a z) (b z)) :
    (∃ d, N (T.image (precomp (patternWinner k d))) + (w+1) + D.card + 1 ≤ N T) ∨
      ∃ g ∈ T, ¬Triv g ∧ ¬IndepOf (pos k 0) g ∧
        (∀ l, Mask.Thru (pos k 0) g (maxLowResidual F k l)) ∧
        ∃ j b, (precomp (upd (pos k 0) true) g = fun z => xor b (z (pos k j))) ∧
          ∀ z, g z = xor (!b) (xor (z (pos k 0)) (z (pos k j))) := by
  rcases lastTop_masked_pair_or_literal_xor hw hF k hm hW with pair | ⟨g,hg,ng,dg,th,p,b,lit,parity⟩
  · exact Or.inl (patternWinner_ordered_essential_extra_pair hF k D rank hW 1
      (.inr ⟨rfl,pair⟩) gates)
  obtain ⟨i,j,rfl⟩ := pos_surjective p
  by_cases hi : i = k
  · subst i
    exact Or.inr ⟨g,hg,ng,dg,th,j,b,lit,parity⟩
  obtain ⟨d,h⟩ := patternWinner_ordered_essential_extra_pair_literals hF k D rank hW 0
    (.inl (.inl rfl)) gates
  have hp := winnerLiterals_pos k d hg ng hi j b lit
  exact Or.inl ⟨d,by omega⟩

theorem patternWinner_ordered_masked_loss {w : ℕ} (hw : 2 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1))) (rank : Fin (w+1) → ℕ)
    (hW : ∀ i, IsWire T (maxLowResidual F k i))
    (hm : Mask.Masked (pos k 0) false T)
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ∃ op : Bool → Bool → Bool, (∃ y, op false y ≠ op true y) ∧
        (∃ x, op x false ≠ op x true) ∧ ∀ z, maxLowResidual F k i z = op (a z) (b z)) :
    (∃ d, N (T.image (precomp (patternWinner k d))) + (w+1) + D.card + 1 ≤ N T) ∨
      ∃ g ∈ T, ¬Triv g ∧ ¬IndepOf (pos k 0) g ∧
        (∀ l, Mask.Thru (pos k 0) g (maxLowResidual F k l)) ∧
        ∃ j b, precomp (upd (pos k 0) true) g = fun z => xor b (z (pos k j)) := by
  rcases patternWinner_ordered_masked_loss_xor hw hF k D rank hW hm gates with h | ⟨g,hg,ng,dg,th,j,b,lit,_⟩
  · exact Or.inl h
  exact Or.inr ⟨g,hg,ng,dg,th,j,b,lit⟩

theorem patternWinner_ordered_masked_selected_xor {w : ℕ} (hw : 2 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1))) (rank : Fin (w+1) → ℕ)
    (hW : ∀ i, IsWire T (maxLowResidual F k i))
    (hm : Mask.Masked (pos k 0) false T)
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ∃ op : Bool → Bool → Bool, (∃ y, op false y ≠ op true y) ∧
        (∃ x, op x false ≠ op x true) ∧ ∀ z, maxLowResidual F k i z = op (a z) (b z)) :
    (∃ d, N (T.image (precomp (patternWinner k d))) + (w+1) + D.card + 1 ≤ N T) ∨
      ∃ g ∈ T, ¬Triv g ∧ ¬IndepOf (pos k 0) g ∧
        (∀ l, Mask.Thru (pos k 0) g (maxLowResidual F k l)) ∧
        ∃ j ∈ D, ∃ b, (precomp (upd (pos k 0) true) g = fun z => xor b (z (pos k j.succ))) ∧
          ∀ z, g z = xor (!b) (xor (z (pos k 0)) (z (pos k j.succ))) := by
  rcases patternWinner_ordered_masked_loss_xor hw hF k D rank hW hm gates with loss | ⟨g,hg,ng,dg,th,j,b,lit,parity⟩
  · exact Or.inl loss
  have outside := lastTop_reader_ne_maxLow hw hF k th
  cases j using Fin.cases with
  | zero =>
    have h (c : Bool) := congrFun lit (fun _ => c)
    have h0 := h false
    have e : upd (pos k (0 : Fin (w+2))) true (fun _ => false) (pos k 0) = true := by simp
    have ht := congrFun lit (upd (pos k 0) true (fun _ => false))
    simp only [precomp,upd_eq_self e,e] at ht
    simp only [precomp] at h0
    exact absurd (h0.symm.trans ht) (by cases b <;> decide)
  | succ r =>
    by_cases hr : r ∈ D
    · exact Or.inr ⟨g,hg,ng,dg,th,r,hr,b,lit,parity⟩
    have dead (t : Fin (w+1) → Bool) (ht : t r = false) (z) :
        g (patternWinner k t z) = b := by
      have h := congrFun lit (patternWinner k t z)
      simp only [precomp,upd_eq_self (show patternWinner k t z (pos k 0) = true by
        simp [patternWinner])] at h
      simpa [patternWinner,ht] using h
    obtain ⟨d,h⟩ := patternWinner_ordered_essential_extra_pair_literals_at hF k D rank hW r 1
      (.inl (.inr ⟨rfl,hr,g,hg,ng,outside,b,dead⟩)) gates
    exact Or.inl ⟨d,(Nat.le_add_right _ _).trans h⟩

theorem lastTop_constant_pair {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} {v : BF (3 * (w+2))}
    (hv : v ∈ T) (nv : ¬Triv v) {d : Bool}
    (const : precomp (upd (pos k 0) true) v = fun _ => d) : WinnerPair F k T := by
  let e := upd (pos k (0 : Fin (w+2))) true
  refine ⟨norm v,Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hv,fun a => nv (triv_norm.mp a)⟩,?_⟩),
    fun _ => false,Finset.mem_insert_self _ _,fun a => nv (triv_norm.mp (.inl ⟨false,a⟩)),?_⟩
  · intro h
    obtain ⟨r,_,hr⟩ := Finset.mem_image.mp h
    have he := cmp_congr e hr
    rw [show precomp e v = _ from const,show precomp e (maxLowResidual F k r) = _ from maxLowResidual_one_literal hF k r] at he
    rcases norm_eq_cases he with eq | eq <;>
      exact absurd ((congrFun eq (fun _ => false)).trans (congrFun eq (fun _ => true)).symm) Bool.false_ne_true
  · rw [norm_cmp_norm,show precomp (upd (pos k 0) true) v = _ from const]
    cases d <;> rfl

/-- If the exceptional reader survives without a persistent pair, every
nontrivial wire forced by one output value, outside the maximum classes,
takes both values on the opposite top-one half. -/
theorem lastTop_forced_wire_varies {w : ℕ} (hw : 2 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3) (j : Fin (w+1))
    {T : Finset (BF (3 * (w+2)))} {g v : BF (3 * (w+2))}
    (np : ¬WinnerPair F k T) (hg : g ∈ T) (ng : ¬Triv g)
    (th : ∀ l, Mask.Thru (pos k 0) g (maxLowResidual F k l))
    {b : Bool} (lit : precomp (upd (pos k 0) true) g = fun z => xor b (z (pos k j.succ)))
    (hv : v ∈ T) (nv : ¬Triv v) (out : ∀ i, norm v ≠ norm (maxLowResidual F k i))
    (d a : Bool) (forced : ∀ z, maxLowResidual F k j z = d → v z = a) (c : Bool) :
    ∃ z, z (pos k 0) = true ∧ z (pos k j.succ) = !d ∧ v z = c := by
  let e := upd (pos k (0 : Fin (w+2))) true
  have ne : norm v ≠ norm g := by
    intro eq
    have : Nontrivial (Fin (w+1)) := Fin.nontrivial_iff_two_le.mpr hw
    obtain ⟨s,hs⟩ := exists_ne j
    obtain ⟨x,hx,ox⟩ := lastTop_mask_pattern hF k s (th s) (fun _ => d) (!a)
    obtain ⟨y,hy,oy⟩ := lastTop_mask_pattern hF k s (th s) (fun _ => d) a
    rcases norm_eq_cases eq with he | he
    · have h := forced x (ox j hs.symm)
      simp [he,hx] at h
    have h := forced y (oy j hs.symm)
    simp [he,hy] at h
  by_contra bad
  let φ := fun x : Bool => if xor b x = d then a else !c
  have eq : precomp e v = fun z => φ (precomp e g z) := by
    funext z
    have hl : precomp e g z = xor b (z (pos k j.succ)) := congrFun lit z
    rw [hl]
    have cancel (x : Bool) : xor b (xor b x) = x := by cases b <;> cases x <;> rfl
    simp only [φ,cancel]
    split
    next h => exact forced (e z) ((congrFun (maxLowResidual_one_literal hF k j) z).trans h)
    next h =>
      have hh : z (pos k j.succ) = !d := by revert h; cases z (pos k j.succ) <;> cases d <;> decide
      have hp : pos k j.succ ≠ pos k 0 := by simp [pos_eq_iff]
      have hn : v (e z) ≠ c := fun hc =>
        bad ⟨e z,by simp [e],(upd_ne hp true z).trans hh,hc⟩
      change v (e z) = !c
      revert hn
      cases v (e z) <;> cases c <;> decide
  rcases comp_bool φ (precomp e g) with ⟨x,hx⟩ | he
  · exact np (lastTop_constant_pair hF k hv nv (eq.trans hx))
  apply np
  have mem (u) (hu : u ∈ T) (nu : ¬Triv u) (outside : ∀ i, norm u ≠ norm (maxLowResidual F k i)) :
      norm u ∈ ((T.image norm).filter (fun y => ¬Triv y)) \
        Finset.univ.image (fun i => norm (maxLowResidual F k i)) := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ hu,fun h => nu (triv_norm.mp h)⟩,?_⟩
    intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    exact outside i hi.symm
  refine ⟨norm v,Finset.mem_insert_of_mem (mem v hv nv out),norm g,
    Finset.mem_insert_of_mem (mem g hg ng (lastTop_reader_ne_maxLow hw hF k th)),ne,?_⟩
  change norm (precomp e (norm v)) = norm (precomp e (norm g))
  rw [norm_cmp_norm,norm_cmp_norm,eq,he]

/-- A value forced by one maximum bit cannot represent another maximum
bit, even if the other bit was computed earlier. -/
theorem maxLowResidual_forced_outside {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3) (j : Fin (w+1))
    {u : BF (3 * (w+2))} (ne : norm u ≠ norm (maxLowResidual F k j))
    {d a : Bool} (forced : ∀ z, maxLowResidual F k j z = d → u z = a) :
    ∀ i, norm u ≠ norm (maxLowResidual F k i) := by
  intro i eq
  by_cases hij : i = j
  · exact ne (hij ▸ eq)
  let x := fun c : Bool => patternWinner k (fun r => if r = j then d else c) (fun _ => false)
  have low (c) (r) : maxLowResidual F k r (x c) = if r = j then d else c := by
    have h := congrFun (maxLowResidual_one_literal hF k r) (x c)
    simp only [precomp,upd_eq_self (show x c (pos k 0) = true by simp [x,patternWinner])] at h
    exact h.trans (by simp [x,patternWinner])
  have fixed (c) := forced (x c) (by simp [low])
  have clash := (fixed false).trans (fixed true).symm
  rcases norm_eq_cases eq with h | h <;> simp [h,low,hij] at clash

/-- Both one-parent failures must occur on the nonforcing half of
the top-one slice for a signed AND decoder. -/
theorem lastTop_and_parent_patterns {w : ℕ} (hw : 2 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3) (j : Fin (w+1))
    {T : Finset (BF (3 * (w+2)))} {g u v : BF (3 * (w+2))}
    (np : ¬WinnerPair F k T) (hg : g ∈ T) (ng : ¬Triv g)
    (th : ∀ l, Mask.Thru (pos k 0) g (maxLowResidual F k l))
    {b : Bool} (lit : precomp (upd (pos k 0) true) g = fun z => xor b (z (pos k j.succ)))
    (hu : u ∈ T) (nu : ¬Triv u) (ou : ∀ i, norm u ≠ norm (maxLowResidual F k i))
    (hv : v ∈ T) (nv : ¬Triv v) (ov : ∀ i, norm v ≠ norm (maxLowResidual F k i))
    (d a c : Bool) (gate : ∀ z, maxLowResidual F k j z = d ↔ u z = a ∧ v z = c) :
    (∃ z, z (pos k 0) = true ∧ z (pos k j.succ) = !d ∧ u z = a ∧ v z = !c) ∧
    (∃ z, z (pos k 0) = true ∧ z (pos k j.succ) = !d ∧ u z = !a ∧ v z = c) := by
  have fail (z) (ht : z (pos k 0) = true) (hj : z (pos k j.succ) = !d) :
      ¬(u z = a ∧ v z = c) := by
    have h := congrFun (maxLowResidual_one_literal hF k j) z
    simp only [precomp,upd_eq_self ht,hj] at h
    rw [← gate,h]
    simp
  constructor
  · obtain ⟨z,ht,hj,ha⟩ := lastTop_forced_wire_varies hw hF k j np hg ng th lit hu nu ou
      d a (fun x h => ((gate x).mp h).1) a
    refine ⟨z,ht,hj,ha,?_⟩
    have hn : v z ≠ c := fun he => fail z ht hj ⟨ha,he⟩
    revert hn
    cases v z <;> cases c <;> decide
  obtain ⟨z,ht,hj,hc⟩ := lastTop_forced_wire_varies hw hF k j np hg ng th lit hv nv ov
    d c (fun x h => ((gate x).mp h).2) c
  refine ⟨z,ht,hj,?_,hc⟩
  have hn : u z ≠ a := fun he => fail z ht hj ⟨he,hc⟩
  revert hn
  cases u z <;> cases a <;> decide

/-- If the reader directly decodes its own low bit, the other parent
becomes constant on the top-one slice and supplies a persistent pair. -/
theorem lastTop_direct_reader_pair {w : ℕ} (hw : 2 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3) (j : Fin (w+1))
    {T : Finset (BF (3 * (w+2)))} {g v : BF (3 * (w+2))}
    (th : ∀ l, Mask.Thru (pos k 0) g (maxLowResidual F k l))
    {b : Bool} (lit : precomp (upd (pos k 0) true) g = fun z => xor b (z (pos k j.succ)))
    (hv : v ∈ T) (nv : ¬Triv v) (op : Bool → Bool → Bool)
    (essential : ∃ c, op false c ≠ op true c)
    (gate : maxLowResidual F k j = fun z => op (g z) (v z)) : WinnerPair F k T := by
  have : Nontrivial (Fin (w+1)) := Fin.nontrivial_iff_two_le.mpr hw
  obtain ⟨s,hs⟩ := exists_ne j
  obtain ⟨c,hc⟩ := lastTop_direct_xor hF k hs.symm (th s) op gate essential
  let e := upd (pos k (0 : Fin (w+2))) true
  have const : precomp e v = fun _ => xor b c := by
    funext z
    have eq := congrFun (maxLowResidual_one_literal hF k j) z
    rw [gate] at eq
    change op (g (e z)) (v (e z)) = z (pos k j.succ) at eq
    rw [hc,show g (e z) = _ from congrFun lit z] at eq
    have aux (a x y d : Bool) (h : xor a (xor (xor d x) y) = x) : y = xor d a := by
      revert h
      cases a <;> cases x <;> cases y <;> cases d <;> decide
    exact aux _ _ _ _ eq
  exact lastTop_constant_pair hF k hv nv const

theorem patternWinner_ordered_masked_indirect {w : ℕ} (hw : 2 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1))) (rank : Fin (w+1) → ℕ)
    (hW : ∀ i, IsWire T (maxLowResidual F k i))
    (hm : Mask.Masked (pos k 0) false T)
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ∃ op : Bool → Bool → Bool, (∃ y, op false y ≠ op true y) ∧
        (∃ x, op x false ≠ op x true) ∧ ∀ z, maxLowResidual F k i z = op (a z) (b z)) :
    (∃ d, N (T.image (precomp (patternWinner k d))) + (w+1) + D.card + 1 ≤ N T) ∨
      ∃ g ∈ T, ¬Triv g ∧ ¬IndepOf (pos k 0) g ∧
        (∀ l, Mask.Thru (pos k 0) g (maxLowResidual F k l)) ∧
        ∃ j ∈ D, ∃ b, (precomp (upd (pos k 0) true) g = fun z => xor b (z (pos k j.succ))) ∧
          (∀ z, g z = xor (!b) (xor (z (pos k 0)) (z (pos k j.succ)))) ∧
          ∀ v ∈ T, ¬Triv v → ∀ op : Bool → Bool → Bool, (∃ c, op false c ≠ op true c) →
            maxLowResidual F k j ≠ fun z => op (g z) (v z) := by
  rcases patternWinner_ordered_masked_selected_xor hw hF k D rank hW hm gates with
    loss | ⟨g,hg,ng,dg,th,j,hj,b,lit,parity⟩
  · exact Or.inl loss
  by_cases pair : WinnerPair F k T
  · exact Or.inl (patternWinner_ordered_essential_extra_pair hF k D rank hW 1
      (.inr ⟨rfl,pair⟩) gates)
  exact Or.inr ⟨g,hg,ng,dg,th,j,hj,b,lit,parity,fun _ hv nv op ess gate =>
    pair (lastTop_direct_reader_pair hw hF k j th lit hv nv op ess gate)⟩

/-- Two signed parity gates from the reader to its own maximum bit
force the two side wires to merge on top-one. The intermediate wire
need not be counted or even be a member of T. -/
theorem lastTop_two_parity_pair {w : ℕ} (hw : 2 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3) (j : Fin (w+1))
    {T : Finset (BF (3 * (w+2)))} {g a v : BF (3 * (w+2))}
    (th : ∀ l, Mask.Thru (pos k 0) g (maxLowResidual F k l))
    {b : Bool} (lit : precomp (upd (pos k 0) true) g = fun z => xor b (z (pos k j.succ)))
    (ha : a ∈ T) (na : ¬Triv a) (oa : ∀ i, norm a ≠ norm (maxLowResidual F k i))
    (hv : v ∈ T) (nv : ¬Triv v) (ov : ∀ i, norm v ≠ norm (maxLowResidual F k i))
    (c : Bool) (gate : ∀ z, maxLowResidual F k j z = xor c (xor (xor (g z) (a z)) (v z))) :
    WinnerPair F k T := by
  let e := upd (pos k (0 : Fin (w+2))) true
  have signed (d : Bool) (u : BF (3 * (w+2))) : norm (fun z => xor d (u z)) = norm u := by
    cases d
    · simp
    simpa using norm_not u
  have ne : norm a ≠ norm v := by
    intro h
    obtain ⟨d,hd⟩ : ∃ d : Bool, ∀ z, a z = xor d (v z) := by
      rcases norm_eq_cases h with he | he
      · exact ⟨false,by simp [he]⟩
      exact ⟨true,by simp [he]⟩
    have eq : maxLowResidual F k j = fun z => xor (xor c d) (g z) := by
      funext z
      rw [gate,hd]
      cases c <;> cases d <;> cases g z <;> cases v z <;> rfl
    exact lastTop_reader_ne_maxLow hw hF k th j (by rw [eq,signed])
  have same : precomp e a = fun z => xor (xor b c) (precomp e v z) := by
    funext z
    have h := gate (e z)
    rw [show maxLowResidual F k j (e z) = _ from congrFun (maxLowResidual_one_literal hF k j) z,
        show g (e z) = _ from congrFun lit z] at h
    have aux (x y p q r : Bool) (eq : x = xor q (xor (xor (xor p x) y) r)) :
        y = xor (xor p q) r := by
      revert eq
      cases x <;> cases y <;> cases p <;> cases q <;> cases r <;> decide
    exact aux _ _ _ _ _ h
  have mem (u) (hu : u ∈ T) (nu : ¬Triv u) (out : ∀ i, norm u ≠ norm (maxLowResidual F k i)) :
      norm u ∈ ((T.image norm).filter (fun y => ¬Triv y)) \
        Finset.univ.image (fun i => norm (maxLowResidual F k i)) := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ hu,fun h => nu (triv_norm.mp h)⟩,?_⟩
    intro h
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
    exact out i hi.symm
  refine ⟨norm a,Finset.mem_insert_of_mem (mem a ha na oa),norm v,
    Finset.mem_insert_of_mem (mem v hv nv ov),ne,?_⟩
  change norm (precomp e (norm a)) = norm (precomp e (norm v))
  rw [norm_cmp_norm,norm_cmp_norm,same,signed]

theorem patternWinner_ordered_masked_two_parity {w : ℕ} (hw : 2 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1))) (rank : Fin (w+1) → ℕ)
    (hW : ∀ i, IsWire T (maxLowResidual F k i))
    (hm : Mask.Masked (pos k 0) false T)
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ∃ op : Bool → Bool → Bool, (∃ y, op false y ≠ op true y) ∧
        (∃ x, op x false ≠ op x true) ∧ ∀ z, maxLowResidual F k i z = op (a z) (b z)) :
    (∃ d, N (T.image (precomp (patternWinner k d))) + (w+1) + D.card + 1 ≤ N T) ∨
      ∃ g ∈ T, ¬Triv g ∧ ¬IndepOf (pos k 0) g ∧
        (∀ l, Mask.Thru (pos k 0) g (maxLowResidual F k l)) ∧
        ∃ j ∈ D, ∃ b, (precomp (upd (pos k 0) true) g = fun z => xor b (z (pos k j.succ))) ∧
          (∀ z, g z = xor (!b) (xor (z (pos k 0)) (z (pos k j.succ)))) ∧
          (∀ v ∈ T, ¬Triv v → ∀ op : Bool → Bool → Bool, (∃ c, op false c ≠ op true c) →
            maxLowResidual F k j ≠ fun z => op (g z) (v z)) ∧
          ∀ a ∈ T, ¬Triv a → (∀ i, norm a ≠ norm (maxLowResidual F k i)) →
          ∀ v ∈ T, ¬Triv v → (∀ i, norm v ≠ norm (maxLowResidual F k i)) →
          ∀ c : Bool, ¬(∀ z, maxLowResidual F k j z = xor c (xor (xor (g z) (a z)) (v z))) := by
  rcases patternWinner_ordered_masked_indirect hw hF k D rank hW hm gates with
    loss | ⟨g,hg,ng,dg,th,j,hj,b,lit,parity,direct⟩
  · exact Or.inl loss
  by_cases pair : WinnerPair F k T
  · exact Or.inl (patternWinner_ordered_essential_extra_pair hF k D rank hW 1
      (.inr ⟨rfl,pair⟩) gates)
  exact Or.inr ⟨g,hg,ng,dg,th,j,hj,b,lit,parity,direct,fun _ ha na oa _ hv nv ov c gate =>
    pair (lastTop_two_parity_pair hw hF k j th lit ha na oa hv nv ov c gate)⟩

private theorem other_coordinate_or_unary {m : ℕ} (u : BF m) (p : Fin m) :
    (∃ q, q ≠ p ∧ ∃ z c, u z ≠ u (upd q c z)) ∨
    ∃ φ : Bool → Bool, ∀ z, u z = φ (z p) := by
  by_cases h : ∃ q, q ≠ p ∧ ∃ z c, u z ≠ u (upd q c z)
  · exact Or.inl h
  push Not at h
  refine Or.inr ⟨fun b => u (fun _ => b),fun z => ?_⟩
  have fix (S : Finset (Fin m)) : u z = u (fun i => if i ∈ S then z p else z i) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert q S _ ih =>
      rw [ih]
      by_cases eq : q = p
      · subst q
        congr 1
        funext i
        by_cases hi : i = p <;> simp [hi]
      refine (h q eq _ (z p)).trans ?_
      congr 1
      funext i
      by_cases hi : i = q
      · subst i; simp
      simp [hi,upd_ne hi]
  simpa using fix Finset.univ

/-- A parity decoder has an edge on top-one where both parents change
together and the decoded bit stays fixed. -/
theorem lastTop_slice_parity_shared_edge {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3) (j : Fin (w+1))
    {T : Finset (BF (3 * (w+2)))} {u v : BF (3 * (w+2))}
    (np : ¬WinnerPair F k T) (hu : u ∈ T) (nu : ¬Triv u) (hv : v ∈ T) (nv : ¬Triv v)
    (c : Bool) (gate : ∀ z, z (pos k 0) = true → maxLowResidual F k j z = xor c (xor (u z) (v z))) :
    ∃ q, q ≠ pos k (0 : Fin (w+2)) ∧ q ≠ pos k j.succ ∧ ∃ z b,
      z (pos k 0) = true ∧ u z ≠ u (upd q b z) ∧ v z ≠ v (upd q b z) := by
  let t := pos k (0 : Fin (w+2))
  let e := upd t true
  let p := pos k j.succ
  have eq (z) : z p = xor c (xor (u (e z)) (v (e z))) :=
    (congrFun (maxLowResidual_one_literal hF k j) z).symm.trans (gate (e z) (by simp [e,t]))
  rcases other_coordinate_or_unary (precomp e u) p with ⟨q,hq,z,b,ne⟩ | ⟨φ,hφ⟩
  · change u (e z) ≠ u (e (upd q b z)) at ne
    have qt : q ≠ t := by
      intro h
      subst q
      apply ne
      congr 1
      funext i
      by_cases hi : i = t
      · subst i; simp [e]
      simp [e,upd_ne hi]
    have comm : e (upd q b z) = upd q b (e z) := by
      funext i
      by_cases hi : i = q
      · subst i; simp [e,upd_ne qt]
      by_cases ht : i = t
      · subst i; simp [e,upd_ne qt.symm]
      simp [e,upd_ne hi,upd_ne ht]
    refine ⟨q,qt,hq,e z,b,by simp [e,t],by rwa [← comm],?_⟩
    rw [← comm]
    intro same
    have h := eq (upd q b z)
    rw [upd_ne hq.symm,eq z,← same] at h
    exact ne (by simpa using h)
  exfalso
  rcases comp_bool φ (fun z : Fin (3 * (w+2)) → Bool => z p) with ⟨a,ha⟩ | he
  · exact np (lastTop_constant_pair hF k hu nu ((funext hφ).trans ha))
  obtain ⟨d,hd⟩ : ∃ d : Bool, ∀ z, u (e z) = xor d (z p) := by
    rcases norm_eq_cases he with h | h
    · exact ⟨false,fun z => (hφ z).trans (by simpa using congrFun h z)⟩
    exact ⟨true,fun z => (hφ z).trans (by simpa using congrFun h z)⟩
  apply np
  apply lastTop_constant_pair hF k hv nv (d := xor c d)
  funext z
  have h := eq z
  rw [hd] at h
  change v (e z) = _
  revert h
  generalize z p = x
  generalize v (e z) = y
  cases c <;> cases d <;> cases x <;> cases y <;> decide

/-- A parity decoder has an edge on top-one where both parents change
together and the decoded bit stays fixed. -/
theorem lastTop_parity_shared_edge {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3) (j : Fin (w+1))
    {T : Finset (BF (3 * (w+2)))} {u v : BF (3 * (w+2))}
    (np : ¬WinnerPair F k T) (hu : u ∈ T) (nu : ¬Triv u) (hv : v ∈ T) (nv : ¬Triv v)
    (c : Bool) (gate : ∀ z, maxLowResidual F k j z = xor c (xor (u z) (v z))) :
    ∃ q, q ≠ pos k (0 : Fin (w+2)) ∧ q ≠ pos k j.succ ∧ ∃ z b,
      z (pos k 0) = true ∧ u z ≠ u (upd q b z) ∧ v z ≠ v (upd q b z) := by
  exact lastTop_slice_parity_shared_edge hF k j np hu nu hv nv c (fun z _ => gate z)

/-- Every essential binary decoder with nontrivial parents has a common
sensitive edge on top-one unless there is a persistent pair. An AND-type
decoder may use the decoded coordinate itself for that edge. -/
theorem lastTop_decoder_shared_edge {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3) (j : Fin (w+1))
    {T : Finset (BF (3 * (w+2)))} {u v : BF (3 * (w+2))}
    (np : ¬WinnerPair F k T) (hu : u ∈ T) (nu : ¬Triv u) (hv : v ∈ T) (nv : ¬Triv v)
    (op : Bool → Bool → Bool) (hl : ∃ y, op false y ≠ op true y)
    (hr : ∃ x, op x false ≠ op x true) (gate : ∀ z, maxLowResidual F k j z = op (u z) (v z)) :
    ∃ q, q ≠ pos k (0 : Fin (w+2)) ∧ ∃ z b,
      z (pos k 0) = true ∧ u z ≠ u (upd q b z) ∧ v z ≠ v (upd q b z) := by
  rcases binary_essential_cases op hl hr with ⟨c,hc⟩ | ⟨d,a,c,hc⟩
  · obtain ⟨q,hq,_,h⟩ := lastTop_parity_shared_edge hF k j np hu nu hv nv c
      (fun z => (gate z).trans (hc _ _))
    exact ⟨q,hq,h⟩
  have dec (z) : maxLowResidual F k j z = d ↔ u z = a ∧ v z = c := by rw [gate,hc]
  by_cases both : ∃ z, z (pos k 0) = true ∧ u z ≠ a ∧ v z ≠ c
  · obtain ⟨z,ht,ha,hv'⟩ := both
    have ne : pos k j.succ ≠ pos k 0 := by simp [pos_eq_iff]
    let y := upd (pos k j.succ) d z
    have top : y (pos k 0) = true := (upd_ne ne.symm d z).trans ht
    have low := congrFun (maxLowResidual_one_literal hF k j) y
    simp only [precomp,upd_eq_self top] at low
    obtain ⟨ua,vc⟩ := (dec y).mp (low.trans (upd_same _ _ _))
    exact ⟨pos k j.succ,ne,z,d,ht,fun h => ha (h.trans ua),fun h => hv' (h.trans vc)⟩
  have par (z) (ht : z (pos k 0) = true) :
      maxLowResidual F k j z = xor (xor d (xor a c)) (xor (u z) (v z)) := by
    have aux (x y f a' c' d' : Bool) (h : f = d' ↔ x = a' ∧ y = c')
        (hn : ¬(x ≠ a' ∧ y ≠ c')) : f = xor (xor d' (xor a' c')) (xor x y) := by
      revert h hn
      cases x <;> cases y <;> cases f <;> cases a' <;> cases c' <;> cases d' <;> decide
    exact aux _ _ _ _ _ _ (dec z) (fun h => both ⟨z,ht,h⟩)
  obtain ⟨q,hq,_,h⟩ := lastTop_slice_parity_shared_edge hF k j np hu nu hv nv _ par
  exact ⟨q,hq,h⟩

/-- A single decoder with no shared edge suffices for the extra loss.
The decoder need not be one of the ordered gate witnesses. -/
theorem patternWinner_ordered_loss_or_shared_edges {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1))) (rank : Fin (w+1) → ℕ)
    (hW : ∀ i, IsWire T (maxLowResidual F k i))
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ∃ op : Bool → Bool → Bool, (∃ y, op false y ≠ op true y) ∧
        (∃ x, op x false ≠ op x true) ∧ ∀ z, maxLowResidual F k i z = op (a z) (b z)) :
    (∃ d, N (T.image (precomp (patternWinner k d))) + (w+1) + D.card + 1 ≤ N T) ∨
    ∀ j, ∀ u ∈ T, ¬Triv u → ∀ v ∈ T, ¬Triv v → ∀ op : Bool → Bool → Bool,
      (∃ y, op false y ≠ op true y) → (∃ x, op x false ≠ op x true) →
      (∀ z, maxLowResidual F k j z = op (u z) (v z)) →
      ∃ q, q ≠ pos k (0 : Fin (w+2)) ∧ ∃ z b,
        z (pos k 0) = true ∧ u z ≠ u (upd q b z) ∧ v z ≠ v (upd q b z) := by
  by_cases pair : WinnerPair F k T
  · exact Or.inl (patternWinner_ordered_essential_extra_pair hF k D rank hW 1
      (.inr ⟨rfl,pair⟩) gates)
  exact Or.inr fun j _ hu nu _ hv nv => lastTop_decoder_shared_edge hF k j pair hu nu hv nv

theorem patternWinner_ordered_masked_decoder_edge {w : ℕ} (hw : 2 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1))) (rank : Fin (w+1) → ℕ)
    (hW : ∀ i, IsWire T (maxLowResidual F k i))
    (hm : Mask.Masked (pos k 0) false T)
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ∃ op : Bool → Bool → Bool, (∃ y, op false y ≠ op true y) ∧
        (∃ x, op x false ≠ op x true) ∧ ∀ z, maxLowResidual F k i z = op (a z) (b z)) :
    (∃ d, N (T.image (precomp (patternWinner k d))) + (w+1) + D.card + 1 ≤ N T) ∨
      ∃ g ∈ T, ¬Triv g ∧ ¬IndepOf (pos k 0) g ∧
        (∀ l, Mask.Thru (pos k 0) g (maxLowResidual F k l)) ∧
        ∃ j ∈ D, ∃ b, (precomp (upd (pos k 0) true) g = fun z => xor b (z (pos k j.succ))) ∧
          (∀ z, g z = xor (!b) (xor (z (pos k 0)) (z (pos k j.succ)))) ∧
          ∃ u ∈ T, ∃ v ∈ T, ¬Triv u ∧ ¬Triv v ∧
            ((∃ c : Bool, (∀ z, maxLowResidual F k j z = xor c (xor (u z) (v z))) ∧
               ∃ q, q ≠ pos k (0 : Fin (w+2)) ∧ q ≠ pos k j.succ ∧ ∃ z x,
                 z (pos k 0) = true ∧ u z ≠ u (upd q x z) ∧ v z ≠ v (upd q x z)) ∨
             ((∀ i, norm u ≠ norm (maxLowResidual F k i)) ∧
              (∀ i, norm v ≠ norm (maxLowResidual F k i)) ∧
              ∃ d a c : Bool, (∀ z, maxLowResidual F k j z = d ↔ u z = a ∧ v z = c) ∧
                (∃ z, z (pos k 0) = true ∧ z (pos k j.succ) = !d ∧ u z = a ∧ v z = !c) ∧
                (∃ z, z (pos k 0) = true ∧ z (pos k j.succ) = !d ∧ u z = !a ∧ v z = c))) := by
  rcases patternWinner_ordered_masked_selected_xor hw hF k D rank hW hm gates with
    loss | ⟨g,hg,ng,dg,th,j,hj,b,lit,parity⟩
  · exact Or.inl loss
  by_cases pair : WinnerPair F k T
  · exact Or.inl (patternWinner_ordered_essential_extra_pair hF k D rank hW 1
      (.inr ⟨rfl,pair⟩) gates)
  obtain ⟨u,hu,v,hv,nu,nv,ou,ov,op,hl,hr,gate⟩ := gates j hj
  refine Or.inr ⟨g,hg,ng,dg,th,j,hj,b,lit,parity,u,hu,v,hv,nu,nv,?_⟩
  rcases binary_essential_cases op hl hr with ⟨c,hc⟩ | ⟨d,a,c,hc⟩
  · have par (z) := (gate z).trans (hc _ _)
    exact Or.inl ⟨c,par,lastTop_parity_shared_edge hF k j pair hu nu hv nv c par⟩
  have dec (z) : maxLowResidual F k j z = d ↔ u z = a ∧ v z = c := by rw [gate,hc]
  have left := maxLowResidual_forced_outside hF k j (ou j hj le_rfl)
    (d := d) (a := a) (fun z h => ((dec z).mp h).1)
  have right := maxLowResidual_forced_outside hF k j (ov j hj le_rfl)
    (d := d) (a := c) (fun z h => ((dec z).mp h).2)
  exact Or.inr ⟨left,right,d,a,c,dec,lastTop_and_parent_patterns hw hF k j pair hg ng th lit
    hu nu left hv nv right d a c dec⟩

theorem patternWinner_ordered_masked_decoder {w : ℕ} (hw : 2 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1))) (rank : Fin (w+1) → ℕ)
    (hW : ∀ i, IsWire T (maxLowResidual F k i))
    (hm : Mask.Masked (pos k 0) false T)
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ∃ op : Bool → Bool → Bool, (∃ y, op false y ≠ op true y) ∧
        (∃ x, op x false ≠ op x true) ∧ ∀ z, maxLowResidual F k i z = op (a z) (b z)) :
    (∃ d, N (T.image (precomp (patternWinner k d))) + (w+1) + D.card + 1 ≤ N T) ∨
      ∃ g ∈ T, ¬Triv g ∧ ¬IndepOf (pos k 0) g ∧
        (∀ l, Mask.Thru (pos k 0) g (maxLowResidual F k l)) ∧
        ∃ j ∈ D, ∃ b, (precomp (upd (pos k 0) true) g = fun z => xor b (z (pos k j.succ))) ∧
          (∀ z, g z = xor (!b) (xor (z (pos k 0)) (z (pos k j.succ)))) ∧
          ∃ u ∈ T, ∃ v ∈ T, ¬Triv u ∧ ¬Triv v ∧
            ((∃ c : Bool, ∀ z, maxLowResidual F k j z = xor c (xor (u z) (v z))) ∨
             ((∀ i, norm u ≠ norm (maxLowResidual F k i)) ∧
              (∀ i, norm v ≠ norm (maxLowResidual F k i)) ∧
              ∃ d a c : Bool, (∀ z, maxLowResidual F k j z = d ↔ u z = a ∧ v z = c) ∧
                (∃ z, z (pos k 0) = true ∧ z (pos k j.succ) = !d ∧ u z = a ∧ v z = !c) ∧
                (∃ z, z (pos k 0) = true ∧ z (pos k j.succ) = !d ∧ u z = !a ∧ v z = c))) := by
  rcases patternWinner_ordered_masked_decoder_edge hw hF k D rank hW hm gates with
    loss | ⟨g,hg,ng,dg,th,j,hj,b,lit,parity,u,hu,v,hv,nu,nv,dec⟩
  · exact Or.inl loss
  exact Or.inr ⟨g,hg,ng,dg,th,j,hj,b,lit,parity,u,hu,v,hv,nu,nv,
    dec.imp_left (fun ⟨c,h,_⟩ => ⟨c,h⟩)⟩

theorem patternWinner_ordered_masked_selected {w : ℕ} (hw : 2 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1))) (rank : Fin (w+1) → ℕ)
    (hW : ∀ i, IsWire T (maxLowResidual F k i))
    (hm : Mask.Masked (pos k 0) false T)
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ∃ op : Bool → Bool → Bool, (∃ y, op false y ≠ op true y) ∧
        (∃ x, op x false ≠ op x true) ∧ ∀ z, maxLowResidual F k i z = op (a z) (b z)) :
    (∃ d, N (T.image (precomp (patternWinner k d))) + (w+1) + D.card + 1 ≤ N T) ∨
      ∃ g ∈ T, ¬Triv g ∧ ¬IndepOf (pos k 0) g ∧
        (∀ l, Mask.Thru (pos k 0) g (maxLowResidual F k l)) ∧
        ∃ j ∈ D, ∃ b, precomp (upd (pos k 0) true) g = fun z => xor b (z (pos k j.succ)) := by
  rcases patternWinner_ordered_masked_selected_xor hw hF k D rank hW hm gates with h | ⟨g,hg,ng,dg,th,r,hr,b,lit,_⟩
  · exact Or.inl h
  exact Or.inr ⟨g,hg,ng,dg,th,r,hr,b,lit⟩

theorem patternWinner_ordered_essential_extra {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1))) (rank : Fin (w+1) → ℕ)
    (hW : ∀ i, IsWire T (maxLowResidual F k i))
    (extra : ℕ) (bonus : extra = 0 ∨ (extra = 1 ∧ 0 ∉ D ∧
      ∃ y ∈ T, ¬Triv y ∧ (∀ j, norm y ≠ norm (maxLowResidual F k j)) ∧
        ∃ b, ∀ t : Fin (w+1) → Bool, t 0 = false → ∀ z, y (patternWinner k t z) = b))
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ∃ op : Bool → Bool → Bool, (∃ y, op false y ≠ op true y) ∧
        (∃ x, op x false ≠ op x true) ∧ ∀ z, maxLowResidual F k i z = op (a z) (b z)) :
    ∃ d, N (T.image (precomp (patternWinner k d))) + (w+1) + D.card + extra ≤ N T := by
  exact patternWinner_ordered_essential_extra_pair hF k D rank hW extra (.inl bonus) gates

theorem patternWinner_ordered_essential_loss {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1))) (rank : Fin (w+1) → ℕ)
    (hW : ∀ i, IsWire T (maxLowResidual F k i))
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ∃ op : Bool → Bool → Bool, (∃ y, op false y ≠ op true y) ∧
        (∃ x, op x false ≠ op x true) ∧ ∀ z, maxLowResidual F k i z = op (a z) (b z)) :
    ∃ d, N (T.image (precomp (patternWinner k d))) + (w+1) + D.card ≤ N T := by
  exact patternWinner_ordered_essential_extra hF k D rank hW 0 (.inl rfl) gates

/-- Every essential binary gate qualifies, regardless of polarity.
The two parents must still be nontrivial and outside the maximum outputs. -/
theorem patternWinner_ordered_essential_lower {w L : ℕ} (hL : SortFamBound 2 (w+1) L)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1))) (rank : Fin (w+1) → ℕ)
    (hT : SL T) (hW : ∀ p, IsWire T (fun z => F (zero {k} z) p))
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ∃ op : Bool → Bool → Bool, (∃ y, op false y ≠ op true y) ∧
        (∃ x, op x false ≠ op x true) ∧ ∀ z, maxLowResidual F k i z = op (a z) (b z)) :
    L + (w+1) + D.card ≤ N T := by
  obtain ⟨d,loss⟩ := patternWinner_ordered_essential_loss hF k D rank (fun i => hW (pos 2 i.succ)) gates
  have lo := patternWinner_lower hL hF k d hT hW
  omega

theorem patternWinner_essential_lower {w L : ℕ} (hL : SortFamBound 2 (w+1) L)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1)))
    (hT : SL T) (hW : ∀ p, IsWire T (fun z => F (zero {k} z) p))
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j, norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j, norm b ≠ norm (maxLowResidual F k j)) ∧
      ∃ op : Bool → Bool → Bool, (∃ y, op false y ≠ op true y) ∧
        (∃ x, op x false ≠ op x true) ∧ ∀ z, maxLowResidual F k i z = op (a z) (b z)) :
    L + (w+1) + D.card ≤ N T := by
  apply patternWinner_ordered_essential_lower hL hF k D (fun _ => 0) hT hW
  intro i hi
  obtain ⟨a,ha,b,hb,na,nb,oa,ob,g⟩ := gates i hi
  exact ⟨a,ha,b,hb,na,nb,fun j _ _ => oa j,fun j _ _ => ob j,g⟩

/-- Rank a class by its first appearance in a straight-line construction. -/
theorem sl_class_order {n : ℕ} {T : Finset (BF n)} (hT : SL T) :
    ∃ (M : ℕ) (r : BF n → ℕ), ∀ f, norm f ∈ T.image norm → ¬Triv f →
      r (norm f) < M ∧ ∃ a b, IsWire T a ∧ IsWire T b ∧
        (¬Triv a → r (norm a) < r (norm f)) ∧ (¬Triv b → r (norm b) < r (norm f)) ∧
        ∃ op : Bool → Bool → Bool, ∀ z, f z = op (a z) (b z) := by
  induction hT with
  | empty => exact ⟨0,fun _ => 0,fun _ h => by simp at h⟩
  | @step S op u v _ hu hv ih =>
    obtain ⟨M,r,ih⟩ := ih
    let g := fun z => op (u z) (v z)
    let R := fun x => if x ∈ S.image norm then r x else M
    have liftW (a) (h : IsWire S a) : IsWire (insert g S) a :=
      h.imp_right (fun ha => Finset.mem_insert_of_mem ha)
    have old (a) (h : IsWire S a) (nt : ¬Triv a) : R (norm a) = r (norm a) ∧ R (norm a) < M := by
      have mem := Finset.mem_image_of_mem norm (h.resolve_left (fun x => nt (atom_triv x)))
      simp only [R,ite_eq_left mem]
      exact ⟨trivial,(ih a mem nt).1⟩
    refine ⟨M+1,R,?_⟩
    intro f hf nt
    by_cases h : norm f ∈ S.image norm
    · obtain ⟨lt,a,b,ha,hb,la,lb,p,hp⟩ := ih f h nt
      have e : R (norm f) = r (norm f) := ite_eq_left h
      rw [e]
      exact ⟨Nat.lt_succ_of_lt lt,a,b,liftW a ha,liftW b hb,
        fun x => (old a ha x).1.symm ▸ la x,fun x => (old b hb x).1.symm ▸ lb x,p,hp⟩
    have e : R (norm f) = M := ite_eq_right h
    rw [e]
    refine ⟨Nat.lt_succ_self _,u,v,liftW _ hu,liftW _ hv,fun x => (old u hu x).2,
      fun x => (old v hv x).2,?_⟩
    rw [Finset.image_insert] at hf
    rcases norm_eq_cases ((Finset.mem_insert.mp hf).resolve_right h) with rfl | rfl
    · exact ⟨op,fun _ => rfl⟩
    exact ⟨fun a b => !op a b,fun _ => rfl⟩

private theorem forced_order {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1)))
    (hT : SL T) (hW : ∀ p, IsWire T (fun z => F (zero {k} z) p))
    (forced : ∀ i ∈ D, ∀ a b, IsWire T a → IsWire T b →
      norm a ≠ norm (maxLowResidual F k i) → norm b ≠ norm (maxLowResidual F k i) →
      ∀ op : Bool → Bool → Bool,
      (∀ z, maxLowResidual F k i z = op (a z) (b z)) → ¬Triv a ∧ ¬Triv b) :
    ∃ rank : Fin (w+1) → ℕ, ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ∃ op : Bool → Bool → Bool, (∃ y, op false y ≠ op true y) ∧
        (∃ x, op x false ≠ op x true) ∧
        ∀ z, maxLowResidual F k i z = op (a z) (b z) := by
  let f := maxLowResidual F k
  obtain ⟨_,r,order⟩ := sl_class_order hT
  refine ⟨fun i => r (norm (f i)),?_⟩
  intro i hi
  have nt : ¬Triv (f i) := fun a =>
    (maxLowResidual_zero_classes hF k).1 i (triv_cmp _ (upd_atom (pos k 0) false) a)
  have wire : IsWire T (f i) := hW (pos 2 i.succ)
  have mem := wire.resolve_left (fun a => nt (atom_triv a))
  obtain ⟨_,a,b,ha,hb,la,lb,op,h⟩ := order _ (Finset.mem_image_of_mem norm mem) nt
  have diff (u) (lt : ¬Triv u → r (norm u) < r (norm (f i))) : norm u ≠ norm (f i) := by
    intro eq
    have nu : ¬Triv u := fun t => nt ((triv_congr eq).mp t)
    exact (ne_of_lt (lt nu)) (congrArg r eq)
  obtain ⟨na,nb⟩ := forced i hi a b ha hb (diff _ la) (diff _ lb) op h
  have noUnary (u) (lt : r (norm u) < r (norm (f i))) (p : Bool → Bool)
      (eq : ∀ z, f i z = p (u z)) : False := by
    rcases comp_bool p u with c | c
    · exact nt (.inl ((funext eq).symm ▸ c))
    exact (ne_of_lt lt) (congrArg r ((congrArg norm (funext eq)).trans c).symm)
  refine ⟨a,ha.resolve_left (fun x => na (atom_triv x)),b,hb.resolve_left (fun x => nb (atom_triv x)),
    na,nb,fun j _ le eq => (not_lt_of_ge le) (eq ▸ la na : r (norm (f j)) < r (norm (f i))),
    fun j _ le eq => (not_lt_of_ge le) (eq ▸ lb nb : r (norm (f j)) < r (norm (f i))),op,?_,?_,h⟩
  · by_contra! hyp
    apply noUnary b (lb nb) (op false)
    intro z
    rw [h]
    cases a z <;> simp [hyp]
  by_contra! hyp
  apply noUnary a (la na) (fun x => op x false)
  intro z
  rw [h]
  cases b z <;> simp [hyp]

/-- Count outputs for which every binary realization from other classes
uses two nontrivial parents. No gate order is required from the caller. -/
theorem patternWinner_forced_lower {w L : ℕ} (hL : SortFamBound 2 (w+1) L)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1)))
    (hT : SL T) (hW : ∀ p, IsWire T (fun z => F (zero {k} z) p))
    (forced : ∀ i ∈ D, ∀ a b, IsWire T a → IsWire T b →
      norm a ≠ norm (maxLowResidual F k i) → norm b ≠ norm (maxLowResidual F k i) →
      ∀ op : Bool → Bool → Bool,
      (∀ z, maxLowResidual F k i z = op (a z) (b z)) → ¬Triv a ∧ ¬Triv b) :
    L + (w+1) + D.card ≤ N T := by
  obtain ⟨rank,gates⟩ := forced_order hF k D hT hW forced
  exact patternWinner_ordered_essential_lower hL hF k D rank hT hW gates

/-- Exceptional leading output represented by a signed OR with
a different wire class. -/
def LeadingOr {w : ℕ}
    (F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool) (k : Fin 3)
    (T : Finset (BF (3 * (w+2)))) : Prop :=
  ∃ y ∈ T, ¬Triv y ∧ norm y ≠ norm (maxLowResidual F k 0) ∧
    ∃ b : Bool, ∀ z, maxLowResidual F k 0 z =
      (z (pos k (Fin.succ (0 : Fin (w+1)))) || xor b (y z))

/-- The exceptional partner is outside all maximum classes and constant
on every winner pattern with leading low bit zero. -/
theorem LeadingOr.partner {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    {k : Fin 3} {T : Finset (BF (3 * (w+2)))}
    (h : LeadingOr F k T) (hF : IsSort (n := 3) (w := w+2) F) :
    ∃ y ∈ T, ¬Triv y ∧ (∀ j, norm y ≠ norm (maxLowResidual F k j)) ∧
      ∃ b, ∀ d : Fin (w+1) → Bool, d 0 = false → ∀ z, y (patternWinner k d z) = b := by
  obtain ⟨y,hy,nt,ne,b,gate⟩ := h
  have fixed (d : Fin (w+1) → Bool) (z) (i) :
      maxLowResidual F k i (patternWinner k d z) = d i := by
    have a := congrFun (maxLowResidual_one_literal hF k i) (patternWinner k d z)
    simp only [precomp,upd_eq_self (show patternWinner k d z (pos k 0) = true by simp [patternWinner])] at a
    exact a.trans (by simp [patternWinner])
  have dead (d : Fin (w+1) → Bool) (hd : d 0 = false) (z) : y (patternWinner k d z) = b := by
    have eq := (gate (patternWinner k d z)).symm.trans ((fixed d z 0).trans hd)
    have hp (i : Fin (w+1)) : patternWinner k d z (pos k i.succ) = d i := by simp [patternWinner]
    rw [hp,hd,Bool.false_or] at eq
    cases b <;> simpa using eq
  refine ⟨y,hy,nt,?_,b,dead⟩
  intro j eq
  by_cases hj : j = 0
  · exact ne (hj ▸ eq)
  let d := fun i => decide (i = j)
  let z : Fin (3 * (w+2)) → Bool := fun _ => false
  have same := (dead d (by simp [d,Ne.symm hj]) z).trans (dead (fun _ => false) rfl z).symm
  rcases norm_eq_cases eq with e | e <;> rw [e] at same <;> simp [fixed,d] at same

theorem patternWinner_ordered_leading_mergers {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1))) (rank : Fin (w+1) → ℕ)
    (hW : ∀ i, IsWire T (maxLowResidual F k i))
    (hi : 0 ∉ D) (lead : LeadingOr F k T)
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ∃ op : Bool → Bool → Bool, (∃ y, op false y ≠ op true y) ∧
        (∃ x, op x false ≠ op x true) ∧ ∀ z, maxLowResidual F k i z = op (a z) (b z)) :
    ∃ y ∈ T, ¬Triv y ∧ (∀ j, norm y ≠ norm (maxLowResidual F k j)) ∧
      ∃ d, N (T.image (precomp (patternWinner k d))) + (w+1) + D.card + (winnerMergerCount F k (T.filter (fun u => norm u ≠ norm y)) + 1) + (winnerLiterals k d T).card ≤ N T := by
  obtain ⟨y,hy,ny,out,dead⟩ := lead.partner hF
  exact ⟨y,hy,ny,out,patternWinner_ordered_independent_mergers hF k D rank hW 0 hi hy ny out dead gates⟩

theorem WinnerPair.positive {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    {k : Fin 3} {T : Finset (BF (3 * (w+2)))} (h : WinnerPair F k T) :
    0 < winnerMergerCount F k T := by
  obtain ⟨a,ha,b,hb,ne,eq⟩ := h
  unfold winnerMergerCount
  apply Nat.sub_pos_of_lt
  apply lt_of_le_of_ne Finset.card_image_le
  intro same
  exact ne (Finset.card_image_iff.mp same ha hb eq)

/-- Removing the leading OR partner preserves masking. It depends on the
top, unlike the reader's partner, and cannot itself be the reader. -/
theorem LeadingOr.masked_filter {w : ℕ} (hw : 2 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (hW : ∀ i, IsWire T (maxLowResidual F k i))
    (hm : Mask.Masked (pos k 0) false T) (lead : LeadingOr F k T) :
    ∃ y ∈ T, ¬Triv y ∧ (∀ j, norm y ≠ norm (maxLowResidual F k j)) ∧
      (∃ b, ∀ d : Fin (w+1) → Bool, d 0 = false → ∀ z, y (patternWinner k d z) = b) ∧
      Mask.Masked (pos k 0) false (T.filter (fun u => norm u ≠ norm y)) := by
  obtain ⟨y,hy,ny,ne,b,gate⟩ := lead
  have single : LeadingOr F k {y} := ⟨y,by simp,ny,ne,b,gate⟩
  obtain ⟨v,hv,_,out,dead⟩ := single.partner hF
  have hve := Finset.mem_singleton.mp hv
  subst v
  let t := pos k (0 : Fin (w+2))
  let f := maxLowResidual F k
  have dep : ¬IndepOf t y := by
    intro ind
    have same : precomp (upd t false) (f 0) = precomp (upd t true) (f 0) := by
      funext z
      have hp : pos k (Fin.succ (0 : Fin (w+1))) ≠ t := by simp [t,pos_eq_iff]
      simp only [precomp,f,gate,upd_ne hp,ind z false,ind z true]
    apply (maxLowResidual_zero_classes hF k).1 0
    change Triv (precomp (upd t false) (f 0))
    rw [same,show precomp (upd t true) (f 0) = _ from maxLowResidual_one_literal hF k 0]
    exact atom_triv (.inr ⟨_,rfl⟩)
  obtain ⟨g,hg,op,h,wh,ih,ge,ng,dg,th,tail⟩ := hm
  have gy : norm g ≠ norm y := by
    intro eq
    have : Nontrivial (Fin (w+1)) := Fin.nontrivial_iff_two_le.mpr hw
    obtain ⟨s,hs⟩ := exists_ne (0 : Fin (w+1))
    have nt : ¬Triv (f s) := fun a =>
      (maxLowResidual_zero_classes hF k).1 s (triv_cmp _ (upd_atom t false) a)
    have tr := th _ ((hW s).resolve_left (fun a => nt (atom_triv a))) nt
    have fixed (c : Bool) : ∃ z, g z = c ∧ y z = b := by
      obtain ⟨z,hz,ho⟩ := lastTop_mask_pattern hF k s tr (fun _ => false) c
      have e := ho 0 hs.symm
      rw [gate] at e
      exact ⟨z,hz,by cases b <;> cases hh : y z <;> simp [hh] at e ⊢⟩
    obtain ⟨x,hx,px⟩ := fixed false
    obtain ⟨z,hz,pz⟩ := fixed true
    rcases norm_eq_cases eq with he | he <;> simp only [he,px,pz] at hx hz <;> exact Bool.false_ne_true (hx.symm.trans hz)
  refine ⟨y,hy,ny,out,dead,g,Finset.mem_filter.mpr ⟨hg,gy⟩,op,h,?_,ih,ge,ng,dg,?_,?_⟩
  · exact wh.imp_right fun hh => Finset.mem_filter.mpr ⟨hh,fun eq => dep (Mask.indepOf_congr eq ih)⟩
  · exact fun u hu => th u (Finset.mem_filter.mp hu).1
  exact tail.imp_left fun h u hu => h u (Finset.mem_filter.mp hu).1

theorem patternWinner_ordered_leading_masked_selected {w : ℕ} (hw : 2 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1))) (rank : Fin (w+1) → ℕ)
    (hW : ∀ i, IsWire T (maxLowResidual F k i))
    (hi : 0 ∉ D) (lead : LeadingOr F k T)
    (hm : Mask.Masked (pos k 0) false T)
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ∃ op : Bool → Bool → Bool, (∃ y, op false y ≠ op true y) ∧
        (∃ x, op x false ≠ op x true) ∧ ∀ z, maxLowResidual F k i z = op (a z) (b z)) :
    (∃ d, N (T.image (precomp (patternWinner k d))) + (w+1) + D.card + 2 ≤ N T) ∨
      ∃ g ∈ T, ¬Triv g ∧ (∀ l, Mask.Thru (pos k 0) g (maxLowResidual F k l)) ∧
        ∃ j ∈ D, ∃ b : Bool, ∀ z, g z = xor (!b) (xor (z (pos k 0)) (z (pos k j.succ))) := by
  obtain ⟨y,hy,ny,out,dead,mask⟩ := LeadingOr.masked_filter hw hF k hW hm lead
  let U := T.filter (fun u => norm u ≠ norm y)
  have wires (i) : IsWire U (maxLowResidual F k i) :=
    (hW i).imp_right fun h => Finset.mem_filter.mpr ⟨h,(out i).symm⟩
  obtain ⟨d,h⟩ := patternWinner_ordered_independent_mergers hF k D rank hW 0 hi hy ny out dead gates
  rcases lastTop_masked_pair_or_literal_xor hw hF k mask wires with pair | ⟨g,hg,ng,_,th,p,b,_,par⟩
  · have pos := pair.positive
    exact Or.inl ⟨d,by omega⟩
  have gt := (Finset.mem_filter.mp hg).1
  obtain ⟨i,j,rfl⟩ := pos_surjective p
  by_cases hk : i = k
  · subst i
    cases j using Fin.cases with
    | zero =>
      apply False.elim
      apply ng
      exact .inl ⟨!b,funext fun z => by rw [par]; cases b <;> cases z (pos k 0) <;> rfl⟩
    | succ j =>
      by_cases hj : j ∈ D
      · exact Or.inr ⟨g,gt,ng,th,j,hj,b,par⟩
      have fy : WinnerFixed F k D T y := by
        obtain ⟨a,ha⟩ := dead
        exact ⟨hy,ny,out,a,fun t ht => ha t (ht 0 hi)⟩
      have fg : WinnerFixed F k D T g := by
        refine ⟨gt,ng,lastTop_reader_ne_maxLow hw hF k th,b,?_⟩
        intro t ht z
        rw [par]
        cases b <;> simp [patternWinner,ht j hj]
      have distinct : norm g ≠ norm y := (Finset.mem_filter.mp hg).2
      have card : (({g,y} : Finset _).image norm).card = 2 := by simp [distinct]
      obtain ⟨t,loss⟩ := patternWinner_ordered_fixed_loss hF k D rank hW {g,y} (by
        intro u hu
        simp only [Finset.mem_insert,Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact fg
        · exact fy) gates
      rw [card] at loss
      exact Or.inl ⟨t,(Nat.le_add_right _ _).trans loss⟩
  have hp := winnerLiterals_pos k d gt ng hk j b (by
    funext z
    have ne : pos i j ≠ pos k 0 := by simp [pos_eq_iff,hk]
    simp only [precomp,par,upd_same,upd_ne ne]
    cases b <;> cases z (pos i j) <;> rfl)
  exact Or.inl ⟨d,by omega⟩

theorem patternWinner_ordered_leading_masked {w : ℕ} (hw : 2 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1))) (rank : Fin (w+1) → ℕ)
    (hW : ∀ i, IsWire T (maxLowResidual F k i))
    (hi : 0 ∉ D) (lead : LeadingOr F k T)
    (hm : Mask.Masked (pos k 0) false T)
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ∃ op : Bool → Bool → Bool, (∃ y, op false y ≠ op true y) ∧
        (∃ x, op x false ≠ op x true) ∧ ∀ z, maxLowResidual F k i z = op (a z) (b z)) :
    (∃ d, N (T.image (precomp (patternWinner k d))) + (w+1) + D.card + 2 ≤ N T) ∨
      ∃ g ∈ T, ¬Triv g ∧ (∀ l, Mask.Thru (pos k 0) g (maxLowResidual F k l)) ∧
        ∃ j : Fin (w+1), ∃ b : Bool, ∀ z, g z = xor (!b) (xor (z (pos k 0)) (z (pos k j.succ))) := by
  rcases patternWinner_ordered_leading_masked_selected hw hF k D rank hW hi lead hm gates with
    loss | ⟨g,hg,ng,th,j,_,b,par⟩
  · exact Or.inl loss
  exact Or.inr ⟨g,hg,ng,th,j,b,par⟩

/-- On either fiber of a different maximum output, a chain parent
takes both values. Use one key away from the root projection. -/
theorem maxLowResidual_chain_varies {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    (P : Finset (Fin (w+1))) (depth : Fin (w+1) → ℕ)
    (u : Fin (w+1) → BF (3 * (w+2))) (c : Fin (w+1) → Bool)
    (v : Fin (w+1) → BF (3 * (w+2)))
    (link : ∀ i ∈ P, (∃ p, v i = fun z => z p) ∨
      ∃ j ∈ P, depth j < depth i ∧ v i = u j)
    (g : ∀ i ∈ P, ∀ z, u i z = xor (xor (c i) (maxLowResidual F k i z)) (v i z))
    (j) (hj : j ∈ P) (i) (ne : i ≠ j) (d : Bool) :
    ∃ x y, maxLowResidual F k i x = d ∧ maxLowResidual F k i y = d ∧ u j x ≠ u j y := by
  let f := maxLowResidual F k
  have root (l) (hl : l ∈ P) : ∃ p, ∀ x y, x p = y p →
      (∀ t, depth t < depth l → f t x = f t y) → v l x = v l y := by
    induction l using (measure depth).wf.induction with
    | h l ih =>
      rcases link l hl with ⟨p,hp⟩ | ⟨s,hs,lt,eq⟩
      · exact ⟨p,fun x y e _ => by simp [hp,e]⟩
      obtain ⟨p,hp⟩ := ih s lt hs
      refine ⟨p,?_⟩
      intro x y e he
      rw [eq,g s hs,g s hs,show maxLowResidual F k s x = _ from he s lt,
        hp x y e (fun t ht => he t (ht.trans lt))]
  obtain ⟨p,hp⟩ := root j hj
  obtain ⟨b,r,rfl⟩ := pos_surjective p
  obtain ⟨a,ha⟩ := exists_ne b
  let x := fun (s : Bool) (q : Fin (3 * (w+2))) =>
    (d && decide (q = pos a i.succ)) || (s && decide (q = pos a j.succ))
  have eval (s l) : f l (x s) = x s (pos a l.succ) := by
    have ht (m : Fin 3) : x s (pos m 0) = false := by
      simp [x,pos_eq_iff,(Fin.succ_ne_zero i).symm,(Fin.succ_ne_zero j).symm]
    have hz : zero ({k} : Finset (Fin 3)) (x s) = x s := by
      funext q
      obtain ⟨m,t,rfl⟩ := pos_surjective q
      by_cases h : t = 0
      · subst t
        simp [ht]
      simp [h]
    change F (zero {k} (x s)) (pos 2 l.succ) = _
    rw [hz]
    by_cases h : x s (pos a l.succ) = true
    · have hm (m : Fin 3) (hm : m ≠ a) : val (key (x s) m) < val (key (x s) a) := by
        rw [val_eq_zero (b := key (x s) m) (fun t => by simp [key,x,pos_eq_iff,hm])]
        exact val_pos (j := l.succ) h
      exact congrFun (hF.last_of_max hm 2 (by decide)) l.succ
    obtain ⟨π,hπ⟩ := (hF (x s)).1
    have e := congrFun (hπ 2) l.succ
    change F (x s) (pos 2 l.succ) = x s (pos (π 2) l.succ) at e
    rw [e]
    by_cases he : π 2 = a
    · rw [he]
    simp [show x s (pos a l.succ) = false by simp [h]]
    simp [x,pos_eq_iff,he]
  have same : v j (x false) = v j (x true) := by
    apply hp
    · simp [x,pos_eq_iff,Ne.symm ha]
    intro t lt
    have nt : t ≠ j := fun e => lt.ne (congrArg depth e)
    rw [eval,eval]
    simp [x,pos_eq_iff,nt]
  have ei (s) : f i (x s) = d := by rw [eval]; simp [x,pos_eq_iff,ne]
  have ej (s) : f j (x s) = s := by rw [eval]; simp [x,pos_eq_iff,Ne.symm ne]
  refine ⟨x false,x true,ei _,ei _,?_⟩
  rw [g j hj,g j hj,same,show maxLowResidual F k j (x false) = _ from ej false,
    show maxLowResidual F k j (x true) = _ from ej true]
  cases c j <;> cases v j (x true) <;> decide

private theorem patternWinner_chain_filter {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))}
    (hW : ∀ i, IsWire T (maxLowResidual F k i))
    (P : Finset (Fin (w+1))) (depth : Fin (w+1) → ℕ)
    (u : Fin (w+1) → BF (3 * (w+2))) (c : Fin (w+1) → Bool)
    (hu : ∀ i ∈ P, IsWire T (u i))
    (v : Fin (w+1) → BF (3 * (w+2)))
    (link : ∀ i ∈ P, (∃ p, v i = fun z => z p) ∨
      ∃ j ∈ P, depth j < depth i ∧ v i = u j)
    (g : ∀ i ∈ P, ∀ z, u i z = xor (xor (c i) (maxLowResidual F k i z)) (v i z))
    : let U := T.filter (fun y => norm y ∉ P.image (fun i => norm (u i)))
      (∀ i, IsWire U (maxLowResidual F k i)) ∧
      (∀ y ∈ T, (∀ j ∈ P, norm y ≠ norm (u j)) → y ∈ U) ∧
      N U + P.card ≤ N T ∧
      ∀ d, N (T.image (precomp (patternWinner k d))) ≤ N (U.image (precomp (patternWinner k d))) := by
  let B := P.image (fun i => norm (u i))
  let U := T.filter (fun v => norm v ∉ B)
  have fixed (d : Fin (w+1) → Bool) (i) :
      ∃ b, ∀ z, maxLowResidual F k i (patternWinner k d z) = b := by
    refine ⟨d i,?_⟩
    intro z
    have a := congrFun (maxLowResidual_one_literal hF k i) (patternWinner k d z)
    simp only [precomp,upd_eq_self (show patternWinner k d z (pos k 0) = true by simp [patternWinner])] at a
    exact a.trans (by simp [patternWinner])
  have classes (d) := maxLowResidual_chain_classes hF k P depth u c v link g
    (patternWinner k d) (patternWinner_atom k d) (fixed d)
  obtain ⟨par,cb,_⟩ := classes (fun _ => false)
  have keep (v) (hv : v ∈ T) (out : ∀ j ∈ P, norm v ≠ norm (u j)) : v ∈ U := by
    refine Finset.mem_filter.mpr ⟨hv,?_⟩
    intro h
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp h
    exact out j hj eq.symm
  have wires (i) : IsWire U (maxLowResidual F k i) :=
    (hW i).imp_right
      (fun h => keep _ h (fun j hj => Ne.symm ((par j hj).2 i)))
  have cap : N U + P.card ≤ N T := by
    change B.card = P.card at cb
    let A := (U.image norm).filter (fun x => ¬Triv x)
    have dis : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro x hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hx).1
      exact (Finset.mem_filter.mp hv).2
    change A.card + _ ≤ _
    rw [← cb,← Finset.card_union_of_disjoint dis]
    apply Finset.card_le_card
    intro x hx
    rcases Finset.mem_union.mp hx with a | b
    · obtain ⟨ha,nt⟩ := Finset.mem_filter.mp a
      exact Finset.mem_filter.mpr ⟨Finset.image_mono norm (show U ⊆ T from Finset.filter_subset _ T) ha,nt⟩
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp b
    have nt := (par i hi).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ ((hu i hi).resolve_left
      (fun h => nt (atom_triv h))),fun h => nt (triv_norm.mp h)⟩
  refine ⟨wires,keep,cap,?_⟩
  intro d
  let e := patternWinner k d
  have dead := (classes d).2.2
  have le : N (T.image (precomp e)) ≤ N (U.image (precomp e)) := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨ha,nt⟩ := Finset.mem_filter.mp hx
    obtain ⟨_,hv,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v,ht,rfl⟩ := Finset.mem_image.mp hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (keep v ht ?_)),nt⟩
    intro i hi eq
    exact nt (triv_norm.mpr ((triv_congr (cmp_congr e eq)).mpr (dead i hi)))
  exact le

/-- A transmitting reader adds a loss to any branching parity family,
including one covering every output, for every winner pattern. -/
theorem patternWinner_masked_chain_loss {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))}
    (hW : ∀ i, IsWire T (maxLowResidual F k i))
    (P : Finset (Fin (w+1))) (depth : Fin (w+1) → ℕ)
    (u : Fin (w+1) → BF (3 * (w+2))) (c : Fin (w+1) → Bool)
    (hu : ∀ i ∈ P, IsWire T (u i))
    (v : Fin (w+1) → BF (3 * (w+2)))
    (link : ∀ i ∈ P, (∃ p, v i = fun z => z p) ∨
      ∃ j ∈ P, depth j < depth i ∧ v i = u j)
    (g : ∀ i ∈ P, ∀ z, u i z = xor (xor (c i) (maxLowResidual F k i z)) (v i z))
    (hw : 2 ≤ w+1) (hm : Mask.Masked (pos k 0) false T) (d : Fin (w+1) → Bool) :
    N (T.image (precomp (patternWinner k d))) + (w+1) + P.card + 1 ≤ N T := by
  let U := T.filter (fun y => norm y ∉ P.image (fun i => norm (u i)))
  obtain ⟨wires,_,cap,le⟩ := patternWinner_chain_filter hF k hW P depth u c hu v link g
  have mask : Mask.Masked (pos k 0) false U :=
    maxLowResidual_filter_masked_full hF k P depth u c v link g hw hW hm
  have loss := lastTop_masked_one_loss hw hF k mask wires
  have sub := N_cmp_le _ (patternWinner_atom k d) (U.image (precomp (upd (pos k 0) true)))
  have comp : precomp (patternWinner k d) ∘ precomp (upd (pos k 0) true) =
      precomp (patternWinner k d) := by
    funext y z
    simp only [Function.comp_apply,precomp,upd_eq_self
      (show patternWinner k d z (pos k 0) = true by simp [patternWinner])]
  rw [Finset.image_image,comp] at sub
  have bound : N (T.image (precomp (patternWinner k d))) ≤ N (U.image (precomp (upd (pos k 0) true))) :=
    (le d).trans sub
  change N U + P.card ≤ N T at cap
  omega

/-- An exceptional signed reader transmitting every maximum low bit. -/
def WinnerReader {w : ℕ}
    (F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool) (k : Fin 3)
    (T : Finset (BF (3 * (w+2)))) (j : Fin (w+1)) : Prop :=
  ∃ r ∈ T, ¬Triv r ∧ (∀ l, Mask.Thru (pos k 0) r (maxLowResidual F k l)) ∧
    ∃ b : Bool, ∀ z, r z = xor (!b) (xor (z (pos k 0)) (z (pos k j.succ)))

def WinnerLiteralGate {w : ℕ}
    (F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool) (k : Fin 3)
    (T : Finset (BF (3 * (w+2)))) (j : Fin (w+1)) : Prop :=
  ∃ (p : Fin (3 * (w+2))) (u : BF (3 * (w+2))) (c : Bool),
    IsWire T u ∧ ∀ z, maxLowResidual F k j z = xor c (xor (z p) (u z))

private def MaskGain {w : ℕ}
    (F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool) (k : Fin 3)
    (T : Finset (BF (3 * (w+2)))) (D : Finset (Fin (w+1))) (n : ℕ) : Prop :=
  n = 0 ∨ (n = 1 ∧ 2 ≤ w+1 ∧ Mask.Masked (pos k 0) false T ∧ ∀ j ∈ D, ¬WinnerReader F k T j)

/-- Count a branching parity family together with ordered essential gates.
The depth of a parity link is independent of the essential gate order. -/
private theorem patternWinner_chain_combined_extra {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1))) (rank : Fin (w+1) → ℕ)
    (hW : ∀ p, IsWire T (fun z => F (zero {k} z) p))
    (extra : ℕ) (P : Finset (Fin (w+1))) (depth : Fin (w+1) → ℕ)
    (u : Fin (w+1) → BF (3 * (w+2))) (c : Fin (w+1) → Bool)
    (hu : ∀ i ∈ P, IsWire T (u i))
    (v : Fin (w+1) → BF (3 * (w+2)))
    (link : ∀ i ∈ P, (∃ p, v i = fun z => z p) ∨
      ∃ j ∈ P, depth j < depth i ∧ v i = u j)
    (g : ∀ i ∈ P, ∀ z, u i z = xor (xor (c i) (maxLowResidual F k i z)) (v i z))
    (bonus : extra = 0 ∨ (extra = 1 ∧ 0 ∉ D ∧ 0 ∉ P ∧ LeadingOr F k T))
    (gain : ℕ) (ok : MaskGain F k T D gain)
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ P, norm a ≠ norm (u j)) ∧ (∀ j ∈ P, norm b ≠ norm (u j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ∃ op : Bool → Bool → Bool, (∃ y, op false y ≠ op true y) ∧
        (∃ x, op x false ≠ op x true) ∧ ∀ z, maxLowResidual F k i z = op (a z) (b z)) :
    ∃ d, N (T.image (precomp (patternWinner k d))) + (w+1) + D.card + P.card + extra + gain ≤ N T := by
  let U := T.filter (fun y => norm y ∉ P.image (fun i => norm (u i)))
  obtain ⟨wires,keep,cap,le⟩ := patternWinner_chain_filter hF k (fun i => hW (pos 2 i.succ)) P depth u c hu v link g
  change N U + P.card ≤ N T at cap
  have more : extra = 0 ∨ (extra = 1 ∧ 0 ∉ D ∧ LeadingOr F k U) := by
    rcases bonus with h | ⟨h,hd,hp,y,hy,ny,ne,b,gate⟩
    · exact Or.inl h
    refine Or.inr ⟨h,hd,y,keep y hy ?_,ny,ne,b,gate⟩
    intro j hj eq
    have nj : (0 : Fin (w+1)) ≠ j := fun e => hp (e.symm ▸ hj)
    obtain ⟨x,z,hx,hz,diff⟩ :=
      maxLowResidual_chain_varies hF k P depth u c v link g j hj 0 nj false
    have fixed (r) (hr : maxLowResidual F k 0 r = false) : y r = b := by
      rw [gate] at hr
      cases b <;> simp_all only [Bool.or_eq_false_iff,Bool.false_xor,Bool.true_xor,Bool.not_eq_false']
    have same := (fixed x hx).trans (fixed z hz).symm
    rcases norm_eq_cases eq with he | he <;> simp [he,diff] at same
  have kept : ∀ i ∈ D, ∃ a ∈ U, ∃ b ∈ U, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ∃ op : Bool → Bool → Bool, (∃ y, op false y ≠ op true y) ∧
        (∃ x, op x false ≠ op x true) ∧ ∀ z, maxLowResidual F k i z = op (a z) (b z) := by
    intro i hi
    obtain ⟨a,ha,b,hb,na,nb,oa,ob,rest⟩ := gates i hi
    exact ⟨a,keep _ ha oa,b,keep _ hb ob,na,nb,rest⟩
  have result : ∃ d, N (U.image (precomp (patternWinner k d))) + (w+1) + D.card + extra + gain ≤ N U := by
    rcases ok with h | ⟨h,hw,hm,no⟩
    · subst gain
      exact patternWinner_ordered_essential_extra hF k D rank wires extra (by
        rcases more with he | ⟨he,hd,lead⟩
        · exact Or.inl he
        exact Or.inr ⟨he,hd,lead.partner hF⟩) kept
    have mask : Mask.Masked (pos k 0) false U :=
      maxLowResidual_filter_masked_full hF k P depth u c v link g hw (fun i => hW (pos 2 i.succ)) hm
    subst gain
    rcases more with he | ⟨he,hd,lead⟩
    · rcases patternWinner_ordered_masked_selected_xor hw hF k D rank wires mask kept with
        ⟨d,loss⟩ | ⟨r,hr,nr,_,th,j,hj,b,_,par⟩
      · subst extra; exact ⟨d,loss⟩
      exact (no j hj ⟨r,(Finset.mem_filter.mp hr).1,nr,th,b,par⟩).elim
    rcases patternWinner_ordered_leading_masked_selected hw hF k D rank wires hd lead mask kept with
      ⟨d,loss⟩ | ⟨r,hr,nr,th,j,hj,b,par⟩
    · subst extra; exact ⟨d,loss⟩
    exact (no j hj ⟨r,(Finset.mem_filter.mp hr).1,nr,th,b,par⟩).elim
  obtain ⟨d,loss⟩ := result
  refine ⟨d,?_⟩
  have sub : N (T.image (precomp (patternWinner k d))) ≤ N (U.image (precomp (patternWinner k d))) := le d
  omega

theorem patternWinner_chain_combined_lower {w L : ℕ} (hL : SortFamBound 2 (w+1) L)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1))) (rank : Fin (w+1) → ℕ)
    (hT : SL T) (hW : ∀ p, IsWire T (fun z => F (zero {k} z) p))
    (P : Finset (Fin (w+1))) (depth : Fin (w+1) → ℕ)
    (u : Fin (w+1) → BF (3 * (w+2))) (c : Fin (w+1) → Bool)
    (hu : ∀ i ∈ P, IsWire T (u i))
    (v : Fin (w+1) → BF (3 * (w+2)))
    (link : ∀ i ∈ P, (∃ p, v i = fun z => z p) ∨
      ∃ j ∈ P, depth j < depth i ∧ v i = u j)
    (g : ∀ i ∈ P, ∀ z, u i z = xor (xor (c i) (maxLowResidual F k i z)) (v i z))
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ P, norm a ≠ norm (u j)) ∧ (∀ j ∈ P, norm b ≠ norm (u j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ∃ op : Bool → Bool → Bool, (∃ y, op false y ≠ op true y) ∧
        (∃ x, op x false ≠ op x true) ∧ ∀ z, maxLowResidual F k i z = op (a z) (b z)) :
    L + (w+1) + D.card + P.card ≤ N T := by
  obtain ⟨d,loss⟩ := patternWinner_chain_combined_extra hF k D rank hW 0 P depth u c hu v link g (.inl rfl) 0 (.inl rfl) gates
  have lo := patternWinner_lower hL hF k d hT hW
  omega

/-- Remove selected literal parity parents before counting essential gates
whose witnesses avoid these classes. Only the original family needs SL. -/
theorem patternWinner_combined_lower {w L : ℕ} (hL : SortFamBound 2 (w+1) L)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1))) (rank : Fin (w+1) → ℕ)
    (hT : SL T) (hW : ∀ p, IsWire T (fun z => F (zero {k} z) p))
    (P : Finset (Fin (w+1))) (p : Fin (w+1) → Fin (3 * (w+2)))
    (u : Fin (w+1) → BF (3 * (w+2))) (c : Fin (w+1) → Bool)
    (hu : ∀ i ∈ P, IsWire T (u i))
    (g : ∀ i ∈ P, ∀ z, maxLowResidual F k i z = xor (c i) (xor (z (p i)) (u i z)))
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ P, norm a ≠ norm (u j)) ∧ (∀ j ∈ P, norm b ≠ norm (u j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ∃ op : Bool → Bool → Bool, (∃ y, op false y ≠ op true y) ∧
        (∃ x, op x false ≠ op x true) ∧ ∀ z, maxLowResidual F k i z = op (a z) (b z)) :
    L + (w+1) + D.card + P.card ≤ N T := by
  apply patternWinner_chain_combined_lower hL hF k D rank hT hW P (fun _ => 0) u c hu
    (fun i z => z (p i)) (fun i _ => Or.inl ⟨p i,rfl⟩) _ gates
  intro i hi z
  rw [g i hi]
  cases c i <;> cases z (p i) <;> cases u i z <;> rfl

/-- Only XOR/XNOR witnesses need a separate non-overlap hypothesis
when the two sets of output indices are disjoint. -/
private theorem patternWinner_chain_overlap_extra {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1))) (rank : Fin (w+1) → ℕ)
    (hW : ∀ p, IsWire T (fun z => F (zero {k} z) p))
    (extra : ℕ) (P : Finset (Fin (w+1))) (depth : Fin (w+1) → ℕ)
    (u : Fin (w+1) → BF (3 * (w+2))) (c : Fin (w+1) → Bool)
    (hu : ∀ i ∈ P, IsWire T (u i))
    (v : Fin (w+1) → BF (3 * (w+2)))
    (link : ∀ i ∈ P, (∃ p, v i = fun z => z p) ∨
      ∃ j ∈ P, depth j < depth i ∧ v i = u j)
    (g : ∀ i ∈ P, ∀ z, u i z = xor (xor (c i) (maxLowResidual F k i z)) (v i z))
    (dis : Disjoint D P)
    (bonus : extra = 0 ∨ (extra = 1 ∧ 0 ∉ D ∧ 0 ∉ P ∧ LeadingOr F k T))
    (gain : ℕ) (ok : MaskGain F k T D gain)
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ∃ op : Bool → Bool → Bool, (∃ y, op false y ≠ op true y) ∧
        (∃ x, op x false ≠ op x true) ∧
        ((∃ t : Bool, ∀ x y, op x y = xor t (xor x y)) →
          ∀ j ∈ P, norm a ≠ norm (u j) ∧ norm b ≠ norm (u j)) ∧
        ∀ z, maxLowResidual F k i z = op (a z) (b z)) :
    ∃ d, N (T.image (precomp (patternWinner k d))) + (w+1) + D.card + P.card + extra + gain ≤ N T := by
  apply patternWinner_chain_combined_extra hF k D rank hW extra P depth u c hu v link g bonus gain ok
  intro i hi
  obtain ⟨a,ha,b,hb,na,nb,oa,ob,op,hl,hr,sep,gate⟩ := gates i hi
  have both (j) (hj : j ∈ P) : norm a ≠ norm (u j) ∧ norm b ≠ norm (u j) := by
    rcases binary_essential_cases op hl hr with parity | ⟨d,r,s,hd⟩
    · exact sep parity j hj
    have ne : i ≠ j := fun eq => Finset.disjoint_left.mp dis hi (eq.symm ▸ hj)
    obtain ⟨x,y,hx,hy,diff⟩ :=
      maxLowResidual_chain_varies hF k P depth u c v link g j hj i ne d
    rw [gate,hd] at hx hy
    have out (t : BF (3 * (w+2))) (eq : t x = t y) : norm t ≠ norm (u j) := by
      intro h
      rcases norm_eq_cases h with e | e <;> simp [e,diff] at eq
    exact ⟨out a (hx.1.trans hy.1.symm),out b (hx.2.trans hy.2.symm)⟩
  exact ⟨a,ha,b,hb,na,nb,fun j hj => (both j hj).1,fun j hj => (both j hj).2,
    oa,ob,op,hl,hr,gate⟩

theorem patternWinner_chain_overlap_lower {w L : ℕ} (hL : SortFamBound 2 (w+1) L)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1))) (rank : Fin (w+1) → ℕ)
    (hT : SL T) (hW : ∀ p, IsWire T (fun z => F (zero {k} z) p))
    (P : Finset (Fin (w+1))) (depth : Fin (w+1) → ℕ)
    (u : Fin (w+1) → BF (3 * (w+2))) (c : Fin (w+1) → Bool)
    (hu : ∀ i ∈ P, IsWire T (u i))
    (v : Fin (w+1) → BF (3 * (w+2)))
    (link : ∀ i ∈ P, (∃ p, v i = fun z => z p) ∨
      ∃ j ∈ P, depth j < depth i ∧ v i = u j)
    (g : ∀ i ∈ P, ∀ z, u i z = xor (xor (c i) (maxLowResidual F k i z)) (v i z))
    (dis : Disjoint D P)
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ∃ op : Bool → Bool → Bool, (∃ y, op false y ≠ op true y) ∧
        (∃ x, op x false ≠ op x true) ∧
        ((∃ t : Bool, ∀ x y, op x y = xor t (xor x y)) →
          ∀ j ∈ P, norm a ≠ norm (u j) ∧ norm b ≠ norm (u j)) ∧
        ∀ z, maxLowResidual F k i z = op (a z) (b z)) :
    L + (w+1) + D.card + P.card ≤ N T := by
  obtain ⟨d,loss⟩ := patternWinner_chain_overlap_extra hF k D rank hW 0 P depth u c hu v link g dis (.inl rfl) 0 (.inl rfl) gates
  have lo := patternWinner_lower hL hF k d hT hW
  omega

/-- Move each shared parity witness into the chain family.
The remaining ordered gates need no separation assumption. -/
private theorem patternWinner_chain_absorb_extra {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1))) (rank : Fin (w+1) → ℕ)
    (hW : ∀ p, IsWire T (fun z => F (zero {k} z) p))
    (extra : ℕ) (P : Finset (Fin (w+1))) (depth : Fin (w+1) → ℕ)
    (u : Fin (w+1) → BF (3 * (w+2))) (c : Fin (w+1) → Bool)
    (hu : ∀ i ∈ P, IsWire T (u i))
    (v : Fin (w+1) → BF (3 * (w+2)))
    (link : ∀ i ∈ P, (∃ p, v i = fun z => z p) ∨
      ∃ j ∈ P, depth j < depth i ∧ v i = u j)
    (g : ∀ i ∈ P, ∀ z, u i z = xor (xor (c i) (maxLowResidual F k i z)) (v i z))
    (dis : Disjoint D P)
    (bonus : extra = 0 ∨ (extra = 1 ∧ 0 ∉ D ∧ 0 ∉ P ∧ LeadingOr F k T))
    (gain : ℕ) (ok : MaskGain F k T D gain)
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ∃ op : Bool → Bool → Bool, (∃ y, op false y ≠ op true y) ∧
        (∃ x, op x false ≠ op x true) ∧
        ∀ z, maxLowResidual F k i z = op (a z) (b z)) :
    ∃ d, N (T.image (precomp (patternWinner k d))) + (w+1) + D.card + P.card + extra + gain ≤ N T := by
  revert P depth u c hu v link g dis bonus ok gates
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    intro P depth u c hu v link g dis bonus ok gates
    by_cases extend : ∃ i ∈ D, ∃ j ∈ P, ∃ b ∈ T, ∃ t : Bool, ∀ z,
        b z = xor (xor t (maxLowResidual F k i z)) (u j z)
    · obtain ⟨i,hi,j,hj,b,hb,t,eq⟩ := extend
      have out : i ∉ P := Finset.disjoint_left.mp dis hi
      let next := Function.update depth i (depth j + 1)
      let U := Function.update u i b
      let C := Function.update c i t
      let V := Function.update v i (u j)
      have old (l) (hl : l ∈ P) : l ≠ i := fun e => out (e ▸ hl)
      have wires : ∀ l ∈ insert i P, IsWire T (U l) := by
        intro l hl
        rcases Finset.mem_insert.mp hl with rfl | h
        · simp [U,IsWire,hb]
        simpa [U,old l h] using hu l h
      have links : ∀ l ∈ insert i P, (∃ p, V l = fun z => z p) ∨
          ∃ m ∈ insert i P, next m < next l ∧ V l = U m := by
        intro l hl
        rcases Finset.mem_insert.mp hl with h | h
        · subst l
          exact Or.inr ⟨j,Finset.mem_insert_of_mem hj,by simp [next,old j hj],by simp [V,U,old j hj]⟩
        rcases link l h with ⟨p,hp⟩ | ⟨m,hm,lt,he⟩
        · exact Or.inl ⟨p,by simp [V,old l h,hp]⟩
        exact Or.inr ⟨m,Finset.mem_insert_of_mem hm,by simpa [next,old l h,old m hm] using lt,
          by simp [V,U,old l h,old m hm,he]⟩
      have newg : ∀ l ∈ insert i P, ∀ z,
          U l z = xor (xor (C l) (maxLowResidual F k l z)) (V l z) := by
        intro l hl z
        rcases Finset.mem_insert.mp hl with h | h
        · subst l
          simpa [U,C,V] using eq z
        simpa [U,C,V,old l h] using g l h z
      have newdis : Disjoint (D.erase i) (insert i P) := by
        apply Finset.disjoint_left.mpr
        intro l hl h
        obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hl
        exact Finset.disjoint_left.mp dis mem ((Finset.mem_insert.mp h).resolve_left ne)
      obtain ⟨d,bound⟩ := ih (D.erase i) (Finset.erase_ssubset hi) (insert i P) next U C wires V links newg newdis (by
        rcases bonus with h | ⟨h,hd,hp,lead⟩
        · exact Or.inl h
        exact Or.inr ⟨h,fun he => hd (Finset.mem_of_mem_erase he),
          fun he => (Finset.mem_insert.mp he).elim (fun e => hd (e.symm ▸ hi)) hp,lead⟩) (by
        rcases ok with h | ⟨h,hw,hm,no⟩
        · exact Or.inl h
        exact Or.inr ⟨h,hw,hm,fun j hj => no j (Finset.mem_of_mem_erase hj)⟩) (by
        intro l hl
        obtain ⟨a,ha,b',hb',na,nb,oa,ob,rest⟩ := gates l (Finset.mem_of_mem_erase hl)
        exact ⟨a,ha,b',hb',na,nb,fun m hm => oa m (Finset.mem_of_mem_erase hm),
          fun m hm => ob m (Finset.mem_of_mem_erase hm),rest⟩)
      refine ⟨d,?_⟩
      rw [Finset.card_insert_of_notMem out] at bound
      have := Finset.card_erase_add_one hi
      omega
    apply patternWinner_chain_overlap_extra hF k D rank hW extra P depth u c hu v link g dis bonus gain ok
    intro i hi
    obtain ⟨a,ha,b,hb,na,nb,oa,ob,op,hl,hr,gate⟩ := gates i hi
    refine ⟨a,ha,b,hb,na,nb,oa,ob,op,hl,hr,?_,gate⟩
    rintro ⟨t,ht⟩ j hj
    have avoid (r s : BF (3 * (w+2))) (hs : s ∈ T)
        (h : ∀ z, maxLowResidual F k i z = xor t (xor (r z) (s z))) :
        norm r ≠ norm (u j) := by
      intro he
      obtain ⟨d,hd⟩ : ∃ d : Bool, ∀ z, r z = xor d (u j z) := by
        rcases norm_eq_cases he with e | e
        · exact ⟨false,by simp [e]⟩
        exact ⟨true,by simp [e]⟩
      apply extend
      refine ⟨i,hi,j,hj,s,hs,xor t d,?_⟩
      intro z
      rw [h,hd]
      cases t <;> cases d <;> cases u j z <;> cases s z <;> rfl
    exact ⟨avoid a b hb (fun z => by rw [gate,ht]),
      avoid b a ha (fun z => by rw [gate,ht,Bool.xor_comm (a z)])⟩

theorem patternWinner_chain_absorb_lower {w L : ℕ} (hL : SortFamBound 2 (w+1) L)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1))) (rank : Fin (w+1) → ℕ)
    (hT : SL T) (hW : ∀ p, IsWire T (fun z => F (zero {k} z) p))
    (P : Finset (Fin (w+1))) (depth : Fin (w+1) → ℕ)
    (u : Fin (w+1) → BF (3 * (w+2))) (c : Fin (w+1) → Bool)
    (hu : ∀ i ∈ P, IsWire T (u i))
    (v : Fin (w+1) → BF (3 * (w+2)))
    (link : ∀ i ∈ P, (∃ p, v i = fun z => z p) ∨
      ∃ j ∈ P, depth j < depth i ∧ v i = u j)
    (g : ∀ i ∈ P, ∀ z, u i z = xor (xor (c i) (maxLowResidual F k i z)) (v i z))
    (dis : Disjoint D P)
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ∃ op : Bool → Bool → Bool, (∃ y, op false y ≠ op true y) ∧
        (∃ x, op x false ≠ op x true) ∧
        ∀ z, maxLowResidual F k i z = op (a z) (b z)) :
    L + (w+1) + D.card + P.card ≤ N T := by
  obtain ⟨d,loss⟩ := patternWinner_chain_absorb_extra hF k D rank hW 0 P depth u c hu v link g dis (.inl rfl) 0 (.inl rfl) gates
  have lo := patternWinner_lower hL hF k d hT hW
  omega

private theorem covered_gain {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))}
    (hT : SL T) (hW : ∀ p, IsWire T (fun z => F (zero {k} z) p))
    (A : Finset (Fin (w+1))) (lead : 0 ∈ A → ¬LeadingOr F k T)
    (extra : ℕ) (bonus : extra = 0 ∨ (extra = 1 ∧ 0 ∉ A ∧ LeadingOr F k T))
    (gain : ℕ) (ok : MaskGain F k T (A \ A.filter (WinnerLiteralGate F k T)) gain) :
    ∃ d, N (T.image (precomp (patternWinner k d))) + (w+1) + A.card + extra + gain ≤ N T := by
  let f := maxLowResidual F k
  let lit := WinnerLiteralGate F k T
  let P := A.filter lit
  let D := A \ P
  have mem (i) (hi : i ∈ P) : lit i := (Finset.mem_filter.mp hi).2
  unfold lit WinnerLiteralGate at mem
  choose! p u c hu g using mem
  have forced (i) (hi : i ∈ D) (a b) (ha : IsWire T a) (hb : IsWire T b)
      (da : norm a ≠ norm (f i)) (db : norm b ≠ norm (f i))
      (op : Bool → Bool → Bool) (gate : ∀ z, f i z = op (a z) (b z)) : ¬Triv a ∧ ¬Triv b := by
    obtain ⟨hA,hP⟩ := Finset.mem_sdiff.mp hi
    have nt : ¬Triv (f i) := fun h =>
      (maxLowResidual_zero_classes hF k).1 i (triv_cmp _ (upd_atom (pos k 0) false) h)
    have exclude (x y) (hy : IsWire T y) (dy : norm y ≠ norm (f i))
        (o : Bool → Bool → Bool) (h : ∀ z, f i z = o (x z) (y z)) : ¬Triv x := by
      rintro (⟨d,hd⟩ | ⟨q,d,hd⟩)
      · have eq : f i = fun z => o d (y z) := funext fun z => by rw [h,hd]
        rcases comp_bool (o d) y with hc | hc
        · exact nt (.inl (eq.symm ▸ hc))
        exact dy ((congrArg norm eq).trans hc).symm
      let o' := fun r s => o (xor d r) s
      have hg : ∀ z, f i z = o' (z q) (y z) := fun z => by rw [h,hd]
      have noParity : ¬∃ t : Bool, ∀ r s, o' r s = xor t (xor r s) := by
        rintro ⟨t,ht⟩
        exact hP (Finset.mem_filter.mpr ⟨hA,q,y,t,hy,fun z => (hg z).trans (ht _ _)⟩)
      by_cases ne : i ≠ 0
      · exact noParity (maxLowResidual_literal_parity hF k i ne q y o' dy hg)
      have hi0 := not_not.mp ne
      subst i
      obtain ⟨hq,force⟩ := (maxLowResidual_literal_cases hF k 0 q y o' dy hg).resolve_left noParity
      subst q
      let p0 := pos k (Fin.succ (0 : Fin (w+1)))
      have unary (φ : Bool → Bool) (eq : ∀ z, f 0 z = φ (z p0)) : False := by
        rcases comp_bool φ (fun z => z p0) with hc | hc
        · exact nt (.inl ((funext eq).symm ▸ hc))
        exact nt ((triv_congr ((congrArg norm (funext eq)).trans hc)).mpr
          (atom_triv (.inr ⟨p0,rfl⟩)))
      have ny : ¬Triv y := by
        rintro (⟨t,ht⟩ | ⟨p,t,ht⟩)
        · exact unary (fun r => o' r t) (fun z => by rw [hg,ht])
        have fresh : norm (fun z => z p0) ≠ norm (f 0) := fun e =>
          nt ((triv_congr e).mp (atom_triv (.inr ⟨p0,rfl⟩)))
        rcases maxLowResidual_literal_cases hF k 0 p (fun z => z p0)
            (fun r s => o' s (xor t r)) fresh (fun z => by have e := hg z; rw [ht] at e; exact e) with ⟨b,hb⟩ | ⟨hp,_⟩
        · have h0 := hb false true
          have h1 := hb true true
          rw [force] at h0 h1
          cases b <;> simp at h0 h1
        subst p
        exact unary (fun r => o' r (xor t r)) (fun z => by rw [hg,ht])
      have col : o' false false ≠ o' false true := by
        intro eq
        apply unary (fun r => o' r false)
        intro z
        rw [hg]
        change o' (z p0) (y z) = o' (z p0) false
        cases z p0 <;> cases y z <;> simp [force,eq]
      apply lead hA
      refine ⟨y,hy.resolve_left (fun a => ny (atom_triv a)),ny,dy,o' false false,?_⟩
      intro z
      rw [show maxLowResidual F k 0 z = o' (z p0) (y z) from hg z]
      change _ = (z p0 || xor (o' false false) (y z))
      have flip : o' false true = !(o' false false) := by
        revert col
        generalize o' false true = t
        generalize o' false false = r
        cases t <;> cases r <;> decide
      cases z p0 <;> cases y z <;> simp [force,flip]
    exact ⟨exclude a b hb db op gate,exclude b a ha da (fun x y => op y x) gate⟩
  obtain ⟨rank,gates⟩ := forced_order hF k D hT hW forced
  obtain ⟨d,bound⟩ := patternWinner_chain_absorb_extra hF k D rank hW extra P (fun _ => 0) u c hu
    (fun i z => z (p i)) (fun i _ => Or.inl ⟨p i,rfl⟩) (by
      intro i hi z
      rw [show maxLowResidual F k i z = _ from g i hi z]
      cases c i <;> cases z (p i) <;> cases u i z <;> rfl)
    (Finset.disjoint_left.mpr (fun _ h => (Finset.mem_sdiff.mp h).2)) (by
      rcases bonus with h | ⟨h,ha,lor⟩
      · exact Or.inl h
      exact Or.inr ⟨h,fun he => ha (Finset.mem_sdiff.mp he).1,
        fun he => ha (Finset.mem_filter.mp he).1,lor⟩) gain ok gates
  refine ⟨d,?_⟩
  have card : D.card + P.card = A.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  omega

private theorem covered_lower {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))}
    (hT : SL T) (hW : ∀ p, IsWire T (fun z => F (zero {k} z) p))
    (A : Finset (Fin (w+1))) (lead : 0 ∈ A → ¬LeadingOr F k T)
    (extra : ℕ) (bonus : extra = 0 ∨ (extra = 1 ∧ 0 ∉ A ∧ LeadingOr F k T)) :
    ∃ d, N (T.image (precomp (patternWinner k d))) + (w+1) + A.card + extra ≤ N T := by
  exact covered_gain hF k hT hW A lead extra bonus 0 (.inl rfl)

/-- All nonleading low outputs are covered, without gate assumptions. -/
theorem patternWinner_nonleading_lower {w L : ℕ} (hL : SortFamBound 2 (w+1) L)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))}
    (hT : SL T) (hW : ∀ p, IsWire T (fun z => F (zero {k} z) p)) :
    L + (w+1) + w ≤ N T := by
  obtain ⟨d,h⟩ := covered_lower hF k hT hW (Finset.univ.erase 0) (by simp) 0 (.inl rfl)
  have lo := patternWinner_lower hL hF k d hT hW
  simp at h
  omega

/-- Below the full double loss, the leading low output admits a signed OR. -/
theorem patternWinner_leading_or {w L : ℕ} (hL : SortFamBound 2 (w+1) L)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))}
    (hT : SL T) (hW : ∀ p, IsWire T (fun z => F (zero {k} z) p))
    (small : N T < L + 2 * (w+1)) : LeadingOr F k T := by
  by_contra bad
  obtain ⟨d,h⟩ := covered_lower hF k hT hW Finset.univ (fun _ => bad) 0 (.inl rfl)
  have lo := patternWinner_lower hL hF k d hT hW
  rw [Finset.card_univ,Fintype.card_fin] at h
  omega

/-- The leading partner supplies the missing loss even when it is
reused by ordered essential witnesses for the nonleading bits. -/
theorem patternWinner_ordered_leading_lower {w L : ℕ} (hL : SortFamBound 2 (w+1) L)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))} (D : Finset (Fin (w+1))) (rank : Fin (w+1) → ℕ)
    (hT : SL T) (hW : ∀ p, IsWire T (fun z => F (zero {k} z) p))
    (hD : D = Finset.univ.erase 0)
    (gates : ∀ i ∈ D, ∃ a ∈ T, ∃ b ∈ T, ¬Triv a ∧ ¬Triv b ∧
      (∀ j ∈ D, rank i ≤ rank j → norm a ≠ norm (maxLowResidual F k j)) ∧
      (∀ j ∈ D, rank i ≤ rank j → norm b ≠ norm (maxLowResidual F k j)) ∧
      ∃ op : Bool → Bool → Bool, (∃ y, op false y ≠ op true y) ∧
        (∃ x, op x false ≠ op x true) ∧ ∀ z, maxLowResidual F k i z = op (a z) (b z)) :
    L + 2 * (w+1) ≤ N T := by
  by_contra! small
  have lead := patternWinner_leading_or hL hF k hT hW small
  obtain ⟨d,loss⟩ := patternWinner_ordered_essential_extra hF k D rank
    (fun i => hW (pos 2 i.succ)) 1 (Or.inr ⟨rfl,by simp [hD],lead.partner hF⟩) gates
  have lo := patternWinner_lower hL hF k d hT hW
  have size : D.card = w := by simp [hD]
  omega

/-- Some actual winner restriction loses at least two classes per low bit. -/
theorem patternWinner_full_loss {w : ℕ}
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))}
    (hT : SL T) (hW : ∀ p, IsWire T (fun z => F (zero {k} z) p)) :
    ∃ d, N (T.image (precomp (patternWinner k d))) + 2 * (w+1) ≤ N T := by
  by_cases lead : LeadingOr F k T
  · obtain ⟨d,h⟩ := covered_lower hF k hT hW (Finset.univ.erase 0) (by simp) 1
      (Or.inr ⟨rfl,by simp,lead⟩)
    refine ⟨d,?_⟩
    simp at h
    omega
  obtain ⟨d,h⟩ := covered_lower hF k hT hW Finset.univ (fun _ => lead) 0 (.inl rfl)
  refine ⟨d,?_⟩
  simp at h
  omega

/-- The masked gain survives the full parity-chain reduction unless
a reader uses a low bit whose output has no literal parity representation. -/
theorem patternWinner_full_masked_loss {w : ℕ} (hw : 2 ≤ w+1)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))}
    (hT : SL T) (hW : ∀ p, IsWire T (fun z => F (zero {k} z) p))
    (hm : Mask.Masked (pos k 0) false T) :
    (∃ d, N (T.image (precomp (patternWinner k d))) + 2 * (w+1) + 1 ≤ N T) ∨
      ∃ j, WinnerReader F k T j ∧ ¬WinnerLiteralGate F k T j ∧
        (LeadingOr F k T → j ≠ 0) := by
  by_cases exc : ∃ j, WinnerReader F k T j ∧ ¬WinnerLiteralGate F k T j ∧
      (LeadingOr F k T → j ≠ 0)
  · exact Or.inr exc
  left
  have ok (A : Finset (Fin (w+1))) (skip : LeadingOr F k T → 0 ∉ A) :
      MaskGain F k T (A \ A.filter (WinnerLiteralGate F k T)) 1 := by
    refine Or.inr ⟨rfl,hw,hm,?_⟩
    intro j hj reader
    obtain ⟨ha,hp⟩ := Finset.mem_sdiff.mp hj
    exact exc ⟨j,reader,fun lit => hp (Finset.mem_filter.mpr ⟨ha,lit⟩),
      fun lead he => skip lead (he ▸ ha)⟩
  by_cases lead : LeadingOr F k T
  · obtain ⟨d,h⟩ := covered_gain hF k hT hW (Finset.univ.erase 0) (by simp) 1
      (.inr ⟨rfl,by simp,lead⟩) 1 (ok _ (by simp))
    refine ⟨d,?_⟩
    simp at h
    omega
  obtain ⟨d,h⟩ := covered_gain hF k hT hW Finset.univ (fun _ => lead) 0
    (.inl rfl) 1 (ok _ (fun h => (lead h).elim))
  refine ⟨d,?_⟩
  simp at h
  omega

/-- The leading OR partner survives parity-chain removal. -/
theorem patternWinner_full_lower {w L : ℕ} (hL : SortFamBound 2 (w+1) L)
    {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (k : Fin 3)
    {T : Finset (BF (3 * (w+2)))}
    (hT : SL T) (hW : ∀ p, IsWire T (fun z => F (zero {k} z) p)) :
    L + 2 * (w+1) ≤ N T := by
  obtain ⟨d,h⟩ := patternWinner_full_loss hF k hT hW
  exact (Nat.add_le_add_right (patternWinner_lower hL hF k d hT hW) _).trans h

theorem twoTopZeroW_six {w : ℕ} (hw : 2 ≤ w+1)
    {S : Finset (BF (3 * (w+2)))} {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p))
    {i j : Fin 3} (hij : i ≠ j) :
    6 * (w+1) ≤ N (twoTopZeroW S i j) := by
  obtain ⟨k,hik,hjk⟩ := (by decide : ∀ a b : Fin 3, ∃ t, a ≠ t ∧ b ≠ t) i j
  have ht : twoTopZeroW S i j = S.image (precomp (zero ({k} : Finset (Fin 3)))) := by
    have hR := univ_erase_pair i j k hjk hij hik
    have hz : ({j,k} : Finset (Fin 3)).erase j = {k} := by ext a; simp [hjk]
    rw [← hz, ← image_zero_upd, zero_pair_eq S hR]
    rfl
  rw [ht]
  have h := patternWinner_full_lower (sortFamBound_two_4w hw) hF k (sl_cmp _ (zero_atom {k}) hS)
    (fun p => isWire_cmp _ (zero_atom {k}) (hW p))
  omega

theorem twoTopZeroW_six_minus_one {w : ℕ} (hw : 2 ≤ w+1)
    {S : Finset (BF (3 * (w+2)))} {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p))
    {i j : Fin 3} (hij : i ≠ j) :
    6 * (w+1) - 1 ≤ N (twoTopZeroW S i j) := by
  have h := twoTopZeroW_six hw hF hS hW hij
  omega

/-- The prior key-zero and last-top bounds already give one more class. -/
theorem twoTopZeroW_six_add_one {w : ℕ} (hw : 2 ≤ w+1)
    {S : Finset (BF (3 * (w+2)))} {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p))
    {i j : Fin 3} (hij : i ≠ j) :
    6 * (w+1) + 1 ≤ N (twoTopZeroW S i j) := by
  have hb := sortFamBound_succ (n := 2) (by decide) (w+1) _ (sortFamBound_two_4w hw)
  have h := muxResidualLower_one w _ hb S F hF hS hW i j hij
  omega

/-- At the tight residual, a concrete winner pattern leaves at most
one class above the two-key bound when B = 6m. -/
theorem muxResidual_tight_pattern {w B : ℕ} (hw : 2 ≤ w+1)
    {S : Finset (BF (3 * (w+2)))} {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (tight : N (twoTopZeroW S i j) = B + 1) :
    ∃ d, let n := N ((twoTopZeroW S i j).image (precomp (patternWinner k d)))
         4 * (w+1) ≤ n ∧ n + 2 * (w+1) ≤ B + 1 := by
  have ht : twoTopZeroW S i j = S.image (precomp (zero ({k} : Finset (Fin 3)))) := by
    have hR := univ_erase_pair i j k hjk hij hik
    have hz : ({j,k} : Finset (Fin 3)).erase j = {k} := by ext a; simp [hjk]
    rw [← hz, ← image_zero_upd, zero_pair_eq S hR]
    rfl
  rw [ht] at tight ⊢
  have sl := sl_cmp _ (zero_atom {k}) hS
  obtain ⟨d,loss⟩ := patternWinner_full_loss hF k sl (fun p => isWire_cmp _ (zero_atom {k}) (hW p))
  exact ⟨d,patternWinner_lower (sortFamBound_two_4w hw) hF k d sl
    (fun p => isWire_cmp _ (zero_atom {k}) (hW p)),loss.trans tight.le⟩

/-- At B = 6m the first branch attains the two-key lower bound exactly. -/
theorem muxResidual_tight_masked_pattern {w B : ℕ} (hw : 2 ≤ w+1)
    {S : Finset (BF (3 * (w+2)))} {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (tight : N (twoTopZeroW S i j) = B + 1)
    (hm : Mask.Masked (pos k 0) false (twoTopZeroW S i j)) :
    (∃ d, let n := N ((twoTopZeroW S i j).image (precomp (patternWinner k d)))
          4 * (w+1) ≤ n ∧ n + 2 * (w+1) ≤ B) ∨
      ∃ r, WinnerReader F k (twoTopZeroW S i j) r ∧
        ¬WinnerLiteralGate F k (twoTopZeroW S i j) r ∧
        (LeadingOr F k (twoTopZeroW S i j) → r ≠ 0) := by
  have ht : twoTopZeroW S i j = S.image (precomp (zero ({k} : Finset (Fin 3)))) := by
    have hR := univ_erase_pair i j k hjk hij hik
    have hz : ({j,k} : Finset (Fin 3)).erase j = {k} := by ext a; simp [hjk]
    rw [← hz, ← image_zero_upd, zero_pair_eq S hR]
    rfl
  rw [ht] at tight hm ⊢
  have sl := sl_cmp _ (zero_atom {k}) hS
  rcases patternWinner_full_masked_loss hw hF k sl
      (fun p => isWire_cmp _ (zero_atom {k}) (hW p)) hm with ⟨d,loss⟩ | exc
  · exact Or.inl ⟨d,patternWinner_lower (sortFamBound_two_4w hw) hF k d sl
      (fun p => isWire_cmp _ (zero_atom {k}) (hW p)),Nat.le_of_succ_le_succ (loss.trans tight.le)⟩
  exact Or.inr exc

/-- At the numerical baseline the same winner pattern yields a whole
chain of tight two-key sorters unless the exceptional reader occurs. -/
theorem muxResidual_tight_masked_chain {w : ℕ} (hw : 2 ≤ w+1)
    {S : Finset (BF (3 * (w+2)))} {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (tight : N (twoTopZeroW S i j) = 6*(w+1) + 1)
    (hm : Mask.Masked (pos k 0) false (twoTopZeroW S i j)) :
    (∃ d, N ((twoTopZeroW S i j).image (precomp (patternWinner k d))) = 4*(w+1) ∧
      TwoKeyExactChain (w+1) (winnerTwoKey k d (twoTopZeroW S i j))) ∨
      ∃ r, WinnerReader F k (twoTopZeroW S i j) r ∧
        ¬WinnerLiteralGate F k (twoTopZeroW S i j) r ∧
        (LeadingOr F k (twoTopZeroW S i j) → r ≠ 0) := by
  rcases muxResidual_tight_masked_pattern hw hF hS hW hij hik hjk tight hm with ⟨d,lo,hi⟩ | exc
  · left
    refine ⟨d,by omega,?_⟩
    have ht : twoTopZeroW S i j = S.image (precomp (zero ({k} : Finset (Fin 3)))) := by
      have hR := univ_erase_pair i j k hjk hij hik
      have hz : ({j,k} : Finset (Fin 3)).erase j = {k} := by ext a; simp [hjk]
      rw [← hz, ← image_zero_upd, zero_pair_eq S hR]
      rfl
    rw [ht] at hi ⊢
    obtain ⟨sl,wires,le⟩ := patternWinner_twoKey hF k d (sl_cmp _ (zero_atom {k}) hS)
      (fun p => isWire_cmp _ (zero_atom {k}) (hW p))
    exact twoKey_exact_chain hw sl wires (le.trans (by omega))
  exact Or.inr exc

theorem muxResidual_tight_masked_tree {w : ℕ} (hw : 2 ≤ w+1)
    {S : Finset (BF (3 * (w+2)))} {F : (Fin (3 * (w+2)) → Bool) → Fin (3 * (w+2)) → Bool}
    (hF : IsSort (n := 3) (w := w+2) F) (hS : SL S)
    (hW : ∀ p, IsWire S (fun z => F z p))
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (tight : N (twoTopZeroW S i j) = 6*(w+1) + 1)
    (hm : Mask.Masked (pos k 0) false (twoTopZeroW S i j)) :
    (∃ d, N ((twoTopZeroW S i j).image (precomp (patternWinner k d))) = 4*(w+1) ∧
      TwoKeyExactTree (w+1) (winnerTwoKey k d (twoTopZeroW S i j))) ∨
      ∃ r, WinnerReader F k (twoTopZeroW S i j) r ∧
        ¬WinnerLiteralGate F k (twoTopZeroW S i j) r ∧
        (LeadingOr F k (twoTopZeroW S i j) → r ≠ 0) := by
  rcases muxResidual_tight_masked_chain hw hF hS hW hij hik hjk tight hm with ⟨d,n,c⟩ | exc
  · refine Or.inl ⟨d,n,?_⟩
    cases w with
    | zero => omega
    | succ w =>
      cases w with
      | zero => exact c
      | succ w => exact twoKey_exact_tree hw c.1 c.2.1 c.2.2.1.le
  exact Or.inr exc

def topPair {n : ℕ} (t : Fin n) (f : BF n) (x : Fin n → Bool) : Bool × Bool :=
  (f (upd t false x), f (upd t true x))

/-- One extra bit suffices to recover a dependent gate's pair from earlier
dependent pairs, since at most one parent can be independent. -/
theorem topPair_step {n : ℕ} {T : Finset (BF n)} (hs : SL T) (t : Fin n) :
    ∃ r : BF n → ℕ, ∀ f ∈ topDependent T t, ∃ bit : BF n, ∀ x y,
      bit x = bit y →
      (∀ g ∈ topDependent T t, r g < r f → topPair t g x = topPair t g y) →
      topPair t f x = topPair t f y := by
  obtain ⟨_,r,ord⟩ := sl_class_order hs
  refine ⟨r,?_⟩
  intro f hf
  obtain ⟨fm,nt,dep⟩ := Finset.mem_filter.mp hf
  have fn : norm f = f := by
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp fm
    rcases norm_cases u with e | e
    · rw [e,e]
    · exact (congrArg norm e).trans (norm_not u)
  obtain ⟨_,a,b,wa,wb,ra,rb,op,ef⟩ := ord f (by rw [fn]; exact fm) nt
  rw [fn] at ra rb
  have parent (u : BF n) (hu : IsWire T u) (ru : ¬Triv u → r (norm u) < r f)
      (x y : Fin n → Bool)
      (prev : ∀ g ∈ topDependent T t, r g < r f → topPair t g x = topPair t g y)
      (side : IndepOf t u → u x = u y) : topPair t u x = topPair t u y := by
    by_cases hi : IndepOf t u
    · simp only [topPair,show ∀ z c, u (upd t c z) = u z from hi,side hi]
    by_cases ht : Triv u
    · rcases ht with ⟨c,rfl⟩ | ⟨p,c,rfl⟩
      · rfl
      by_cases e : p = t
      · subst p; simp [topPair]
      exact absurd (fun z d => by simp [upd,e] : IndepOf t (fun z => xor c (z p))) hi
    have hn : norm u ∈ topDependent T t := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (hu.resolve_left fun h => ht (atom_triv h)),
        fun h => ht (triv_norm.mp h),?_⟩
      rcases norm_cases u with e | e <;> simpa [IndepOf,e] using hi
    have h := prev _ hn (ru ht)
    rcases norm_cases u with e | e <;> simpa [e,topPair] using h
  have nd (ia : IndepOf t a) (ib : IndepOf t b) : False := by
    apply dep
    intro z c
    rw [ef,ef,ia,ib]
  refine ⟨if IndepOf t a then a else b,?_⟩
  intro x y h prev
  have pa := parent a wa ra x y prev (fun ia => by simpa [ia] using h)
  have pb := parent b wb rb x y prev (fun ib => by simpa [show ¬IndepOf t a from fun ia => nd ia ib] using h)
  simp only [topPair,Prod.mk.injEq] at pa pb
  simp only [topPair,ef,pa.1,pa.2,pb.1,pb.2]

theorem topPair_capacity {n : ℕ} {T : Finset (BF n)} (hs : SL T) (t : Fin n)
    {J : Type} [Fintype J] {α : Type} [Fintype α] (C : α → J → Bool × Bool) (injC : Function.Injective C)
    (X : α → (Fin n → Bool))
    (E : Finset (BF n))
    (classify : ∀ f ∈ topDependent T t, f ∉ E →
      (∀ x y, topPair t f (X x) = topPair t f (X y)) ∨
      ∃ j : J, ∀ x y, topPair t f (X x) = topPair t f (X y) ↔ C x j = C y j)
    (cover : ∀ j : J, ∃ f ∈ topDependent T t,
      ∀ x y, topPair t f (X x) = topPair t f (X y) ↔ C x j = C y j) :
    Fintype.card α ≤ 2^(Fintype.card J + E.card) := by
  obtain ⟨r,step⟩ := topPair_step hs t
  let D := topDependent T t
  let P (j : J) (f : BF n) := ∀ x y, topPair t f (X x) = topPair t f (X y) ↔ C x j = C y j
  have chooseRep (j : J) : ∃ f ∈ D, P j f ∧ ∀ g ∈ D, P j g → r f ≤ r g := by
    obtain ⟨u,hu,pu⟩ := cover j
    obtain ⟨f,hf,hmin⟩ := Finset.exists_min_image (D.filter (P j)) r ⟨u,Finset.mem_filter.mpr ⟨hu,pu⟩⟩
    exact ⟨f,(Finset.mem_filter.mp hf).1,(Finset.mem_filter.mp hf).2,
      fun g hg pg => hmin g (Finset.mem_filter.mpr ⟨hg,pg⟩)⟩
  choose rep mem prop least using chooseRep
  choose! bit recover using step
  let code := fun x : α =>
    ((fun j => bit (rep j) (X x)),fun e : E => bit e.val (X x))
  have inj : Function.Injective code := by
    intro x y eq
    let bad := D.filter fun f => topPair t f (X x) ≠ topPair t f (X y)
    by_contra diff
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (mt (@injC x y) diff)
    have nb : bad.Nonempty := ⟨rep j,Finset.mem_filter.mpr ⟨mem j,fun h => hj ((prop j x y).mp h)⟩⟩
    obtain ⟨f,hf,hmin⟩ := Finset.exists_min_image bad r nb
    obtain ⟨fm,fd⟩ := Finset.mem_filter.mp hf
    have prev (g) (hg : g ∈ D) (lt : r g < r f) : topPair t g (X x) = topPair t g (X y) := by
      by_contra h
      exact lt.not_ge (hmin g (Finset.mem_filter.mpr ⟨hg,h⟩))
    by_cases he : f ∈ E
    · exact fd (recover f fm _ _ (congrFun (congrArg Prod.snd eq) ⟨f,he⟩) prev)
    rcases classify f fm he with c | ⟨k,hk⟩
    · exact fd (c x y)
    have same := recover (rep k) (mem k) (X x) (X y) (congrFun (congrArg Prod.fst eq) k)
      (fun g hg lt => prev g hg (lt.trans_le (least k f fm hk)))
    exact fd ((hk x y).mpr ((prop k x y).mp same))
  have bound := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe] at bound
  rwa [← pow_add] at bound

/-- If every dependent pair is constant, exceptional, or encodes a single
column bijectively, then each freely variable column needs an exception. -/
theorem topPair_count {n : ℕ} {T : Finset (BF n)} (hs : SL T) (t : Fin n)
    {J : Type} [Fintype J] (X : (J → Bool × Bool) → (Fin n → Bool))
    (E : Finset (BF n))
    (classify : ∀ f ∈ topDependent T t, f ∉ E →
      (∀ x y, topPair t f (X x) = topPair t f (X y)) ∨
      ∃ j : J, ∀ x y, topPair t f (X x) = topPair t f (X y) ↔ x j = y j)
    (cover : ∀ j : J, ∃ f ∈ topDependent T t,
      ∀ x y, topPair t f (X x) = topPair t f (X y) ↔ x j = y j) :
    Fintype.card J ≤ E.card := by
  have bound := topPair_capacity hs t id Function.injective_id X E classify cover
  simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_bool] at bound
  rw [mul_pow,← pow_add] at bound
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound
  omega

private theorem pair_norm {n : ℕ} (t : Fin n) (f : BF n) (x y) :
    topPair t (norm f) x = topPair t (norm f) y ↔ topPair t f x = topPair t f y := by
  rcases norm_cases f with e | e <;> simp [e,topPair]

private def orderedCols (m : ℕ) : Finset (Fin m → Bool × Bool) :=
  Finset.univ.filter fun x => val (fun j => (x j).1) ≤ val (fun j => (x j).2)

private theorem orderedCols_large (m : ℕ) :
    2^(m+m) < (orderedCols m).card + (orderedCols m).card := by
  let A := orderedCols m
  let z : Fin m → Bool × Bool := fun _ => (false,false)
  have hz : z ∈ A := by simp [A,orderedCols,z]
  let sw := fun x : Fin m → Bool × Bool => fun j => (x j).swap
  have le : Aᶜ.card ≤ (A.erase z).card := by
    apply Finset.card_le_card_of_injOn sw
    · intro x hx
      have h : val (fun j => (x j).2) < val (fun j => (x j).1) := by
        simpa [A,orderedCols] using hx
      refine Finset.mem_erase.mpr ⟨?_,by simp [A,orderedCols,sw,h.le]⟩
      intro e
      have ex : x = z := by simpa [sw,z] using congrArg sw e
      subst x
      exact (Finset.mem_compl.mp hx) hz
    · intro x _ y _ e
      simpa [sw] using congrArg sw e
  have er := Finset.card_erase_add_one hz
  have size := Finset.card_add_card_compl A
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,mul_pow,← pow_add] at size
  change 2^(m+m) < A.card + A.card
  omega

private theorem twoKey_majority_extra {m : ℕ} {S : Finset (BF (2*(m+1)))}
    (hW : ∀ p, IsWire S (fun z => sort2 (m+1) z p))
    {i k : Fin 2} (ne : i ≠ k)
    (sl : SL (S.image (precomp (upd (pos i 0) false))))
    (A : Finset (Fin m → Bool × Bool)) (sub : A ⊆ orderedCols m)
    (large : 2^(m+m) < A.card + A.card) (extreme : (fun _ => (false,true)) ∈ A)
    (C : Finset (BF (2*(m+1))))
    (fixed : ∀ f ∈ C, ∀ x y : A,
      topPair (pos k 0) f (emb0 m (ofKeys fun a j => if a = i then (x.val j).2 else (x.val j).1)) =
      topPair (pos k 0) f (emb0 m (ofKeys fun a j => if a = i then (y.val j).2 else (y.val j).1))) :
    let T := S.image (precomp (upd (pos i 0) false))
    let D := topDependent T (pos k 0)
    m ≤ ((D.filter fun f => ¬IsLowClass m i f) \ C).card := by
  intro T D
  let t : Fin (2*(m+1)) := pos k 0
  let Z (x : A) : Fin (2*m) → Bool :=
    ofKeys fun a j => if a = i then (x.val j).2 else (x.val j).1
  let X := fun x => emb0 m (Z x)
  have inv (x) : val (key (Z x) k) ≤ val (key (Z x) i) := by
    simpa [Z,key,ne.symm] using (Finset.mem_filter.mp (sub x.property)).2
  let F (r : Fin 2) (j : Fin m) := precomp (upd (pos i 0) false)
    (fun z => sort2 (m+1) z (pos r j.succ))
  have pair (r j x) : topPair t (F r j) (X x) =
      (Z x (pos (Equiv.swap 0 k r) j), Z x (pos (Equiv.swap 0 i r) j)) := by
    have ei : upd (pos i 0) false (X x) = X x := upd_eq_self (by simp [X])
    have ek : upd t false (X x) = X x := upd_eq_self (by simp [t,X])
    let y := upd (pos i 0) false (upd t true (X x))
    have lt : val (key y i) < val (key y k) :=
      val_key_lt (by simp [y]) (by simp [y,t,upd,pos_eq_iff,ne.symm])
    simp only [topPair,F,precomp,ek,ei]
    change (sort2 (m+1) (emb0 m (Z x)) _,sort2 (m+1) y _) = _
    rw [sort2_emb0,sort2_keyFirst ne (inv x),sort2_keyFirst ne.symm lt.le]
    simp [keyFirst,key,y,t,X,upd,pos_eq_iff]
  have col (r j x y) : topPair t (norm (F r j)) (X x) =
      topPair t (norm (F r j)) (X y) ↔ x.val j = y.val j := by
    rw [pair_norm,pair,pair]
    fin_cases i <;> fin_cases k <;> fin_cases r <;>
      simp [Z,Prod.ext_iff,and_comm] at ne ⊢
  let E := (D.filter fun f => ¬IsLowClass m i f) \ C
  suffices bound : Fintype.card A ≤ 2^(Fintype.card (Fin m) + E.card) by
    rw [Fintype.card_coe,Fintype.card_fin] at bound
    have lt : 2^(m+m) < 2^(m+E.card+1) := by rw [pow_succ]; omega
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp lt
    change m ≤ E.card
    omega
  apply topPair_capacity sl t Subtype.val Subtype.val_injective X E
  · intro f hf hn
    by_cases hc : f ∈ C
    · exact Or.inl (fixed f hc)
    have low : IsLowClass m i f := by
      by_contra n
      exact hn (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hf,n⟩,hc⟩)
    obtain ⟨r,j,rfl⟩ := low
    exact Or.inr ⟨j,col r j⟩
  intro j
  have fm : F 0 j ∈ T := Finset.mem_image_of_mem _ ((hW _).resolve_left
    (fun h => sort2_out_nontriv _ (atom_triv h)))
  have nf : ¬Triv (F 0 j) := by
    intro h
    have e : precomp (emb0 m) (F 0 j) = fun z => sort2 m z (pos 0 j) := by
      funext z
      have ez : upd (pos i 0) false (emb0 m z) = emb0 m z := upd_eq_self (by simp)
      simp only [precomp,F,ez,sort2_emb0]
    have hh := triv_cmp _ (emb0_atom _) h
    rw [e] at hh
    exact sort2_out_nontriv _ hh
  refine ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ fm,fun h => nf (triv_norm.mp h),?_⟩,col 0 j⟩
  intro h
  have hd : IndepOf t (F 0 j) := by
    rcases norm_cases (F 0 j) with e | e <;> simpa [e,IndepOf,t] using h
  let x : A := ⟨fun _ => (false,true),extreme⟩
  have eq := pair 0 j x
  simp only [topPair,show ∀ z c, F 0 j (upd t c z) = F 0 j z from hd] at eq
  fin_cases i <;> fin_cases k <;> simp [Z,x] at ne eq

theorem twoKey_unconditional_extra {m : ℕ} {S : Finset (BF (2*(m+1)))}
    (hW : ∀ p, IsWire S (fun z => sort2 (m+1) z p))
    {i k : Fin 2} (ne : i ≠ k)
    (sl : SL (S.image (precomp (upd (pos i 0) false)))) :
    let T := S.image (precomp (upd (pos i 0) false))
    let D := topDependent T (pos k 0)
    m ≤ (D.filter fun f => ¬IsLowClass m i f).card := by
  simpa using twoKey_majority_extra hW ne sl (orderedCols m) (Finset.Subset.refl _)
    (orderedCols_large m) (by simp [orderedCols,val_const_false]) ∅ (by simp)

/-- No masking or size hypothesis is needed for the dependent class count. -/
theorem twoKey_dependent_three {m : ℕ} {S : Finset (BF (2*(m+1)))}
    (hW : ∀ p, IsWire S (fun z => sort2 (m+1) z p))
    {i k : Fin 2} (ne : i ≠ k)
    (sl : SL (S.image (precomp (upd (pos i 0) false)))) :
    3*m ≤ (topDependent (S.image (precomp (upd (pos i 0) false))) (pos k 0)).card := by
  let D := topDependent (S.image (precomp (upd (pos i 0) false))) (pos k 0)
  have outputs := Finset.card_le_card (twoKey_dependent_outputs hW ne)
  rw [card_outClasses_sort2] at outputs
  have lo : 2*m ≤ (D.filter (IsLowClass m i)).card := outputs.trans Finset.card_image_le
  have extra : m ≤ (D.filter fun f => ¬IsLowClass m i f).card := twoKey_unconditional_extra hW ne sl
  have split : (D.filter (IsLowClass m i)).card +
      (D.filter fun f => ¬IsLowClass m i f).card = D.card := Finset.card_filter_add_card_filter_not _
  change 3*m ≤ D.card
  omega

theorem twoKey_erase_extra_lower {w : ℕ} {S : Finset (BF (2*(w+3)))}
    (hW : ∀ p, IsWire S (fun z => sort2 (w+3) z p))
    {i k : Fin 2} (ne : i ≠ k) {g : BF (2*(w+3))}
    (sl : SL (S.image (precomp (upd (pos i 0) false)))) :
    let T := S.image (precomp (upd (pos i 0) false))
    let D := topDependent T (pos k 0)
    w+1 ≤ ((D.filter fun f => ¬IsLowClass (w+2) i f).erase (norm g)).card := by
  intro T D
  have lower := twoKey_unconditional_extra hW ne sl
  let E := D.filter fun f => ¬IsLowClass (w+2) i f
  have le : E.card ≤ (E.erase (norm g)).card + 1 := by
    by_cases hmem : norm g ∈ E
    · exact (Finset.card_erase_add_one hmem).symm.le
    simp [Finset.erase_eq_of_notMem hmem]
  change w+2 ≤ E.card at lower
  change w+1 ≤ (E.erase (norm g)).card
  omega

set_option linter.unusedVariables false in
theorem twoKey_extra_lower {w : ℕ} {S : Finset (BF (2*(w+3)))}
    (hW : ∀ p, IsWire S (fun z => sort2 (w+3) z p))
    {i k : Fin 2} (ne : i ≠ k) {g h : BF (2*(w+3))}
    (hi : IndepOf (pos k 0) h)
    (th : ∀ f ∈ S.image (precomp (upd (pos i 0) false)), ¬Triv f → Mask.Thru (pos k 0) g f)
    {op : Bool → Bool → Bool} (gate : g = fun x => op (x (pos k 0)) (h x))
    (pass : op false = id ∨ op false = not) (fixed : op true false = op true true)
    (sl : SL (S.image (precomp (upd (pos i 0) false)))) :
    let T := S.image (precomp (upd (pos i 0) false))
    let D := topDependent T (pos k 0)
    w+1 ≤ ((D.filter fun f => ¬IsLowClass (w+2) i f).erase (norm g)).card := by
  exact twoKey_erase_extra_lower (g := g) hW ne sl

/-- At low width at least four, opposite constant-row masks cannot share
their parent under the tight first-side budget. -/
theorem twoKey_no_shared_wide {w : ℕ} {S : Finset (BF (2*(w+3)))}
    (hW : ∀ p, IsWire S (fun z => sort2 (w+3) z p))
    {i k : Fin 2} (ne : i ≠ k) {g h : BF (2*(w+3))}
    (hg : g ∈ S.image (precomp (upd (pos i 0) false))) (nt : ¬Triv g)
    (hi : IndepOf (pos k 0) h)
    (th : ∀ f ∈ S.image (precomp (upd (pos i 0) false)), ¬Triv f → Mask.Thru (pos k 0) g f)
    {op : Bool → Bool → Bool} (gate : g = fun x => op (x (pos k 0)) (h x))
    (pass : op false = id ∨ op false = not) (fixed : op true false = op true true)
    {g' h' : BF (2*(w+3))}
    (th' : ∀ f ∈ S.image (precomp (upd (pos k 0) false)), ¬Triv f → Mask.Thru (pos i 0) g' f)
    {op' : Bool → Bool → Bool} (gate' : g' = fun x => op' (x (pos i 0)) (h' x))
    (pass' : op' false = id ∨ op' false = not) (fixed' : op' true false = op' true true)
    (hw : IsWire (S.image (precomp (upd (pos i 0) false))) h)
    (dep : ¬IndepOf (pos k 0) g)
    (sl : SL (S.image (precomp (upd (pos i 0) false))))
    (tight : N ((S.image (precomp (upd (pos i 0) false))).image
      (precomp (upd (pos k 0) false))) + 1 = N (S.image (precomp (upd (pos i 0) false))))
    (wide : 4 ≤ w+2) (cap : N (S.image (precomp (upd (pos i 0) false))) ≤ 4*(w+2)+1) :
    norm (precomp (emb0 (w+2)) h) ≠ norm (precomp (emb0 (w+2)) h') := by
  intro he
  have lo := twoKey_erase_extra_lower (g := g) hW ne sl
  have up := twoKey_shared_dependent_budget hW ne hg nt hi th gate pass fixed
    th' gate' pass' fixed' he hw dep sl tight cap
  exact absurd (lo.trans up) (by omega)

/-- With one-class loss the independent input of a strict mask has a small
derivation on the low cube. No condition on the true row is needed. -/
theorem twoKey_parent_small {m : ℕ} {S : Finset (BF (2*(m+1)))}
    (hW : ∀ p, IsWire S (fun z => sort2 (m+1) z p))
    {i k : Fin 2} (ne : i ≠ k) {g h : BF (2*(m+1))}
    (hg : g ∈ S.image (precomp (upd (pos i 0) false))) (nt : ¬Triv g)
    (hw : IsWire (S.image (precomp (upd (pos i 0) false))) h)
    (dep : ¬IndepOf (pos k 0) g) (hi : IndepOf (pos k 0) h)
    {op : Bool → Bool → Bool} (gate : g = fun x => op (x (pos k 0)) (h x))
    (pass : op false = id ∨ op false = not)
    (sl : SL (S.image (precomp (upd (pos i 0) false))))
    (tight : N ((S.image (precomp (upd (pos i 0) false))).image
      (precomp (upd (pos k 0) false))) + 1 = N (S.image (precomp (upd (pos i 0) false)))) :
    ∃ U ⊆ S.image (precomp (emb0 m)), SL U ∧
      N U + 3*m ≤ N (S.image (precomp (upd (pos i 0) false))) ∧
      (Triv (precomp (emb0 m) h) ∨ norm (precomp (emb0 m) h) ∈ U.image norm) := by
  have lo := twoKey_dependent_three hW ne sl
  let T := S.image (precomp (upd (pos i 0) false))
  by_cases ht : Triv (precomp (emb0 m) h)
  · have b := independent_add_dependent (t := pos k 0) (Finset.empty_subset T) (by simp)
    exact ⟨∅,Finset.empty_subset _,.empty,(Nat.add_le_add_left lo _).trans b,Or.inl ht⟩
  let e := emb0 m
  let u := upd (pos k 0 : Fin (2*(m+1))) false
  have eq : norm (precomp e (precomp u g)) = norm (precomp e h) := by
    have a : precomp e (precomp u g) = fun z => op false (h (e z)) := by
      funext z
      have ez : u (e z) = e z := upd_eq_self (by simp [e])
      simp only [precomp,gate,ez,e,emb0_zero]
    rw [a]
    rcases pass with p | p
    · rw [p]; rfl
    · rw [p]; exact norm_not _
  have live : ¬Triv (precomp u g) := fun H => ht ((triv_congr eq).mp (triv_cmp e (emb0_atom _) H))
  obtain ⟨A,sub,sa,all,mem⟩ := tight_mask_prefix sl hg nt dep hw hi gate live tight
  obtain ⟨f,hf,ef⟩ := Finset.mem_image.mp mem
  refine ⟨A.image (precomp e),?_,sl_cmp e (emb0_atom _) sa,
    (Nat.add_le_add (N_cmp_le e (emb0_atom _) A) lo).trans (independent_add_dependent sub all),
    Or.inr (Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem _ hf,(cmp_congr e ef).trans eq⟩)⟩
  intro y hy
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (sub ha)
  refine Finset.mem_image.mpr ⟨v,hv,?_⟩
  funext z
  have ez : upd (pos i 0) false (e z) = e z := upd_eq_self (by simp [e])
  change v (e z) = v (upd (pos i 0) false (e z))
  rw [ez]

/-- Every exact two-key node admits a mask whose independent input ignores
all but at most m+2 low coordinates. -/
theorem twoKey_exact_small_parent {w : ℕ} {S : Finset (BF (2*(w+3)))}
    (hs : SL S) (hW : ∀ p, IsWire S (fun z => sort2 (w+3) z p)) (cap : N S ≤ 4*(w+3)) :
    ∃ i k : Fin 2, i ≠ k ∧
      let T := S.image (precomp (upd (pos i 0) false))
      let t : Fin (2*(w+3)) := pos k 0
      N T = 4*(w+2)+1 ∧
      ∃ g ∈ T, ∃ (op : Bool → Bool → Bool) (h : BF (2*(w+3))), IsWire T h ∧ IndepOf t h ∧
        g = (fun z => op (z t) (h z)) ∧ ¬Triv g ∧ ¬IndepOf t g ∧
        (∀ f ∈ T, ¬Triv f → Mask.Thru t g f) ∧ (op false = id ∨ op false = not) ∧
        ∃ D : Finset (Fin (2*(w+2))), D.card ≤ (w+2)+2 ∧
          ∀ p ∉ D, IndepOf p (precomp (emb0 (w+2)) h) := by
  obtain ⟨a,b,ha,hb,ne,n,n',hm⟩ := twoKey_exact_strict_mask hs hW cap
  obtain ⟨i,rfl⟩ : ∃ i : Fin 2, a = pos i 0 := by rcases ha with h | h <;> exact ⟨_,h⟩
  obtain ⟨k,rfl⟩ : ∃ k : Fin 2, b = pos k 0 := by rcases hb with h | h <;> exact ⟨_,h⟩
  have ik : i ≠ k := by intro e; subst k; contradiction
  obtain ⟨g,hg,op,h,hw,hi,gate,nt,dep,th,pass⟩ := hm
  refine ⟨i,k,ik,n,g,hg,op,h,hw,hi,gate,nt,dep,th,pass,?_⟩
  obtain ⟨U,_,su,cost,mem⟩ := twoKey_parent_small hW ik hg nt hw dep hi gate pass
    (sl_cmp _ (upd_atom _ _) hs) (by rw [n,n'])
  let f := precomp (emb0 (w+2)) h
  obtain ⟨D,d,p⟩ := sl_target_support su {norm f} (by
    intro q hq
    rw [Finset.mem_singleton.mp hq]
    exact mem.imp_left triv_norm.mpr)
  rw [Finset.card_singleton] at d
  refine ⟨D,by omega,?_⟩
  intro q hq
  have hq' := p q hq _ (Finset.mem_singleton_self _)
  change IndepOf q f
  rcases norm_cases f with e | e <;> simpa [e,IndepOf] using hq'

/-- Two distinct literals, either of which admits a tie, suffice for a
strict majority when all strictly ordered columns are admitted. -/
theorem ordered_majority {m : ℕ} (P : (Fin m → Bool × Bool) → Prop) [DecidablePred P]
    (strict : ∀ x, val (fun j => (x j).1) < val (fun j => (x j).2) → P x)
    {j l : Fin m} {a b : Bool} (diff : (j,a) ≠ (l,b))
    (ties : ∀ u : Fin m → Bool, u j = a ∨ u l = b → P (fun r => (u r,u r))) :
    let A := Finset.univ.filter P
    2^(m+m) < A.card + A.card := by
  intro A
  let L (x : Fin m → Bool × Bool) := fun r => (x r).1
  let R (x : Fin m → Bool × Bool) := fun r => (x r).2
  let s := fun x => if L x = R x then (fun r => (!(L x r),!(L x r)))
    else (fun r => (R x r,L x r))
  have inv (x) : s (s x) = x := by
    by_cases h : L x = R x
    · have e (r) : (x r).1 = (x r).2 := congrFun h r
      rw [show s x = _ from ite_eq_left h]; funext r; simp [s,L,R,Prod.ext_iff,e]
    · have hn : R x ≠ L x := Ne.symm h
      simp [s,h,show (fun r => (R x r,L x r).1) ≠ (fun r => (R x r,L x r).2) from hn,L,R] at *
  let u : Fin m → Bool := fun r => if r = j then a else !b
  let z := fun r => (u r,u r)
  have hz : z ∈ A := by simp [A,show P z from ties u (Or.inl (by simp [u]))]
  have hs : P (s z) := by
    change (if L z = R z then _ else _) |> P
    rw [ite_eq_left (show L z = R z from rfl)]
    apply ties (fun r => !u r)
    right
    by_cases e : l = j
    · subst l; simp at diff; cases a <;> cases b <;> simp_all [u]
    simp [u,e]
  have le : Aᶜ.card ≤ (A.erase z).card := by
    apply Finset.card_le_card_of_injOn s
    · intro x hx
      have np : ¬ P x := by simpa [A] using hx
      refine Finset.mem_erase.mpr ⟨fun e => np (by rw [← inv x,e]; exact hs),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
      by_cases h : L x = R x
      · have e : (fun r => (L x r,L x r)) = x := by
          funext r; exact Prod.ext rfl (congrFun h r)
        have d : L x j ≠ a := fun eq => np (e ▸ ties (L x) (Or.inl eq))
        unfold s
        rw [ite_eq_left h]
        exact ties (fun r => !L x r) (Or.inl (by cases a <;> simp_all))
      unfold s
      rw [ite_eq_right h]
      apply strict
      exact lt_of_le_of_ne (le_of_not_gt (fun hn => np (strict x hn))) (fun eq => h (val_injective eq.symm))
    · exact (Function.LeftInverse.injective inv).injOn
  have er := Finset.card_erase_add_one hz
  have size := Finset.card_add_card_compl A
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,mul_pow,← pow_add] at size
  omega

private theorem maj_mono : ∀ {w : ℕ} {u v : Fin w → Bool},
    (∀ i, (u i).toNat ≤ (v i).toNat) → val u ≤ val v
  | 0, _, _, _ => by rfl
  | w + 1, u, v, h => by
    have hi := maj_mono (u := fun i : Fin w => u i.castSucc)
      (v := fun i : Fin w => v i.castSucc) (fun i => h i.castSucc)
    have hl := h (Fin.last w)
    simp only [val]
    omega

/-- On a tie, an ignored bit can force a strict inversion whenever it
can be raised in key i or lowered in key k. -/
theorem ignored_tie {m : ℕ} {i k r : Fin 2} (ne : i ≠ k) {f : BF (2*m)} {b : Bool}
    (hb : ∀ z, val (key z k) < val (key z i) → f z = b)
    {j : Fin m} (hi : IndepOf (pos r j) f) (u : Fin m → Bool)
    (hu : u j = decide (r = k)) : f (ofKeys (fun _ => u)) = b := by
  let z : Fin (2*m) → Bool := ofKeys (fun _ => u)
  rw [← hi z (decide (r = i))]
  apply hb
  apply lt_of_le_of_ne
  · apply maj_mono
    intro t
    have hr : r = i ∨ r = k := by omega
    rcases hr with rfl | rfl <;> by_cases e : t = j <;>
      simp [z,key,upd,pos_eq_iff,ne,ne.symm,e]; cases u j <;> decide
  intro eq
  have h := congrFun (val_injective eq) j
  have hr : r = i ∨ r = k := by omega
  rcases hr with rfl | rfl <;> simp [z,key,upd,pos_eq_iff,ne,ne.symm,hu] at h

theorem inversion_majority {m : ℕ} {i k : Fin 2} (ne : i ≠ k) {f : BF (2*m)} {b : Bool}
    (hb : ∀ z, val (key z k) < val (key z i) → f z = b)
    {p q : Fin (2*m)} (pq : p ≠ q) (hp : IndepOf p f) (hq : IndepOf q f) :
    let A := Finset.univ.filter fun x : Fin m → Bool × Bool =>
      val (fun j => (x j).1) ≤ val (fun j => (x j).2) ∧
      f (ofKeys fun a j => if a = i then (x j).2 else (x j).1) = b
    2^(m+m) < A.card + A.card := by
  obtain ⟨r,j,rfl⟩ := pos_surjective p
  obtain ⟨s,l,rfl⟩ := pos_surjective q
  apply ordered_majority _ _ (j := j) (l := l) (a := decide (r = k)) (b := decide (s = k))
  · intro he
    have e := congrArg Prod.snd he
    have ej : j = l := congrArg Prod.fst he
    subst l
    change decide (r = k) = decide (s = k) at e
    simp at e
    exact pq (by rw [show r = s by omega])
  · intro u h
    simp only [ite_self,le_refl,true_and]
    exact h.elim (ignored_tie ne hb hp u) (ignored_tie ne hb hq u)
  · intro x h
    refine ⟨h.le,hb _ ?_⟩
    simpa [key,ne.symm] using h

theorem twoKey_constant_three_add_one {w : ℕ} {S : Finset (BF (2*(w+3)))}
    (hW : ∀ p, IsWire S (fun z => sort2 (w+3) z p))
    {i k : Fin 2} (ne : i ≠ k) {g h : BF (2*(w+3))}
    (hi : IndepOf (pos k 0) h)
    (th : ∀ f ∈ S.image (precomp (upd (pos i 0) false)), ¬Triv f → Mask.Thru (pos k 0) g f)
    {op : Bool → Bool → Bool} (gate : g = fun x => op (x (pos k 0)) (h x))
    (pass : op false = id ∨ op false = not) (fixed : op true false = op true true)
    (hg : g ∈ S.image (precomp (upd (pos i 0) false))) (nt : ¬Triv g)
    (dep : ¬IndepOf (pos k 0) g)
    {p q : Fin (2*(w+2))} (pq : p ≠ q)
    (hp : IndepOf p (precomp (emb0 (w+2)) h)) (hq : IndepOf q (precomp (emb0 (w+2)) h))
    (sl : SL (S.image (precomp (upd (pos i 0) false)))) :
    3*(w+2)+1 ≤ (topDependent (S.image (precomp (upd (pos i 0) false))) (pos k 0)).card := by
  let D := topDependent (S.image (precomp (upd (pos i 0) false))) (pos k 0)
  obtain ⟨b,hb⟩ := twoKey_gate_parent hW ne th gate pass fixed
  let A := Finset.univ.filter fun x : Fin (w+2) → Bool × Bool =>
    val (fun j => (x j).1) ≤ val (fun j => (x j).2) ∧
    h (emb0 (w+2) (ofKeys fun a j => if a = i then (x j).2 else (x j).1)) = b
  have large : 2^((w+2)+(w+2)) < A.card + A.card :=
    inversion_majority ne (f := precomp (emb0 (w+2)) h) hb pq hp hq
  have sub : A ⊆ orderedCols (w+2) := fun x hx =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2.1⟩
  have extreme : (fun _ => (false,true)) ∈ A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,hb _ ?_⟩
    · simp [val_const_false]
    simp [ne.symm,val_const_false]
    exact val_pos (b := fun _ : Fin (w+2) => true) (j := 0) rfl
  have extra : (w+2) ≤ ((D.filter fun f => ¬IsLowClass (w+2) i f) \ {norm g}).card := by
    apply twoKey_majority_extra hW ne sl A sub large extreme
    intro f hf x y
    rw [Finset.mem_singleton.mp hf,pair_norm]
    have hx := (Finset.mem_filter.mp x.property).2.2
    have hy := (Finset.mem_filter.mp y.property).2.2
    simp only [topPair,gate,upd_same,hi _ _]
    rw [hx,hy]
  have outputs := Finset.card_le_card (twoKey_dependent_outputs hW ne)
  rw [card_outClasses_sort2] at outputs
  have lo : 2*(w+2) ≤ (D.filter (IsLowClass (w+2) i)).card := outputs.trans Finset.card_image_le
  have gm : norm g ∈ D.filter (fun f => ¬IsLowClass (w+2) i f) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hg,
      fun h => nt (triv_norm.mp h),fun h => dep ((norm_ignore g).mp h)⟩,?_⟩
    rintro ⟨r,j,e⟩
    have no := (Finset.mem_filter.mp (twoKey_parent_nonOut hW ne hg nt hi th gate pass fixed)).2.2
    apply no
    refine Finset.mem_image.mpr ⟨pos r j,Finset.mem_univ _,?_⟩
    have eq := cmp_congr (emb0 (w+2)) e
    have ez (z) : upd (pos i 0) false (emb0 (w+2) z) = emb0 (w+2) z := upd_eq_self (by simp)
    unfold precomp at eq
    simp only [gate,emb0_zero,ez,sort2_emb0] at eq
    rw [← eq]
    rcases pass with p | p
    · rw [p]; rfl
    · rw [p]; exact norm_not _
  have split : (D.filter (IsLowClass (w+2) i)).card +
      (D.filter fun f => ¬IsLowClass (w+2) i f).card = D.card := Finset.card_filter_add_card_filter_not _
  rw [Finset.sdiff_singleton_eq_erase] at extra
  have er := Finset.card_erase_add_one gm
  change 3*(w+2)+1 ≤ D.card
  omega

end SortVsCheck

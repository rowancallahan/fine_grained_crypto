module

public import SortVsCheck.AstraSlice
public import SortVsCheck.Cell33ThetaA
public import SortVsCheck.TwoKey
public import SortVsCheck.CheckerLower

@[expose] public section
namespace SortVsCheck.AstraSlice
open scoped Classical
open Theta

private theorem table_exists (f : Bool → Bool → Bool) :
    ∃ t : Fin 16, ∀ a b, eval t a b = f a b := by
  have h : ∀ u v x y : Bool, ∃ t : Fin 16, eval t false false = u ∧
      eval t false true = v ∧ eval t true false = x ∧ eval t true true = y := by decide +kernel
  obtain ⟨t,a,b,c,d⟩ := h (f false false) (f false true) (f true false) (f true true)
  exact ⟨t,by intro i j; cases i <;> cases j <;> assumption⟩

variable {w : ℕ} (j : Fin (w+2))

def sample (k : Fin 2) (i : Fin 3) (a b : Bool) : Fin (2*(w+2)) → Bool :=
  fun p => if p = pos 0 j then a else if p = pos 1 j then b else
    decide ((i = 0 ∧ p = pos (1-k) (0 : Fin (w+2))) ∨ (i = 1 ∧ p = pos k (0 : Fin (w+2))))

-- Same evaluation as PairReaders.sort2_unitKeys, without the circuit imports.
private theorem unit_sort {m : ℕ} (P : Fin 2 → Bool) (j : Fin m) :
    sort2 m (unitKeys P j) (pos 0 j) = (P 0 && P 1) ∧
      sort2 m (unitKeys P j) (pos 1 j) = (P 0 || P 1) := by
  have hP : ∀ t, unitKeys P j (pos t j) = P t := by intro t; simp [unitKeys]
  cases h0 : P 0 <;> cases h1 : P 1
  · have e0 := val_key_unitKeys_zero P j 0 h0
    have e1 := val_key_unitKeys_zero P j 1 h1
    rw [sort2_of_le (by omega)]; simp [hP, h0, h1]
  · have e0 := val_key_unitKeys_zero P j 0 h0
    have e1 := val_key_unitKeys_pos P j 1 h1
    rw [sort2_of_le (by omega)]; simp [hP, h0, h1]
  · have e0 := val_key_unitKeys_pos P j 0 h0
    have e1 := val_key_unitKeys_zero P j 1 h1
    have hlt : val (key (unitKeys P j) 1) < val (key (unitKeys P j) 0) := by omega
    rw [sort2_of_gt hlt 0 j, sort2_of_gt hlt 1 j]; simp [hP, h0, h1]
  · have hk : key (unitKeys P j) 0 = key (unitKeys P j) 1 := by
      funext j'; simp [key, unitKeys, h0, h1]
    rw [sort2_of_le (by rw [hk])]; simp [hP, h0, h1]

theorem sample_sort (hj : j ≠ 0) (k : Fin 2) (i : Fin 3) (a b : Bool) :
    sort2 (w+2) (sample j k i a b) (pos k j) = three (decide (k = 1)) i a b := by
  have e := Ne.symm hj
  have aligned (z : Fin (2*(w+2)) → Bool) (h : z (pos 0 0) = false) (h' : z (pos 1 0) = true) :=
    sort2_of_le (val_key_lt h h').le
  have swapped (z : Fin (2*(w+2)) → Bool) (h : z (pos 1 0) = false) (h' : z (pos 0 0) = true) :=
    sort2_of_gt (val_key_lt h h')
  fin_cases i
  · fin_cases k
    · rw [aligned _ (by simp [sample,pos_eq_iff,e]) (by simp [sample,pos_eq_iff,e])]
      simp [sample,three]
    · rw [swapped _ (by simp [sample,pos_eq_iff,e]) (by simp [sample,pos_eq_iff,e])]
      simp [sample,three]
  · fin_cases k
    · rw [swapped _ (by simp [sample,pos_eq_iff,e]) (by simp [sample,pos_eq_iff,e])]
      simp [sample,three,pos_eq_iff]
    · rw [aligned _ (by simp [sample,pos_eq_iff,e]) (by simp [sample,pos_eq_iff,e])]
      simp [sample,three,pos_eq_iff]
  · let P := fun r : Fin 2 => if r = 0 then a else b
    have eq : sample j k 2 a b = unitKeys P j := by
      funext p
      obtain ⟨r,l,rfl⟩ := pos_surjective p
      fin_cases r <;> simp [sample,unitKeys,P,pos_eq_iff,Bool.and_comm]
    change sort2 _ (sample j k 2 a b) _ = _
    rw [eq]
    obtain ⟨h0,h1⟩ := unit_sort P j
    fin_cases k
    · simpa [three,P] using h0
    · simpa [three,P] using h1

def reads (U V : ℕ → BF (2*(w+2))) (i : ℕ) : Prop :=
  ∃ (r : Fin 2) (b : Bool), U i = (fun z => xor b (z (pos r j))) ∨ V i = (fun z => xor b (z (pos r j)))

def literal (u : BF (2*(w+2))) : Prop :=
  ∃ (r : Fin 2) (b : Bool), u = (fun z => xor b (z (pos r j)))

variable {S : Finset (BF (2*(w+2)))} {n : ℕ} {g U V : ℕ → BF (2*(w+2))}
  {op : ℕ → Bool → Bool → Bool}

private theorem agree (D : Der S n g op U V) (k : Fin 2) (i : Fin 3) (a b c d : Bool)
    (l : ℕ) (lt : l < n)
    (hr : ∀ m ≤ l, reads j U V m →
      g m (sample j k i a b) = g m (sample j k i c d)) :
    g l (sample j k i a b) = g l (sample j k i c d) := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    by_cases h : reads j U V l
    · exact hr l le_rfl h
    have wire (u : BF (2*(w+2))) (hu : Triv u ∨ ∃ m < l, u = g m)
        (hn : ¬literal j u) : u (sample j k i a b) = u (sample j k i c d) := by
      rcases hu with (⟨_,rfl⟩ | ⟨p,v,rfl⟩) | ⟨m,hm,rfl⟩
      · rfl
      · have h0 : p ≠ pos 0 j := by rintro rfl; exact hn ⟨0,v,rfl⟩
        have h1 : p ≠ pos 1 j := by rintro rfl; exact hn ⟨1,v,rfl⟩
        simp [sample,h0,h1]
      exact ih m hm (hm.trans lt) fun r le => hr r (le.trans hm.le)
    rw [D.gate l lt]
    exact congrArg₂ (op l)
      (wire _ (D.wU l lt) (by rintro ⟨r,v,e⟩; exact h ⟨r,v,.inl e⟩))
      (wire _ (D.wV l lt) (by rintro ⟨r,v,e⟩; exact h ⟨r,v,.inr e⟩))

private theorem first_wire (D : Der S n g op U V) (k : Fin 2) (l : ℕ)
    (lt : l < n) (none : ∀ m < l, ¬reads j U V m)
    (u : BF (2*(w+2))) (hu : Triv u ∨ ∃ m < l, u = g m) :
    (∃ f : Bool → Bool → Bool, ∀ i a b, u (sample j k i a b) = f a b) ∨
    (∀ i a b c d, u (sample j k i a b) = u (sample j k i c d)) := by
  rcases hu with (⟨v,rfl⟩ | ⟨p,v,rfl⟩) | ⟨m,hm,rfl⟩
  · exact .inl ⟨fun _ _ => v,by intros; rfl⟩
  · by_cases h : p = pos 0 j
    · exact .inl ⟨fun a _ => xor v a,by intros; simp [sample,h]⟩
    by_cases h' : p = pos 1 j
    · exact .inl ⟨fun _ b => xor v b,by intros; simp [sample,h',pos_eq_iff]⟩
    right; intros; simp [sample,h,h']
  exact .inr fun i a b c d => agree j D k i a b c d m (hm.trans lt)
    fun r le h => False.elim (none r (le.trans_lt hm) h)

/-- Every prefix producing either output, optionally XORed with either bit,
contains two distinct readers of the non-top pair. The target may be negated. -/
theorem prefix_two (hj : j ≠ 0) (D : Der S n g op U V) (k r : Fin 2)
    (mask sign : Bool) {l : ℕ} (lt : l < n)
    (target : ∀ z, g l z = xor sign (xor (sort2 (w+2) z (pos k j)) (mask && z (pos r j)))) :
    ∃ u ≤ l, ∃ v ≤ l, u ≠ v ∧ reads j U V u ∧ reads j U V v := by
  by_contra! bad
  have factor : ∃ f : Bool → Bool → Bool, ∀ i a b c d, f a b = f c d →
      g l (sample j k i a b) = g l (sample j k i c d) := by
    by_cases ex : ∃ u ≤ l, reads j U V u
    · obtain ⟨u,ul,ru⟩ := ex
      have uniq (m) (ml : m ≤ l) (h : reads j U V m) : m = u := by
        by_contra ne
        exact bad m ml u ul ne h ru
      have none : ∀ m < u, ¬reads j U V m :=
        fun m mu h => mu.ne (uniq m (mu.le.trans ul) h)
      have un := ul.trans_lt lt
      suffices h : ∃ f : Bool → Bool → Bool, ∀ i a b c d, f a b = f c d →
          g u (sample j k i a b) = g u (sample j k i c d) by
        obtain ⟨f,hf⟩ := h
        refine ⟨f,fun i a b c d e => agree j D k i a b c d l lt ?_⟩
        intro m ml hm
        rw [uniq m ml hm]
        exact hf i a b c d e
      rw [D.gate u un]
      rcases first_wire j D k u un none _ (D.wU u un) with ⟨f,hf⟩ | hf <;>
        rcases first_wire j D k u un none _ (D.wV u un) with ⟨p,hp⟩ | hp
      · exact ⟨fun a b => op u (f a b) (p a b),by intros; simp only [hf,hp]; assumption⟩
      · exact ⟨f,fun i a b c d e => congrArg₂ _ ((hf i a b).trans (e.trans (hf i c d).symm)) (hp i a b c d)⟩
      · exact ⟨p,fun i a b c d e => congrArg₂ _ (hf i a b c d) ((hp i a b).trans (e.trans (hp i c d).symm))⟩
      · exact ⟨fun _ _ => false,fun i a b c d _ => congrArg₂ _ (hf i a b c d) (hp i a b c d)⟩
    exact ⟨fun _ _ => false,fun i a b c d _ => agree j D k i a b c d l lt
      fun m ml h => False.elim (ex ⟨m,ml,h⟩)⟩
  obtain ⟨f,hf⟩ := factor
  obtain ⟨t,ht⟩ := table_exists f
  obtain ⟨i,a,b,c,d,e,ne⟩ := two_slices (decide (k = 1)) (decide (r = 1)) mask t
  rw [ht,ht] at e
  have h := hf i a b c d e
  rw [target,target,sample_sort j hj,sample_sort j hj] at h
  apply ne
  fin_cases r <;> cases sign <;> simpa [sample,bit,pos_eq_iff] using h

/-- An earlier wire cannot represent the current gate, even up to a sign. -/
theorem no_unary {m : ℕ} {A : Finset (BF m)} {f X Y : ℕ → BF m}
    (D : Der A n f op X Y) {i : ℕ} (hi : i < n)
    {u : BF m} (hu : Triv u ∨ ∃ l < i, u = f l)
    (φ : Bool → Bool) (h : ∀ z, f i z = φ (u z)) : False := by
  have eq : norm (f i) = norm u := by
    have fe : f i = fun z => φ (u z) := funext h
    cases h0 : φ false <;> cases h1 : φ true
    · exact False.elim (D.nt i hi (.inl ⟨false,by rw [fe]; funext z; cases u z <;> simp_all⟩))
    · have e : f i = u := by funext z; rw [h]; cases u z <;> assumption
      rw [e]
    · have e : f i = fun z => !u z := by funext z; rw [h]; cases u z <;> assumption
      rw [e,norm_not]
    · exact False.elim (D.nt i hi (.inl ⟨true,by rw [fe]; funext z; cases u z <;> simp_all⟩))
  rcases hu with t | ⟨l,lt,rfl⟩
  · exact D.nt i hi ((triv_congr eq).mpr t)
  have ln := lt.trans hi
  rw [norm_eq_self (D.z0 i hi),norm_eq_self (D.z0 l ln)] at eq
  exact lt.ne (D.inj l ln i hi eq.symm)

theorem der_essential {m : ℕ} {A : Finset (BF m)} {f X Y : ℕ → BF m}
    (D : Der A n f op X Y) {i : ℕ} (hi : i < n) :
    (∃ b, op i false b ≠ op i true b) ∧ (∃ a, op i a false ≠ op i a true) := by
  constructor
  · by_contra! h
    apply no_unary D hi (D.wV i hi) (op i false)
    intro z
    rw [D.gate i hi]
    dsimp only
    cases X i z <;> simp [h]
  · by_contra! h
    apply no_unary D hi (D.wU i hi) (fun a => op i a false)
    intro z
    rw [D.gate i hi]
    dsimp only
    cases Y i z <;> simp [h]

end SortVsCheck.AstraSlice

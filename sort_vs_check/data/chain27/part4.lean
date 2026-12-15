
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

end Chain27
end SortVsCheck

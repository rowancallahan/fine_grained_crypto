module

public import SortVsCheck.Margins
public import SortVsCheck.Reduction
public import Cslib.Computability.Circuit.Composition
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Converse reduction: a checker yields a sorter

Basis: all 2-input gates (`B2`), size = gate count.

* `sorter_of_checker_two`: from a checker for two `w`-bit keys, a sorter with `4 * w` more gates.
* `two_key_sandwich`: for two keys, minimal checker size `+ 1 ≤` every sorter size, and some
  sorter has size `≤` minimal checker size `+ 4 * w`.
* `comparator_of_checker`: an `n`-key checker (`n ≥ 2`) gives a comparator of two keys of the
  same size (feed the keys `a, b, b, …, b`).
* `sorter_of_checker`: from an `n`-key checker `K`, a sorter of size
  `≤ n * (n - 1) / 2 * (K.size + 4 * w)` (bubble sort with compare-and-swap modules).
-/

@[expose] public section

namespace SortVsCheck
open Cslib.Circuits

/-! ## Two general facts about `Synthesis` -/

/-- The sources stay available. -/
theorem synth_keep {σ : Signature} {I : Interpretation σ Bool} {N : ℕ}
    {s t : Set ((Fin N → Bool) → Bool)} {a : ℕ}
    (h : Synthesis I s t a) : Synthesis I s (s ∪ t) a := by
  intro g p hp
  obtain ⟨g₂, q, hq, hkeep, hout⟩ := h g p hp
  exact ⟨g₂, q, hq, hkeep, Set.union_subset (hp.trans hkeep) hout⟩

/-- **Instantiation.** A program `q` on `k` inputs can be run on any `k` available functions,
at the cost of its gates. -/
theorem synth_of_program {σ : Signature} {I : Interpretation σ Bool} {N k g : ℕ}
    (q : Program σ k g) (wq : Wire k g) {s : Set ((Fin N → Bool) → Bool)}
    (args : Fin k → (Fin N → Bool) → Bool) (hargs : ∀ i, args i ∈ s) :
    Synthesis I s {fun x => q.trace I (fun i => args i x) wq} g := by
  intro g₁ p hp
  choose feed hfeed using fun i => mem_available.mp (hp (hargs i))
  refine ⟨g₁ + g, p.append feed q, le_rfl, ?_, ?_⟩
  · intro f hf
    obtain ⟨w', hw'⟩ := mem_available.mp hf
    exact mem_available.mpr ⟨w'.castAdd g, fun x =>
      (Program.trace_append_castAdd p feed I x q w').trans (hw' x)⟩
  · rintro _ rfl
    refine mem_available.mpr ⟨Program.appendedWire feed wq, fun x => ?_⟩
    rw [Program.trace_append_appendedWire]
    congr 1
    funext i
    exact hfeed i x

/-! ## The conditional swap: 4 gates per bit -/

/-- Low output bit of the swap: `a` if `c`, else `b`. -/
def swapLo (a b c : Bool) : Bool := xor a (xor a b && !c)

/-- High output bit of the swap: `b` if `c`, else `a`. -/
def swapHi (a b c : Bool) : Bool := xor b (xor a b && !c)

theorem swapLo_true (a b : Bool) : swapLo a b true = a := by cases a <;> cases b <;> rfl
theorem swapLo_false (a b : Bool) : swapLo a b false = b := by cases a <;> cases b <;> rfl
theorem swapHi_true (a b : Bool) : swapHi a b true = b := by cases a <;> cases b <;> rfl
theorem swapHi_false (a b : Bool) : swapHi a b false = a := by cases a <;> cases b <;> rfl

theorem swap1_synth {N : ℕ} {s : Set ((Fin N → Bool) → Bool)} (u v c : (Fin N → Bool) → Bool)
    (hu : u ∈ s) (hv : v ∈ s) (hc : c ∈ s) :
    Synthesis B2 s ({fun x => swapLo (u x) (v x) (c x)} ∪ {fun x => swapHi (u x) (v x) (c x)})
      4 := by
  have hd := (Synthesis.of_mem hu).combine (Synthesis.of_mem hv) (b2_gate u v xor)
  have ht := hd.combine (Synthesis.of_mem hc) (b2_gate _ c (fun d s => d && !s))
  let t : (Fin N → Bool) → Bool := fun x => xor (u x) (v x) && !c x
  have hlo : Synthesis B2 (s ∪ {t}) {fun x => xor (u x) (t x)} (0 + 0 + 1) :=
    (Synthesis.of_mem (Or.inl hu)).combine (Synthesis.of_mem (Or.inr rfl)) (b2_gate u t xor)
  have hhi : Synthesis B2 (s ∪ {t}) {fun x => xor (v x) (t x)} (0 + 0 + 1) :=
    (Synthesis.of_mem (Or.inl hv)).combine (Synthesis.of_mem (Or.inr rfl)) (b2_gate v t xor)
  exact (ht.trans (hlo.union hhi)).mono subset_rfl subset_rfl (by norm_num)

theorem swap_synth {N w : ℕ} {s : Set ((Fin N → Bool) → Bool)}
    (u v : Fin w → (Fin N → Bool) → Bool) (c : (Fin N → Bool) → Bool)
    (hu : ∀ b, u b ∈ s) (hv : ∀ b, v b ∈ s) (hc : c ∈ s) :
    Synthesis B2 s (⋃ b : Fin w, ({fun x => swapLo (u b x) (v b x) (c x)} ∪
      {fun x => swapHi (u b x) (v b x) (c x)})) (4 * w) :=
  (Synthesis.iUnion _ (fun _ : Fin w => 4)
    (fun b => swap1_synth (u b) (v b) c (hu b) (hv b) hc)).mono subset_rfl subset_rfl
    (by simp [mul_comm])

/-! ## Part 1: two keys -/

/-- **A two-key checker yields a two-key sorter** with `4 * w` more gates. -/
theorem sorter_of_checker_two {w : ℕ} (K : Circuit (fullSignature 2 Bool) (2 * w) 1)
    (hK : ChecksSorted B2 K) :
    ∃ S : Circuit (fullSignature 2 Bool) (2 * w) (2 * w), Sorts B2 S ∧ S.size ≤ K.size + 4 * w := by
  let c : (Fin (2 * w) → Bool) → Bool := fun x => K.eval B2 x 0
  have hc : c ∈ available B2 K.program := mem_available.mpr ⟨K.outputs 0, fun x => rfl⟩
  have hcx : ∀ x, c x = decide (val (key x 0) ≤ val (key x 1)) := by
    intro x
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    change K.eval B2 x 0 = true ↔ _
    rw [hK x]
    simp [SortedKeys, Fin.forall_fin_two]
  have hsw := swap_synth (s := available B2 K.program)
    (fun b x => x (pos (0 : Fin 2) b)) (fun b x => x (pos (1 : Fin 2) b)) c
    (fun b => inputs_subset_available _ ⟨_, rfl⟩) (fun b => inputs_subset_available _ ⟨_, rfl⟩) hc
  obtain ⟨g₂, p₂, hg, -, hout⟩ := hsw _ K.program subset_rfl
  have hmem : ∀ p : Fin (2 * w), (fun x => sort2 w x p) ∈ available B2 p₂ := by
    intro p
    obtain ⟨a, b, rfl⟩ := pos_surjective p
    apply hout
    refine Set.mem_iUnion.mpr ⟨b, ?_⟩
    fin_cases a
    · refine Or.inl ?_
      change _ = _
      funext x
      by_cases h : val (key x 0) ≤ val (key x 1)
      · rw [hcx, decide_eq_true h, swapLo_true, sort2_of_le h]
        rfl
      · rw [hcx, decide_eq_false h, swapLo_false, sort2_of_gt (not_le.mp h)]
        simp
    · refine Or.inr ?_
      change _ = _
      funext x
      by_cases h : val (key x 0) ≤ val (key x 1)
      · rw [hcx, decide_eq_true h, swapHi_true, sort2_of_le h]
        rfl
      · rw [hcx, decide_eq_false h, swapHi_false, sort2_of_gt (not_le.mp h)]
        simp
  choose wires hw using fun p => mem_available.mp (hmem p)
  refine ⟨⟨p₂, wires⟩, fun x => ?_, ?_⟩
  · have e : Circuit.eval ⟨p₂, wires⟩ B2 x = sort2 w x := funext fun p => hw p x
    rw [e]
    exact ⟨sort2_rearrangement w x, sort2_sorted w x⟩
  · change g₂ ≤ _
    have : K.size = _ := rfl
    omega

/-- **Two keys: sorting and checking differ by between `1` and `4 * w` gates.** There is a
checker `K` of minimal size such that every sorter has at least one more gate than `K`, and some
sorter has at most `4 * w` more gates than `K`. -/
theorem two_key_sandwich {w : ℕ} (hw : 1 ≤ w) :
    ∃ K : Circuit (fullSignature 2 Bool) (2 * w) 1, ChecksSorted B2 K ∧
      (∀ K' : Circuit (fullSignature 2 Bool) (2 * w) 1, ChecksSorted B2 K' → K.size ≤ K'.size) ∧
      (∀ S : Circuit (fullSignature 2 Bool) (2 * w) (2 * w), Sorts B2 S → K.size + 1 ≤ S.size) ∧
      ∃ S : Circuit (fullSignature 2 Bool) (2 * w) (2 * w), Sorts B2 S ∧
        S.size ≤ K.size + 4 * w := by
  classical
  obtain ⟨K₀, hK₀, hs₀⟩ := exists_checker_B2 (n := 2) (w := w) le_rfl hw
  have hex : ∃ m, ∃ K : Circuit (fullSignature 2 Bool) (2 * w) 1, ChecksSorted B2 K ∧ K.size = m :=
    ⟨_, K₀, hK₀, rfl⟩
  obtain ⟨K, hK, hKm⟩ := Nat.find_spec hex
  have hmin : ∀ K' : Circuit (fullSignature 2 Bool) (2 * w) 1, ChecksSorted B2 K' →
      K.size ≤ K'.size := fun K' hK' => hKm ▸ Nat.find_min' hex ⟨K', hK', rfl⟩
  refine ⟨K, hK, hmin, fun S hS => ?_, sorter_of_checker_two K hK⟩
  have h1 := many_key_lower_bound 2 w le_rfl hw S hS
  have h2 := hmin K₀ hK₀
  omega

/-- Both directions for two keys, for arbitrary circuits: any sorter has more gates than a
smallest checker, and any checker extends to a sorter with `4 * w` more gates. -/
theorem two_key_sorter_vs_checker {w : ℕ} (hw : 1 ≤ w) :
    (∃ K : Circuit (fullSignature 2 Bool) (2 * w) 1, ChecksSorted B2 K ∧
      ∀ S : Circuit (fullSignature 2 Bool) (2 * w) (2 * w), Sorts B2 S → K.size + 1 ≤ S.size) ∧
    (∀ K : Circuit (fullSignature 2 Bool) (2 * w) 1, ChecksSorted B2 K →
      ∃ S : Circuit (fullSignature 2 Bool) (2 * w) (2 * w), Sorts B2 S ∧
        S.size ≤ K.size + 4 * w) :=
  ⟨margin_two_key hw, fun K hK => sorter_of_checker_two K hK⟩

/-! ## Part 2: `n` keys -/

/-- An `n`-key checker (`n ≥ 2`) run on the keys `u, v, v, …, v` compares `u` with `v`. -/
theorem checker_eval_pair {n w : ℕ} (hn : 2 ≤ n) (K : Circuit (fullSignature 2 Bool) (n * w) 1)
    (hK : ChecksSorted B2 K) (u v : Fin w → Bool) :
    K.eval B2 (ofKeys fun a : Fin n => if a.val = 0 then u else v) 0 =
      decide (val u ≤ val v) := by
  rw [Bool.eq_iff_iff, hK, decide_eq_true_iff]
  unfold SortedKeys
  simp only [key_ofKeys]
  constructor
  · intro h
    simpa using h ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.le_def])
  · intro h a b hab
    have hab' : a.val ≤ b.val := hab
    by_cases ha : a.val = 0
    · by_cases hb : b.val = 0
      · simp [ha, hb]
      · simp [ha, hb, h]
    · have hb : b.val ≠ 0 := by omega
      simp [ha, hb]

/-- The comparator obtained from an `n`-key checker, applied to any two words of available
functions: no extra gates beyond those of the checker, no constants. -/
theorem le_synth_of_checker {n w N : ℕ} (hn : 2 ≤ n)
    (K : Circuit (fullSignature 2 Bool) (n * w) 1) (hK : ChecksSorted B2 K)
    {s : Set ((Fin N → Bool) → Bool)} (u v : (Fin N → Bool) → Fin w → Bool)
    (hu : ∀ b, (fun x => u x b) ∈ s) (hv : ∀ b, (fun x => v x b) ∈ s) :
    Synthesis B2 s {fun x => decide (val (u x) ≤ val (v x))} K.size := by
  have h := synth_of_program (I := B2) K.program (K.outputs 0) (s := s)
    (fun p x => ofKeys (fun a : Fin n => if a.val = 0 then u x else v x) p) (by
      intro p
      obtain ⟨a, b, rfl⟩ := pos_surjective p
      simp only [ofKeys_pos]
      by_cases ha : a.val = 0
      · simpa [ha] using hu b
      · simpa [ha] using hv b)
  have e : (fun x => decide (val (u x) ≤ val (v x))) = fun x => K.program.trace B2
      (fun i => ofKeys (fun a : Fin n => if a.val = 0 then u x else v x) i) (K.outputs 0) := by
    funext x
    exact (checker_eval_pair hn K hK (u x) (v x)).symm
  rw [e]
  exact h

/-- **Comparator from an `n`-key checker** (`n ≥ 2`), by input rewiring only: same size. -/
theorem comparator_of_checker {n w : ℕ} (hn : 2 ≤ n)
    (K : Circuit (fullSignature 2 Bool) (n * w) 1) (hK : ChecksSorted B2 K) :
    ∃ C : Circuit (fullSignature 2 Bool) (2 * w) 1, C.size ≤ K.size ∧
      ∀ x, C.eval B2 x 0 = decide (val (key x 0) ≤ val (key x 1)) := by
  have h := le_synth_of_checker hn K hK (s := inputs (2 * w)) (fun x => key x 0) (fun x => key x 1)
    (fun b => ⟨_, rfl⟩) (fun b => ⟨_, rfl⟩)
  obtain ⟨C, hC, hs⟩ := h.exists_circuit
  exact ⟨C, hs, fun x => congrFun (hC x) 0⟩

/-- Key vectors: `n` keys of `w` bits. -/
abbrev KV (n w : ℕ) : Type := Fin n → Fin w → Bool

/-- Compare-and-swap of keys `i` and `j`: afterwards key `i` is the smaller. -/
def cs {n w : ℕ} (i j : Fin n) (v : KV n w) : KV n w :=
  if val (v i) ≤ val (v j) then v else fun a => v (Equiv.swap i j a)

theorem cs_apply {n w : ℕ} (i j : Fin n) (v : KV n w) (a : Fin n) (b : Fin w) :
    cs i j v a b =
      if a = i then swapLo (v i b) (v j b) (decide (val (v i) ≤ val (v j)))
      else if a = j then swapHi (v i b) (v j b) (decide (val (v i) ≤ val (v j)))
      else v a b := by
  unfold cs
  by_cases h : val (v i) ≤ val (v j)
  · simp only [h, ite_true, decide_true, swapLo_true, swapHi_true]
    split_ifs with h1 h2
    · rw [h1]
    · rw [h2]
    · rfl
  · simp only [h, ite_false, decide_false, swapLo_false, swapHi_false]
    split_ifs with h1 h2
    · rw [h1, Equiv.swap_apply_left]
    · rw [h2, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- `T` on key vectors can be implemented with `c` gates on any available key vector. -/
def Impl (N : ℕ) {n w : ℕ} (T : KV n w → KV n w) (c : ℕ) : Prop :=
  ∀ (s : Set ((Fin N → Bool) → Bool)) (F : (Fin N → Bool) → KV n w),
    (∀ a b, (fun x => F x a b) ∈ s) →
      Synthesis B2 s (Set.range fun (ab : Fin n × Fin w) x => T (F x) ab.1 ab.2) c

theorem impl_id (N : ℕ) {n w : ℕ} : Impl N (id : KV n w → KV n w) 0 := fun s F hF =>
  Synthesis.of_subset (by rintro _ ⟨⟨a, b⟩, rfl⟩; exact hF a b)

theorem Impl.comp {N n w : ℕ} {T T' : KV n w → KV n w} {a b : ℕ}
    (hT : Impl N T a) (hT' : Impl N T' b) : Impl N (T' ∘ T) (a + b) := fun s F hF =>
  (hT s F hF).trans (hT' _ (fun x => T (F x)) fun a b => Or.inr ⟨(a, b), rfl⟩)

theorem Impl.mono {N n w : ℕ} {T : KV n w → KV n w} {a b : ℕ}
    (hT : Impl N T a) (hab : a ≤ b) : Impl N T b := fun s F hF =>
  (hT s F hF).mono subset_rfl subset_rfl hab

/-- The compare-and-swap module: one copy of the checker and `4 * w` gates. -/
theorem cs_impl {n w : ℕ} (N : ℕ) (hn : 2 ≤ n) (K : Circuit (fullSignature 2 Bool) (n * w) 1)
    (hK : ChecksSorted B2 K) (i j : Fin n) :
    Impl N (cs i j : KV n w → KV n w) (K.size + 4 * w) := by
  intro s F hF
  let c : (Fin N → Bool) → Bool := fun x => decide (val (F x i) ≤ val (F x j))
  have hc : Synthesis B2 s {c} K.size :=
    le_synth_of_checker hn K hK (fun x => F x i) (fun x => F x j) (hF i) (hF j)
  have hsw := swap_synth (s := s ∪ {c}) (fun b x => F x i b) (fun b x => F x j b) c
    (fun b => Or.inl (hF i b)) (fun b => Or.inl (hF j b)) (Or.inr rfl)
  refine (synth_keep (hc.trans hsw)).mono subset_rfl ?_ le_rfl
  rintro _ ⟨⟨a, b⟩, rfl⟩
  have e : (fun x => cs i j (F x) a b) = fun x =>
      if a = i then swapLo (F x i b) (F x j b) (c x)
      else if a = j then swapHi (F x i b) (F x j b) (c x)
      else F x a b := funext fun x => cs_apply i j (F x) a b
  change (fun x => cs i j (F x) a b) ∈ _
  rw [e]
  by_cases h1 : a = i
  · simp only [eq_true h1, ite_true]
    exact Or.inr (Set.mem_iUnion.mpr ⟨b, Or.inl rfl⟩)
  · by_cases h2 : a = j
    · simp only [eq_false h1, eq_true h2, ite_true, ite_false]
      exact Or.inr (Set.mem_iUnion.mpr ⟨b, Or.inr rfl⟩)
    · simp only [eq_false h1, eq_false h2, ite_false]
      exact Or.inl (hF a b)

/-- One bubble pass over positions `0 … m`: `m` compare-and-swaps move a largest key among
positions `≤ m` to position `m`, leaving positions `> m` alone. -/
theorem pass_impl {N n w c : ℕ} (hcs : ∀ i j : Fin n, Impl N (cs i j : KV n w → KV n w) c) :
    ∀ m, m < n → ∃ T : KV n w → KV n w, Impl N T (m * c) ∧
      ∀ v, ∃ π : Equiv.Perm (Fin n), (T v = fun a => v (π a)) ∧
        (∀ a : Fin n, m < a.val → π a = a) ∧
        ∀ a mm : Fin n, a.val ≤ m → mm.val = m → val (T v a) ≤ val (T v mm) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨id, by simpa using impl_id N, fun v => ⟨1, rfl, fun _ _ => rfl, ?_⟩⟩
    intro a mm ha hm
    have : a = mm := Fin.ext (by omega)
    rw [this]
  | succ m ih =>
    intro hm
    obtain ⟨T, hT, hv⟩ := ih (by omega)
    let i : Fin n := ⟨m, by omega⟩
    let j : Fin n := ⟨m + 1, hm⟩
    refine ⟨cs i j ∘ T, (hT.comp (hcs i j)).mono (by rw [Nat.succ_mul]), fun v => ?_⟩
    obtain ⟨π, hπ, hfix, hmax⟩ := hv v
    by_cases h : val (T v i) ≤ val (T v j)
    · have e : (cs i j ∘ T) v = T v := by simp [cs, h]
      refine ⟨π, e.trans hπ, fun a ha => hfix a (by omega), ?_⟩
      intro a mm ha hmm
      rw [e]
      obtain rfl : mm = j := Fin.ext hmm
      rcases Nat.lt_or_eq_of_le ha with ha' | ha'
      · exact (hmax a i (by omega) rfl).trans h
      · obtain rfl : a = j := Fin.ext ha'
        exact le_rfl
    · have e : (cs i j ∘ T) v = fun a => T v (Equiv.swap i j a) := by simp [cs, h]
      have hij : i ≠ j := fun hh => by simpa [i, j] using congrArg Fin.val hh
      refine ⟨(Equiv.swap i j).trans π, ?_, ?_, ?_⟩
      · rw [e, hπ]; rfl
      · intro a ha
        have h1 : a ≠ i := fun hh => by rw [hh] at ha; simp [i] at ha
        have h2 : a ≠ j := fun hh => by rw [hh] at ha; simp [j] at ha
        simp only [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
        exact hfix a (by omega)
      · intro a mm ha hmm
        rw [e]
        obtain rfl : mm = j := Fin.ext hmm
        simp only [Equiv.swap_apply_right]
        by_cases h1 : a = i
        · rw [h1, Equiv.swap_apply_left]; exact (not_le.mp h).le
        · by_cases h2 : a = j
          · rw [h2, Equiv.swap_apply_right]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
            refine hmax a i ?_ rfl
            have : a.val ≠ m + 1 := fun hh => h2 (Fin.ext hh)
            omega

/-- `r` bubble passes: the last `r` positions hold their final keys. -/
theorem rounds_impl {N n w c : ℕ} (hcs : ∀ i j : Fin n, Impl N (cs i j : KV n w → KV n w) c) :
    ∀ r, r + 1 ≤ n → ∃ T : KV n w → KV n w,
      Impl N T ((∑ t ∈ Finset.range r, (n - 1 - t)) * c) ∧
      ∀ v, (∃ π : Equiv.Perm (Fin n), T v = fun a => v (π a)) ∧
        ∀ a b : Fin n, a ≤ b → n ≤ b.val + r → val (T v a) ≤ val (T v b) := by
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨id, by simpa using impl_id N, fun v => ⟨⟨1, rfl⟩, fun a b _ hb => ?_⟩⟩
    have := b.isLt
    omega
  | succ r ih =>
    intro hr
    obtain ⟨T, hT, hv⟩ := ih (by omega)
    obtain ⟨P, hP, hPv⟩ := pass_impl hcs (n - 1 - r) (by omega)
    refine ⟨P ∘ T, (hT.comp hP).mono (by rw [Finset.sum_range_succ, Nat.add_mul]), fun v => ?_⟩
    obtain ⟨⟨π, hπ⟩, hsorted⟩ := hv v
    obtain ⟨ρ, hρ, hfix, hmax⟩ := hPv (T v)
    refine ⟨⟨ρ.trans π, ?_⟩, ?_⟩
    · change P (T v) = _
      rw [hρ, hπ]; rfl
    · intro a b hab hb
      have hab' : a.val ≤ b.val := hab
      change val (P (T v) a) ≤ val (P (T v) b)
      rcases Nat.lt_or_ge (n - 1 - r) b.val with hlt | hge
      · have hρa : (ρ a).val ≤ b.val := by
          by_cases ha : n - 1 - r < a.val
          · rw [hfix a ha]; exact hab'
          · by_contra hcon
            have h1 : ρ (ρ a) = ρ a := hfix (ρ a) (by omega)
            have h2 : ρ a = a := ρ.injective h1
            rw [h2] at hcon
            omega
        rw [hρ]
        simp only [hfix b hlt]
        exact hsorted (ρ a) b hρa (by omega)
      · exact hmax a b (by omega) (by omega)

theorem sum_passes (n : ℕ) : ∑ t ∈ Finset.range (n - 1), (n - 1 - t) = n * (n - 1) / 2 := by
  rw [← Finset.sum_range_id n]
  obtain _ | n := n
  · simp
  · rw [Finset.sum_range_succ', Nat.add_sub_cancel, add_zero]
    rw [← Finset.sum_range_reflect (fun t => t + 1) n]
    refine Finset.sum_congr rfl fun t ht => ?_
    have := Finset.mem_range.mp ht
    omega

/-- **An `n`-key checker yields an `n`-key sorter**: bubble sort with `n * (n - 1) / 2`
compare-and-swap modules, each one copy of the checker plus `4 * w` gates. -/
theorem sorter_of_checker {n w : ℕ} (hn : 2 ≤ n) (K : Circuit (fullSignature 2 Bool) (n * w) 1)
    (hK : ChecksSorted B2 K) :
    ∃ S : Circuit (fullSignature 2 Bool) (n * w) (n * w), Sorts B2 S ∧
      S.size ≤ n * (n - 1) / 2 * (K.size + 4 * w) := by
  obtain ⟨T, hT, hv⟩ := rounds_impl (fun i j => cs_impl (n * w) hn K hK i j) (n - 1) (by omega)
  rw [sum_passes] at hT
  have h := hT (inputs (n * w)) (fun x => key x) (fun a b => ⟨pos a b, rfl⟩)
  have h' : Synthesis B2 (inputs (n * w))
      (Set.range fun (p : Fin (n * w)) x => ofKeys (T (key x)) p) _ :=
    h.mono subset_rfl (by
      rintro _ ⟨p, rfl⟩
      obtain ⟨a, b, rfl⟩ := pos_surjective p
      exact ⟨(a, b), by simp⟩) le_rfl
  obtain ⟨S, hS, hsize⟩ := h'.exists_circuit_outputs
  refine ⟨S, fun x => ?_, hsize⟩
  rw [hS x]
  obtain ⟨⟨π, hπ⟩, hsorted⟩ := hv (key x)
  refine ⟨⟨π, fun i => ?_⟩, fun a b hab => ?_⟩
  · change key (ofKeys (T (key x))) i = _
    rw [key_ofKeys, hπ]
  · change val (key (ofKeys (T (key x))) a) ≤ val (key (ofKeys (T (key x))) b)
    rw [key_ofKeys, key_ofKeys]
    rcases Nat.eq_zero_or_pos b.val with hb | hb
    · have : a = b := Fin.ext (by have : a.val ≤ b.val := hab; omega)
      rw [this]
    · exact hsorted a b hab (by omega)

end SortVsCheck


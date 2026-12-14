module

public import SortVsCheck.CheckToSort
public import SortVsCheck.TwoKeyLift
public import SortVsCheck.Checker
public import SortVsCheck.Trivial
public import SortVsCheck.Restricted.Comparison

/-!
# RESTRICTED MODEL: comparator-network circuits

**This is a restricted-model result. It does NOT cover general `B₂` circuits.**

**Model.** A *comparator-network circuit* for `n` keys of `w` bits is a list of comparators
`(i, j)` with `i ≠ j`; each comparator carries a block, which is ANY `B₂` circuit that sorts
two `w`-bit keys (`Sorts B2 block`). The blocks are applied in order to the key vector: block `t`
reads keys `i_t, j_t` and writes its two output keys back to positions `i_t, j_t`.
Its size is the sum of the block sizes. All wires between blocks are whole keys, so the only
thing the network can do with the data is compare-exchange whole keys.

We give the semantics directly on key vectors (`netRun`). We did NOT build the single composed
`Circuit (n*w) (n*w)` with `Circuit.comp`; the size is defined as the sum of block sizes.

**Results.**
* `Comparator.step_eq_cs`: a block acts on key vectors exactly as compare-exchange `cs`.
* `block_size_ge`: each block has at least `4 * w - 1` gates (`w ≥ 2`).
* `clog_factorial_le_length`: a network that sorts every key vector, with `n ≤ 2 ^ w`, has at
  least `⌈log₂ n!⌉` comparators (counting the `n!` orderings of `n` distinct keys; the hypothesis
  `n ≤ 2 ^ w` is only used so that `n` distinct keys exist).
* `network_sorter_size_ge`: its size is at least `⌈log₂ n!⌉ * (4 * w - 1)`.
* `network_sort_vs_check`: checking costs at most `(n-1)(4w-3)+(n-2)` (general `B₂` circuit), every
  comparator-network sorter costs at least `⌈log₂ n!⌉ (4w-1)`, and the ratio is unbounded.

**Why the restriction is real.** For one-bit keys, general `B₂` circuits provably beat every
comparator network: counting-based sorters use about `6.5 n` gates
(see `data/literature_sorting_bounds.md`), whereas a comparator network needs at least
`log₂ n!` comparators, i.e. superlinearly many gates. So the bound here is a statement about
the restricted model, not about sorting in `B₂`.
-/

@[expose] public section

namespace SortVsCheck.Restricted.Network

open Cslib.Circuits

/-- A comparator: positions `i ≠ j` and a block that is any `B₂` sorter of two `w`-bit keys. -/
structure Comparator (n w : ℕ) where
  /-- Position receiving the smaller key. -/
  i : Fin n
  /-- Position receiving the larger key. -/
  j : Fin n
  /-- The two positions differ. -/
  ne : i ≠ j
  /-- The block. -/
  block : Circuit (fullSignature 2 Bool) (2 * w) (2 * w)
  /-- The block sorts two keys. -/
  sorts : Sorts B2 block

variable {n w : ℕ}

/-- Output of the block of `c` on the pair of keys `v i, v j`. -/
def Comparator.out (c : Comparator n w) (v : KV n w) : Fin (2 * w) → Bool :=
  c.block.eval B2 (ofKeys ![v c.i, v c.j])

/-- Apply one comparator block to the key vector: write its two output keys back. -/
def Comparator.step (c : Comparator n w) (v : KV n w) : KV n w :=
  Function.update (Function.update v c.i (key (c.out v) 0)) c.j (key (c.out v) 1)

/-- Run a network: apply the blocks in order. -/
def netRun : List (Comparator n w) → KV n w → KV n w
  | [], v => v
  | c :: L, v => netRun L (c.step v)

/-- Size of a network: the sum of the block sizes. -/
def netSize (N : List (Comparator n w)) : ℕ := (N.map fun c => c.block.size).sum

/-- The network sorts every key vector: output keys are non-decreasing. (That the output is a
rearrangement of the input is automatic, see `netRun_eq_rho`.) -/
def NetSorts (N : List (Comparator n w)) : Prop :=
  ∀ (v : KV n w) (a b : Fin n), a ≤ b → val (netRun N v a) ≤ val (netRun N v b)

/-! ## A block is compare-exchange -/

theorem block_out (c : Comparator n w) (v : KV n w) :
    (key (c.out v) 0 = if val (v c.i) ≤ val (v c.j) then v c.i else v c.j) ∧
    (key (c.out v) 1 = if val (v c.i) ≤ val (v c.j) then v c.j else v c.i) := by
  have h := c.sorts (ofKeys ![v c.i, v c.j])
  obtain ⟨⟨π, hπ⟩, hs⟩ := h
  have hs01 := hs 0 1 (by decide)
  have h0 := hπ 0
  have h1 := hπ 1
  simp only [key_ofKeys] at h0 h1 hs01
  change val (key (c.out v) 0) ≤ val (key (c.out v) 1) at hs01
  have hinj : π 0 ≠ π 1 := fun h => by simpa using π.injective h
  have hc : (π 0 = 0 ∧ π 1 = 1) ∨ (π 0 = 1 ∧ π 1 = 0) := by
    revert hinj; generalize π 0 = a; generalize π 1 = b; revert a b; decide
  change key (c.out v) 0 = ![v c.i, v c.j] (π 0) at h0
  change key (c.out v) 1 = ![v c.i, v c.j] (π 1) at h1
  rcases hc with ⟨e0, e1⟩ | ⟨e0, e1⟩
  · rw [e0] at h0; rw [e1] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    rw [h0, h1] at hs01
    simp [h0, h1, hs01]
  · rw [e0] at h0; rw [e1] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    rw [h0, h1] at hs01
    by_cases hle : val (v c.i) ≤ val (v c.j)
    · have : val (v c.i) = val (v c.j) := le_antisymm hle hs01
      have := val_injective this
      simp [h0, h1, this]
    · simp [h0, h1, hle]

/-- A comparator block acts on key vectors exactly as compare-exchange. -/
theorem Comparator.step_eq_cs (c : Comparator n w) (v : KV n w) : c.step v = cs c.i c.j v := by
  obtain ⟨h0, h1⟩ := block_out c v
  unfold Comparator.step cs
  rw [h0, h1]
  funext a
  by_cases hle : val (v c.i) ≤ val (v c.j)
  · simp only [hle, ite_true]
    by_cases ha : a = c.i
    · subst ha; simp [Function.update_of_ne c.ne]
    · by_cases hb : a = c.j
      · subst hb; simp
      · simp [Function.update_of_ne hb]
  · simp only [hle, ite_false]
    by_cases ha : a = c.i
    · subst ha; simp [Function.update_of_ne c.ne, Equiv.swap_apply_left]
    · by_cases hb : a = c.j
      · subst hb; simp [Equiv.swap_apply_right]
      · simp [Function.update_of_ne ha, Function.update_of_ne hb,
          Equiv.swap_apply_of_ne_of_ne ha hb]

/-! ## Block lower bound -/

/-- Each block has at least `4 * w - 1` gates (`w ≥ 2`). -/
theorem block_size_ge (hw : 2 ≤ w) (c : Comparator n w) : 4 * w - 1 ≤ c.block.size :=
  two_key_lower_bound_4w1 hw c.block c.sorts

theorem length_mul_le_netSize (hw : 2 ≤ w) :
    ∀ N : List (Comparator n w), N.length * (4 * w - 1) ≤ netSize N
  | [] => by simp [netSize]
  | c :: L => by
    have ih := length_mul_le_netSize hw L
    have hb := block_size_ge hw c
    simp only [netSize, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [Nat.succ_mul]
    omega

/-! ## Counting -/

/-- The position permutation applied by a comparator on `v`. -/
noncomputable def sigma (c : Comparator n w) (v : KV n w) : Equiv.Perm (Fin n) :=
  by classical exact if val (v c.i) ≤ val (v c.j) then 1 else Equiv.swap c.i c.j

theorem cs_eq_comp (c : Comparator n w) (v : KV n w) : cs c.i c.j v = v ∘ ⇑(sigma c v) := by
  classical
  unfold cs sigma
  split_ifs <;> rfl

/-- The total permutation applied by a network on `v`. -/
noncomputable def rho : List (Comparator n w) → KV n w → Equiv.Perm (Fin n)
  | [], _ => 1
  | c :: L, v => sigma c v * rho L (c.step v)

theorem netRun_eq_rho : ∀ (N : List (Comparator n w)) (v : KV n w),
    netRun N v = v ∘ ⇑(rho N v)
  | [], v => rfl
  | c :: L, v => by
    show netRun L (c.step v) = _
    have hs : c.step v = v ∘ ⇑(sigma c v) := by rw [Comparator.step_eq_cs, cs_eq_comp]
    rw [netRun_eq_rho L (c.step v)]
    simp only [rho, Equiv.Perm.coe_mul]
    rw [← Function.comp_assoc, ← hs]

open Classical in
/-- Permutations realisable by `N` on some input. -/
noncomputable def reach (N : List (Comparator n w)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun p => ∃ v : KV n w, rho N v = p

theorem reach_card (N : List (Comparator n w)) : (reach N).card ≤ 2 ^ N.length := by
  classical
  induction N with
  | nil =>
    have : reach ([] : List (Comparator n w)) ⊆ {1} := by
      intro p hp
      simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨v, rfl⟩ := hp
      simp [rho]
    simpa using Finset.card_le_card this
  | cons c L ih =>
    have hsub : reach (c :: L) ⊆ reach L ∪ (reach L).image (fun r => Equiv.swap c.i c.j * r) := by
      intro p hp
      simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨v, rfl⟩ := hp
      have hr : rho L (c.step v) ∈ reach L := by
        simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨_, rfl⟩
      rw [Finset.mem_union]
      simp only [rho, sigma]
      split_ifs
      · left; simpa using hr
      · right; exact Finset.mem_image.2 ⟨_, hr, rfl⟩
    calc (reach (c :: L)).card ≤ (reach L ∪ (reach L).image _).card := Finset.card_le_card hsub
      _ ≤ (reach L).card + ((reach L).image _).card := Finset.card_union_le _ _
      _ ≤ (reach L).card + (reach L).card := Nat.add_le_add_left Finset.card_image_le _
      _ ≤ 2 ^ (c :: L).length := by
        rw [List.length_cons, pow_succ]; omega

/-- With `n ≤ 2 ^ w`, an encoding of `0..n-1` as keys. -/
theorem exists_enc (hn : n ≤ 2 ^ w) : ∃ enc : Fin n → Fin w → Bool, ∀ k, val (enc k) = k := by
  let f : (Fin w → Bool) → Fin (2 ^ w) := fun b => ⟨val b, val_lt b⟩
  have hinj : Function.Injective f := fun a b h => val_injective (by simpa [f] using h)
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj, by simp⟩
  refine ⟨fun k => (hbij.2 ⟨k, lt_of_lt_of_le k.isLt hn⟩).choose, fun k => ?_⟩
  have := (hbij.2 ⟨k, lt_of_lt_of_le k.isLt hn⟩).choose_spec
  simpa [f] using congrArg Fin.val this

/-- A monotone permutation of `Fin n` is the identity. -/
theorem perm_eq_one_of_monotone (σ : Equiv.Perm (Fin n)) (h : Monotone σ) : σ = 1 := by
  have hs : StrictMono σ := h.strictMono_of_injective σ.injective
  let e : Fin n ≃o Fin n := hs.orderIsoOfSurjective σ σ.surjective
  have : e = OrderIso.refl _ := Subsingleton.elim _ _
  refine Equiv.ext fun x => ?_
  have := congrArg (fun o : Fin n ≃o Fin n => o x) this
  simpa [e] using this

/-- **Counting lower bound.** A network that sorts every key vector, with `n ≤ 2 ^ w`, has at
least `⌈log₂ n!⌉` comparators. -/
theorem clog_factorial_le_length (hn : n ≤ 2 ^ w) {N : List (Comparator n w)}
    (hN : NetSorts N) : Nat.clog 2 n.factorial ≤ N.length := by
  classical
  obtain ⟨enc, henc⟩ := exists_enc hn
  apply Nat.clog_le_of_le_pow
  let vv : Equiv.Perm (Fin n) → KV n w := fun τ i => enc (τ i)
  -- the permutation realised on `vv τ` recovers `τ`
  have key_eq : ∀ τ : Equiv.Perm (Fin n), τ = (rho N (vv τ))⁻¹ := by
    intro τ
    set r := rho N (vv τ)
    have hmono : Monotone (τ ∘ r) := by
      intro a b hab
      have := hN (vv τ) a b hab
      rw [netRun_eq_rho] at this
      simp only [Function.comp, vv, henc] at this
      exact this
    have h1 : τ * r = 1 := perm_eq_one_of_monotone (τ * r) hmono
    exact (mul_eq_one_iff_eq_inv.1 h1)
  have hcard : Fintype.card (Equiv.Perm (Fin n)) ≤ (reach N).card := by
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun τ => rho N (vv τ)) ?_ ?_
    · intro τ _
      simp only [reach, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨_, rfl⟩
    · intro τ _ τ' _ h
      rw [key_eq τ, key_eq τ']
      simp only at h
      rw [h]
  have := hcard.trans (reach_card N)
  simpa [Fintype.card_perm] using this

/-! ## Main theorems -/

/-- **Restricted model (comparator networks with arbitrary two-key `B₂` sorters as blocks).**
A network sorting all inputs has size at least `⌈log₂ n!⌉ * (4w - 1)`. Hypotheses: `w ≥ 2`,
`n ≤ 2 ^ w`. -/
theorem network_sorter_size_ge (hw : 2 ≤ w) (hn : n ≤ 2 ^ w) {N : List (Comparator n w)}
    (hN : NetSorts N) : Nat.clog 2 n.factorial * (4 * w - 1) ≤ netSize N :=
  (Nat.mul_le_mul_right _ (clog_factorial_le_length hn hN)).trans (length_mul_le_netSize hw N)

/-- **RESTRICTED-model separation: sorting vs checking.** General `B₂` circuits check sortedness
with `(n-1)(4w-3)+(n-2)` gates, while every comparator-network sorter has size at least
`⌈log₂ n!⌉ (4w-1)`; the ratio is unbounded. This does NOT say anything about general `B₂`
sorting circuits. -/
theorem network_sort_vs_check :
    (∀ n w : ℕ, 2 ≤ n → 1 ≤ w → ∃ K : Circuit (fullSignature 2 Bool) (n * w) 1,
      ChecksSorted B2 K ∧ K.size ≤ (n - 1) * (4 * w - 3) + (n - 2)) ∧
    (∀ n w : ℕ, 2 ≤ w → n ≤ 2 ^ w → ∀ N : List (Comparator n w), NetSorts N →
      Nat.clog 2 n.factorial * (4 * w - 1) ≤ netSize N) ∧
    (∀ c : ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ w : ℕ, 2 ≤ w → n ≤ 2 ^ w →
      c * ((n - 1) * (4 * w - 3) + (n - 2)) ≤ Nat.clog 2 n.factorial * (4 * w - 1)) := by
  refine ⟨fun n w hn hw => exists_checker_B2 hn hw,
    fun n w hw hn N hN => network_sorter_size_ge hw hn hN, fun c => ?_⟩
  obtain ⟨N₀, hN₀⟩ := Comparison.clog_factorial_growth c
  refine ⟨N₀, fun n hn w hw _ => ?_⟩
  have h1 := hN₀ n hn
  have h2 : (n - 1) * (4 * w - 3) + (n - 2) ≤ (n - 1) * (4 * w - 1) := by
    have : (n - 1) * (4 * w - 3) + (n - 1) ≤ (n - 1) * (4 * w - 1) := by
      calc (n - 1) * (4 * w - 3) + (n - 1) = (n - 1) * (4 * w - 3 + 1) := by rw [Nat.mul_succ]
        _ ≤ (n - 1) * (4 * w - 1) := Nat.mul_le_mul_left _ (by omega)
    have : n - 2 ≤ n - 1 := by omega
    omega
  calc c * ((n - 1) * (4 * w - 3) + (n - 2)) ≤ c * ((n - 1) * (4 * w - 1)) :=
        Nat.mul_le_mul_left _ h2
    _ = (c * (n - 1)) * (4 * w - 1) := by rw [Nat.mul_assoc]
    _ ≤ Nat.clog 2 n.factorial * (4 * w - 1) := Nat.mul_le_mul_right _ h1

end SortVsCheck.Restricted.Network

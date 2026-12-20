module

public import SortVsCheck.Restricted.Network

/-!
# RESTRICTED MODELS: a ladder from comparator networks to general `B₂`

See `data/core/LADDER.md`. Each rung relaxes the comparator-network model of `Network.lean`.

* **M0–M2, permutation-choice networks** (`PBlock`, `pnet_factorial_le`). Blocks sit at fixed
  positions. Block `b` rewrites the key vector by a permutation chosen, by an ARBITRARY function of
  the whole input, from a fixed set `opts b`. Then `n! ≤ ∏ |opts b|`. This covers comparators
  (`|opts| = 2`), `k`-key blocks (`|opts| ≤ k!`, `kperm_card`) and adaptive shared control.
* **M3, indivisible keys** (`SelNet`, `selnet_factorial_le`). A DAG of `L` key selectors: every
  wire carries a copy of one input key, each selector picks one of two earlier wires, and the control
  is an arbitrary function of the input. Sorting `n ≤ 2^w` distinct keys forces `n! ≤ 2^L`.
* **M4, bit-sliced routing** (`slice_route`). The count breaks. On one bit position, `3n - 2` bit
  selectors with suitable control produce ANY rearrangement of the input bits. So the data path of a
  bit-sliced sorter needs only `(3n - 2) w` selectors, and the whole difficulty moves to the control,
  which is a general circuit.
* **M5, general `B₂`**: open (`M5GrowthOpen`).
-/

@[expose] public section

namespace SortVsCheck.Restricted.Ladder

open Cslib.Circuits SortVsCheck.Restricted.Network

variable {n w : ℕ}

/-! ## M0–M2: permutation-choice networks -/

/-- A block at fixed positions: it applies one of the permutations in `opts`, chosen by an
arbitrary function `choose` of the current key vector (in particular, of anything computed so far). -/
structure PBlock (n w : ℕ) where
  /-- The permutations the block may apply. -/
  opts : Finset (Equiv.Perm (Fin n))
  /-- The control: which permutation, on each input. -/
  choose : KV n w → Equiv.Perm (Fin n)
  /-- The control picks an allowed permutation. -/
  mem : ∀ v, choose v ∈ opts

/-- One block: `v ↦ v ∘ choose v`. -/
def PBlock.step (b : PBlock n w) (v : KV n w) : KV n w := v ∘ ⇑(b.choose v)

/-- Run a list of blocks. -/
def prun : List (PBlock n w) → KV n w → KV n w
  | [], v => v
  | b :: L, v => prun L (b.step v)

/-- The total permutation applied on `v`. -/
def prho : List (PBlock n w) → KV n w → Equiv.Perm (Fin n)
  | [], _ => 1
  | b :: L, v => b.choose v * prho L (b.step v)

theorem prun_eq : ∀ (L : List (PBlock n w)) (v : KV n w), prun L v = v ∘ ⇑(prho L v)
  | [], v => rfl
  | b :: L, v => by
    show prun L (b.step v) = _
    rw [prun_eq L (b.step v)]
    simp only [prho, Equiv.Perm.coe_mul, PBlock.step]
    rfl

/-- The product of the option counts. -/
def optProd : List (PBlock n w) → ℕ
  | [] => 1
  | b :: L => b.opts.card * optProd L

open Classical in
/-- Permutations realised on some input. -/
noncomputable def preach (L : List (PBlock n w)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun p => ∃ v : KV n w, prho L v = p

theorem preach_card (L : List (PBlock n w)) : (preach L).card ≤ optProd L := by
  classical
  induction L with
  | nil =>
    have : preach ([] : List (PBlock n w)) ⊆ {1} := by
      intro p hp
      simp only [preach, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨v, rfl⟩ := hp
      simp [prho]
    simpa [optProd] using Finset.card_le_card this
  | cons b L ih =>
    have hsub : preach (b :: L) ⊆
        (b.opts ×ˢ preach L).image (fun st => st.1 * st.2) := by
      intro p hp
      simp only [preach, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨v, rfl⟩ := hp
      refine Finset.mem_image.2 ⟨(b.choose v, prho L (b.step v)), ?_, rfl⟩
      refine Finset.mem_product.2 ⟨b.mem v, ?_⟩
      simp only [preach, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨_, rfl⟩
    calc (preach (b :: L)).card ≤ ((b.opts ×ˢ preach L).image _).card := Finset.card_le_card hsub
      _ ≤ (b.opts ×ˢ preach L).card := Finset.card_image_le
      _ = b.opts.card * (preach L).card := Finset.card_product _ _
      _ ≤ b.opts.card * optProd L := Nat.mul_le_mul_left _ ih

/-- The network sorts every key vector. -/
def PSorts (L : List (PBlock n w)) : Prop :=
  ∀ (v : KV n w) (a b : Fin n), a ≤ b → val (prun L v a) ≤ val (prun L v b)

/-- **Counting bound for M0–M2.** A permutation-choice network that sorts, with `n ≤ 2^w`, has
`n! ≤ ∏ |opts|`, however its choices are computed. -/
theorem pnet_factorial_le (hn : n ≤ 2 ^ w) {L : List (PBlock n w)} (hL : PSorts L) :
    n.factorial ≤ optProd L := by
  classical
  obtain ⟨enc, henc⟩ := exists_enc hn
  let vv : Equiv.Perm (Fin n) → KV n w := fun τ i => enc (τ i)
  have key_eq : ∀ τ : Equiv.Perm (Fin n), τ = (prho L (vv τ))⁻¹ := by
    intro τ
    have hmono : Monotone (τ ∘ prho L (vv τ)) := by
      intro a b hab
      have := hL (vv τ) a b hab
      rw [prun_eq] at this
      simp only [Function.comp, vv, henc] at this
      exact this
    exact mul_eq_one_iff_eq_inv.1 (perm_eq_one_of_monotone _ hmono)
  have hcard : Fintype.card (Equiv.Perm (Fin n)) ≤ (preach L).card := by
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun τ => prho L (vv τ)) ?_ ?_
    · intro τ _
      simp only [preach, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨_, rfl⟩
    · intro τ _ τ' _ h
      rw [key_eq τ, key_eq τ']
      simp only at h
      rw [h]
  simpa [Fintype.card_perm] using hcard.trans (preach_card L)

/-- If every block has at most `P` options, `n! ≤ P ^ (number of blocks)`. -/
theorem optProd_le {P : ℕ} : ∀ (L : List (PBlock n w)), (∀ b ∈ L, b.opts.card ≤ P) →
    optProd L ≤ P ^ L.length
  | [], _ => by simp [optProd]
  | b :: L, h => by
    simp only [optProd, List.length_cons, pow_succ]
    rw [Nat.mul_comm (P ^ L.length)]
    exact Nat.mul_le_mul (h b (by simp)) (optProd_le L fun b' hb' => h b' (by simp [hb']))

/-- **M1/M2.** Blocks with at most `P` options each: `n! ≤ P ^ L`. -/
theorem pnet_factorial_le_pow (hn : n ≤ 2 ^ w) {P : ℕ} {L : List (PBlock n w)} (hL : PSorts L)
    (hP : ∀ b ∈ L, b.opts.card ≤ P) : n.factorial ≤ P ^ L.length :=
  (pnet_factorial_le hn hL).trans (optProd_le L hP)

/-- The permutations of `Fin n` that move only positions in `S`: there are `|S|!` of them. -/
noncomputable def kperms (S : Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact (Finset.univ : Finset (Equiv.Perm S)).image fun σ => Equiv.Perm.ofSubtype σ

theorem kperm_card (S : Finset (Fin n)) : (kperms S).card ≤ S.card.factorial := by
  classical
  unfold kperms
  refine Finset.card_image_le.trans ?_
  simp [Fintype.card_perm]

/-- **M0 is the case `|opts| = 2`.** A comparator block is a permutation-choice block with options
`{1, swap i j}`, and it acts identically. -/
noncomputable def ofComparator (c : Comparator n w) : PBlock n w where
  opts := {1, Equiv.swap c.i c.j}
  choose := sigma c
  mem v := by classical unfold sigma; split_ifs <;> simp

theorem ofComparator_step (c : Comparator n w) (v : KV n w) : (ofComparator c).step v = c.step v := by
  rw [PBlock.step, Comparator.step_eq_cs, cs_eq_comp]; rfl

/-- **M1.** Blocks acting on at most `k` positions each (any rule, e.g. arbitrary `k`-key `B₂`
sorters or selectors): `n! ≤ (k!)^L`, i.e. at least `⌈log_{k!} n!⌉` blocks. -/
theorem m1_factorial_le (hn : n ≤ 2 ^ w) {k : ℕ} {L : List (PBlock n w)} (hL : PSorts L)
    (hk : ∀ b ∈ L, ∃ S : Finset (Fin n), S.card ≤ k ∧ b.opts ⊆ kperms S) :
    n.factorial ≤ k.factorial ^ L.length := by
  refine pnet_factorial_le_pow hn hL fun b hb => ?_
  obtain ⟨S, hS, hsub⟩ := hk b hb
  exact (Finset.card_le_card hsub).trans ((kperm_card S).trans (Nat.factorial_le hS))


/-! ## M3: indivisible keys, selector DAG, arbitrary control -/

/-- A DAG of `L` selectors over `n` input items (wires `0..n-1` are the inputs, wire `n + t` is
selector `t`). Selector `t` passes on wire `src t c` for its control bit `c`, an earlier wire. -/
structure SelNet (n L : ℕ) where
  /-- The two candidate wires of selector `t`. -/
  src : Fin L → Bool → ℕ
  /-- Candidates are earlier wires. -/
  lt : ∀ t c, src t c < n + t
  /-- The output wires. -/
  out : Fin n → ℕ
  /-- Output wires exist. -/
  outlt : ∀ r, out r < n + L

variable {L : ℕ}

/-- The input item carried by wire `i` under the control configuration `cfg`. -/
def origin (S : SelNet n L) (cfg : Fin L → Bool) (i : ℕ) : ℕ :=
  if h : i < n then i
  else if h2 : i - n < L then origin S cfg (S.src ⟨i - n, h2⟩ (cfg ⟨i - n, h2⟩))
  else 0
termination_by i
decreasing_by have := S.lt ⟨i - n, h2⟩ (cfg ⟨i - n, h2⟩); simp only at this; omega

theorem origin_lt (S : SelNet n L) (cfg : Fin L → Bool) :
    ∀ i, i < n + L → origin S cfg i < n := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rw [origin]
    split_ifs with h h2
    · exact h
    · have := S.lt ⟨i - n, h2⟩ (cfg ⟨i - n, h2⟩)
      exact ih _ (by simp only at this; omega) (by simp only at this; omega)
    · omega

/-- Output item `r`: a copy of an input item. -/
def selOut {α : Type*} (S : SelNet n L) (cfg : Fin L → Bool) (d : Fin n → α) (r : Fin n) : α :=
  d ⟨origin S cfg (S.out r), origin_lt S cfg _ (S.outlt r)⟩

/-- The selector network, with control `ctrl` (any function of the input), sorts: the output keys
are a rearrangement of the input keys, in non-decreasing order. -/
def SelSorts (S : SelNet n L) (ctrl : KV n w → Fin L → Bool) : Prop :=
  ∀ v : KV n w, (∃ π : Equiv.Perm (Fin n), ∀ r, selOut S (ctrl v) v r = v (π r)) ∧
    ∀ a b : Fin n, a ≤ b → val (selOut S (ctrl v) v a) ≤ val (selOut S (ctrl v) v b)

/-- **Counting bound for M3.** A selector DAG that sorts `n ≤ 2^w` keys has `n! ≤ 2^L` selectors'
worth of configurations, however its control is computed. -/
theorem selnet_factorial_le (hn : n ≤ 2 ^ w) (S : SelNet n L) (ctrl : KV n w → Fin L → Bool)
    (hS : SelSorts S ctrl) : n.factorial ≤ 2 ^ L := by
  classical
  obtain ⟨enc, henc⟩ := exists_enc hn
  have encinj : ∀ a b, enc a = enc b → a = b := fun a b h => by
    have := congrArg val h; rw [henc, henc] at this; exact Fin.ext this
  let vv : Equiv.Perm (Fin n) → KV n w := fun τ i => enc (τ i)
  let route : (Fin L → Bool) → Fin n → ℕ := fun cfg r => origin S cfg (S.out r)
  -- the routing on `vv τ` is `τ⁻¹`
  have hroute : ∀ τ : Equiv.Perm (Fin n), ∀ r, route (ctrl (vv τ)) r = (τ⁻¹ r : ℕ) := by
    intro τ
    obtain ⟨⟨π, hπ⟩, hs⟩ := hS (vv τ)
    have hop : ∀ r, route (ctrl (vv τ)) r = (π r : ℕ) := by
      intro r
      have := hπ r
      simp only [selOut, vv] at this
      have := congrArg Fin.val (τ.injective (encinj _ _ this))
      exact this
    have hmono : Monotone (τ ∘ π) := by
      intro a b hab
      have := hs a b hab
      rw [hπ, hπ] at this
      simp only [vv, henc] at this
      exact this
    have h1 : τ * π = 1 := perm_eq_one_of_monotone _ hmono
    have : π = τ⁻¹ := eq_inv_of_mul_eq_one_right h1
    intro r; rw [hop, this]
  have hinj : Function.Injective (fun τ : Equiv.Perm (Fin n) => route (ctrl (vv τ))) := by
    intro τ τ' h
    have : τ⁻¹ = τ'⁻¹ := Equiv.ext fun r => Fin.ext (by
      have := congrFun h r
      simp only at this
      rw [hroute, hroute] at this; exact this)
    simpa using congrArg (·⁻¹) this
  have hle : Fintype.card (Equiv.Perm (Fin n)) ≤ Fintype.card (Fin L → Bool) := by
    have : Function.Injective (fun τ : Equiv.Perm (Fin n) => ctrl (vv τ)) := by
      intro τ τ' h
      apply hinj
      simp only at h ⊢
      rw [h]
    exact Fintype.card_le_of_injective _ this
  simpa [Fintype.card_perm, Fintype.card_fun] using hle

/-- **M3 cost.** Each selector moves a whole `w`-bit key (`w` bit selectors): data-path cost
`w L ≥ w ⌈log₂ n!⌉`. -/
theorem selnet_cost (hn : n ≤ 2 ^ w) (S : SelNet n L) (ctrl : KV n w → Fin L → Bool)
    (hS : SelSorts S ctrl) : w * Nat.clog 2 n.factorial ≤ w * L :=
  Nat.mul_le_mul_left _ (Nat.clog_le_of_le_pow (selnet_factorial_le hn S ctrl hS))

/-- **M3: the ratio to the checker grows.** For every `c`, from some `n₀` on, `w ⌈log₂ n!⌉`
exceeds `c` times the general-`B₂` checker `(n-1)(4w-3)+(n-2)`. -/
theorem m3_ratio_unbounded (c : ℕ) : ∃ n₀, ∀ n ≥ n₀, ∀ w : ℕ, 1 ≤ w →
    c * ((n - 1) * (4 * w - 3) + (n - 2)) ≤ w * Nat.clog 2 n.factorial := by
  obtain ⟨N₀, hN₀⟩ := Comparison.clog_factorial_growth (4 * c)
  refine ⟨N₀, fun n hn w hw => ?_⟩
  have h1 := hN₀ n hn
  have h2 : (n - 1) * (4 * w - 3) + (n - 2) ≤ 4 * w * (n - 1) := by
    have : (n - 1) * (4 * w - 3) + (n - 1) * 3 = (n - 1) * (4 * w) := by
      rw [← Nat.mul_add]; congr 1; omega
    have : n - 2 ≤ (n - 1) * 3 := by omega
    nlinarith
  calc c * ((n - 1) * (4 * w - 3) + (n - 2)) ≤ c * (4 * w * (n - 1)) := Nat.mul_le_mul_left _ h2
    _ = w * (4 * c * (n - 1)) := by ring
    _ ≤ w * Nat.clog 2 n.factorial := Nat.mul_le_mul_left _ h1

theorem origin_input (S : SelNet n L) (cfg : Fin L → Bool) {i : ℕ} (h : i < n) :
    origin S cfg i = i := by
  rw [origin, dif_pos h]

theorem origin_sel (S : SelNet n L) (cfg : Fin L → Bool) (t : Fin L) :
    origin S cfg (n + t) = origin S cfg (S.src t (cfg t)) := by
  rw [origin]
  have h1 : ¬ (n + t < n) := by omega
  have h2 : n + t - n < L := by omega
  rw [dif_neg h1, dif_pos h2]
  have : (⟨n + t - n, h2⟩ : Fin L) = t := Fin.ext (by simp)
  rw [this]

/-! ## M4: bit-sliced routing — the count breaks -/

/-- A fixed network of `3m + 1 = 3n - 2` bit selectors on `n = m + 1` input bits: a chain that can
bring a `0` to wire `2m`, a chain that can bring a `1` to wire `3m`, and one selector per output
choosing between the two. -/
def chainNet (m : ℕ) : SelNet (m + 1) (3 * m + 1) where
  src t c :=
    if t.val < m then (if c then t.val + 1 else (if t.val = 0 then 0 else m + t.val))
    else if t.val < 2 * m then (if c then t.val - m + 1 else (if t.val = m then 0 else m + t.val))
    else (if c then (if m = 0 then 0 else 3 * m) else (if m = 0 then 0 else 2 * m))
  lt t c := by have := t.isLt; split_ifs <;> omega
  out r := 3 * m + 1 + r
  outlt r := by have := r.isLt; omega

/-- Extend a bit vector to `ℕ`. -/
def ext {m : ℕ} (d : Fin (m + 1) → Bool) (i : ℕ) : Bool := if h : i < m + 1 then d ⟨i, h⟩ else false

/-- The control: chain 0 takes input `s+1` when it is `0`, chain 1 when it is `1`, output `r`
takes chain 1's end when the target bit is `1`. -/
def chainCfg {m : ℕ} (d y : Fin (m + 1) → Bool) (t : Fin (3 * m + 1)) : Bool :=
  if t.val < m then !ext d (t.val + 1)
  else if t.val < 2 * m then ext d (t.val - m + 1) else ext y (t.val - 2 * m)

theorem src_c0 {m : ℕ} (t : Fin (3 * m + 1)) (ht : t.val < m) (c : Bool) :
    (chainNet m).src t c = if c then t.val + 1 else (if t.val = 0 then 0 else m + t.val) := by
  simp only [chainNet, if_pos ht]

theorem src_c1 {m : ℕ} (t : Fin (3 * m + 1)) (h1 : ¬ t.val < m) (h2 : t.val < 2 * m) (c : Bool) :
    (chainNet m).src t c = if c then t.val - m + 1 else (if t.val = m then 0 else m + t.val) := by
  simp only [chainNet, if_neg h1, if_pos h2]

theorem src_out {m : ℕ} (t : Fin (3 * m + 1)) (h1 : ¬ t.val < m) (h2 : ¬ t.val < 2 * m) (c : Bool) :
    (chainNet m).src t c = if c then (if m = 0 then 0 else 3 * m) else (if m = 0 then 0 else 2 * m) := by
  simp only [chainNet, if_neg h1, if_neg h2]

theorem chain0 {m : ℕ} (d y : Fin (m + 1) → Bool) : ∀ s ≤ m, (∃ i ≤ s, ext d i = false) →
    ext d (origin (chainNet m) (chainCfg d y) (if s = 0 then 0 else m + s)) = false := by
  intro s
  induction s with
  | zero =>
    rintro - ⟨i, hi, h⟩
    rw [if_pos rfl, origin_input _ _ (by omega)]
    obtain rfl : i = 0 := by omega
    exact h
  | succ s ih =>
    intro hs hex
    have e : (if s + 1 = 0 then 0 else m + (s + 1)) = (m + 1) + (⟨s, by omega⟩ : Fin (3 * m + 1)) := by
      rw [if_neg (by omega)]; simp; omega
    rw [e, origin_sel, src_c0 _ (by simp; omega)]
    have hc : chainCfg d y ⟨s, by omega⟩ = !ext d (s + 1) := by
      simp [chainCfg, show s < m by omega]
    rw [hc]
    cases hd : ext d (s + 1)
    · rw [Bool.not_false, if_pos rfl, origin_input _ _ (by simp; omega)]; exact hd
    · rw [Bool.not_true, if_neg (by simp)]
      have e2 : (if (⟨s, by omega⟩ : Fin (3 * m + 1)).val = 0 then 0 else m + (⟨s, by omega⟩ : Fin (3 * m + 1)).val)
          = (if s = 0 then 0 else m + s) := rfl
      rw [e2]
      apply ih (by omega)
      obtain ⟨i, hi, h⟩ := hex
      refine ⟨i, ?_, h⟩
      rcases Nat.lt_or_ge i (s + 1) with h' | h'
      · omega
      · obtain rfl : i = s + 1 := by omega
        rw [hd] at h; exact absurd h (by simp)

theorem chain1 {m : ℕ} (d y : Fin (m + 1) → Bool) : ∀ s ≤ m, (∃ i ≤ s, ext d i = true) →
    ext d (origin (chainNet m) (chainCfg d y) (if s = 0 then 0 else 2 * m + s)) = true := by
  intro s
  induction s with
  | zero =>
    rintro - ⟨i, hi, h⟩
    rw [if_pos rfl, origin_input _ _ (by omega)]
    obtain rfl : i = 0 := by omega
    exact h
  | succ s ih =>
    intro hs hex
    have e : (if s + 1 = 0 then 0 else 2 * m + (s + 1)) =
        (m + 1) + (⟨m + s, by omega⟩ : Fin (3 * m + 1)) := by
      rw [if_neg (by omega)]; simp; omega
    rw [e, origin_sel, src_c1 _ (by simp) (by simp; omega)]
    have hc : chainCfg d y ⟨m + s, by omega⟩ = ext d (s + 1) := by
      simp [chainCfg, show m + s < 2 * m by omega, show ¬ (m + s < m) by omega]
    rw [hc]
    cases hd : ext d (s + 1)
    · rw [if_neg (by simp)]
      have e2 : (if (⟨m + s, by omega⟩ : Fin (3 * m + 1)).val = m then 0
          else m + (⟨m + s, by omega⟩ : Fin (3 * m + 1)).val) = (if s = 0 then 0 else 2 * m + s) := by
        simp only; split_ifs <;> omega
      rw [e2]
      apply ih (by omega)
      obtain ⟨i, hi, h⟩ := hex
      refine ⟨i, ?_, h⟩
      rcases Nat.lt_or_ge i (s + 1) with h' | h'
      · omega
      · obtain rfl : i = s + 1 := by omega
        rw [hd] at h; exact absurd h (by simp)
    · rw [if_pos rfl]
      simp only
      rw [show m + s - m + 1 = s + 1 by omega, origin_input _ _ (by omega)]; exact hd

/-- **M4 construction.** On one bit position, the fixed network `chainNet m` (`3n - 2` bit
selectors) outputs ANY target bit vector whose values all occur among the input bits, with a
suitable control. In particular every bit slice of a sorter's output (a rearrangement of the input
slice) is routed with `3n - 2` selectors: the reachable-permutation count no longer applies. -/
theorem slice_route (m : ℕ) (d y : Fin (m + 1) → Bool) (hy : ∀ r, ∃ i, d i = y r) :
    ∃ cfg, ∀ r, selOut (chainNet m) cfg d r = y r := by
  refine ⟨chainCfg d y, fun r => ?_⟩
  have hext : ∀ i : Fin (m + 1), ext d i = d i := fun i => by simp [ext, i.isLt]
  have hlt := origin_lt (chainNet m) (chainCfg d y) ((chainNet m).out r) ((chainNet m).outlt r)
  have hsel : selOut (chainNet m) (chainCfg d y) d r =
      ext d (origin (chainNet m) (chainCfg d y) ((chainNet m).out r)) := by
    simp only [selOut, ext]
    rw [dif_pos hlt]
  rw [hsel]
  have e : (chainNet m).out r = (m + 1) + (⟨2 * m + r, by omega⟩ : Fin (3 * m + 1)) := by
    show 3 * m + 1 + (r : ℕ) = _; simp; omega
  rw [e, origin_sel, src_out _ (by simp; omega) (by simp)]
  have hc : chainCfg d y ⟨2 * m + r, by omega⟩ = y r := by
    simp [chainCfg, show ¬ (2 * m + (r : ℕ) < m) by omega, show ¬ (2 * m + (r : ℕ) < 2 * m) by omega,
      ext, r.isLt]
  rw [hc]
  obtain ⟨i, hi⟩ := hy r
  cases hyr : y r
  · rw [if_neg (by simp)]
    have := chain0 d y m le_rfl ⟨i, by omega, by rw [hext, hi, hyr]⟩
    have e2 : (if m = 0 then 0 else 2 * m) = (if m = 0 then 0 else m + m) := by split_ifs <;> omega
    rw [e2]; exact this
  · rw [if_pos rfl]
    have := chain1 d y m le_rfl ⟨i, by omega, by rw [hext, hi, hyr]⟩
    have e2 : (if m = 0 then 0 else 3 * m) = (if m = 0 then 0 else 2 * m + m) := by split_ifs <;> omega
    rw [e2]; exact this

/-- **M4 for sorting.** For any rearrangement `y` of the keys `x` (in particular the sorted output),
every bit position `j` is routed by `chainNet m` with suitable control. Data path: `(3n - 2) w` bit
selectors, i.e. `O(n w)`, against the `w ⌈log₂ n!⌉` that M3 forces. -/
theorem sliced_sort_route {m w : ℕ} (x y : KV (m + 1) w) (π : Equiv.Perm (Fin (m + 1)))
    (hπ : ∀ r, y r = x (π r)) (j : Fin w) :
    ∃ cfg, ∀ r, selOut (chainNet m) cfg (fun i => x i j) r = y r j :=
  slice_route m _ _ fun r => ⟨π r, by rw [hπ]⟩

/-! ## M3 vs the checker: first concrete crossing -/

theorem two_pow_93_lt : 2 ^ 93 < (27 : ℕ).factorial := by
  simp only [Nat.factorial]; norm_num

/-- **M3 separation at `(n, w) = (27, 5)`.** Any selector DAG that sorts 27 keys of 5 bits has
data-path cost `5 L ≥ 5 · 94 = 470` bit selectors, which exceeds the proved general-`B₂` checker
bound `(n-1)(4w-3)+(n-2) = 467` (`Checker.exists_checker_B2`). At `n = 27` only `w = 5` works
(`94 w > 104 w - 53` iff `w ≤ 5`, and `n ≤ 2^w` needs `w ≥ 5`). It is the smallest `n` at which
the M3 count beats this checker bound (checked numerically for `n ≤ 26` at `w = ⌈log₂ n⌉`, the
best `w` for each `n`). -/
theorem m3_sep_27 {L : ℕ} (S : SelNet 27 L)
    (ctrl : KV 27 5 → Fin L → Bool) (hS : SelSorts S ctrl) :
    (27 - 1) * (4 * 5 - 3) + (27 - 2) < 5 * L := by
  have hn : 27 ≤ 2 ^ 5 := by norm_num
  have hf := selnet_factorial_le hn S ctrl hS
  have hL : 94 ≤ L := by
    by_contra h
    have : 2 ^ L ≤ 2 ^ 93 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := two_pow_93_lt; omega
  omega

/-! ## M5: general `B₂` (open) -/

/-- **OPEN (M5).** In general `B₂`, the sorter/checker ratio for `n` keys of `w ≥ ⌈log₂ n⌉` bits
is unbounded. M4 reduces to this up to `O(n w)` gates (`sliced_sort_route`), so no rung above M3
is easier than general `B₂`. -/
def M5GrowthOpen : Prop :=
  ∀ c : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ w : ℕ, Nat.clog 2 n ≤ w →
    ∀ S : Circuit (fullSignature 2 Bool) (n * w) (n * w), Sorts B2 S →
      c * ((n - 1) * (4 * w - 3) + (n - 2)) ≤ S.size

end SortVsCheck.Restricted.Ladder

#print axioms SortVsCheck.Restricted.Ladder.m3_sep_27

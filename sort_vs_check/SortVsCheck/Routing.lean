module

public import SortVsCheck.Relative
public import SortVsCheck.Tests

/-!
# Routing is no harder than sorting

`n` records, each a `t`-bit tag followed by a `p`-bit payload, are laid out as `n` keys of
`w = t + p` bits (tag = the top `t` bits, payload = the low `p` bits). `Routes C`: whenever the
input tags are pairwise distinct (as numbers), the output records are the input records, in
strictly increasing tag order.

`router_of_sorter`: every sorter routes (the key value is `tag * 2^p + payload`, so on distinct
tags the sorted order is the tag order).
-/

@[expose] public section

namespace SortVsCheck

open Cslib.Circuits

/-- The tag (top `t` bits) of record `i`. -/
def tagOf {n t p : ℕ} (x : Fin (n * (t + p)) → Bool) (i : Fin n) : Fin t → Bool :=
  fun c => x (pos i (Fin.castAdd p c))

/-- The payload (low `p` bits) of record `i`. -/
def payOf {n t p : ℕ} (x : Fin (n * (t + p)) → Bool) (i : Fin n) : Fin p → Bool :=
  fun c => x (pos i (Fin.natAdd t c))

/-- The tags of `x` are pairwise distinct as numbers. -/
def DistinctTags {n t p : ℕ} (x : Fin (n * (t + p)) → Bool) : Prop :=
  ∀ i j : Fin n, i ≠ j → val (tagOf x i) ≠ val (tagOf x j)

/-- **Routing spec.** On inputs with pairwise distinct tags, the output records are the input
records in strictly increasing tag order. -/
def Routes {σ : Signature} (I : Interpretation σ Bool) {n t p : ℕ}
    (C : Circuit σ (n * (t + p)) (n * (t + p))) : Prop :=
  ∀ x, DistinctTags x →
    ∃ π : Equiv.Perm (Fin n), (∀ i, key (C.eval I x) i = key x (π i)) ∧
      ∀ i j : Fin n, i < j → val (tagOf (C.eval I x) i) < val (tagOf (C.eval I x) j)

instance {n t p : ℕ} (x : Fin (n * (t + p)) → Bool) : Decidable (DistinctTags x) := by
  unfold DistinctTags; infer_instance

instance {σ : Signature} (I : Interpretation σ Bool) {n t p : ℕ}
    (C : Circuit σ (n * (t + p)) (n * (t + p))) : Decidable (Routes I C) := by
  unfold Routes; infer_instance

/-- `val` of a key is `2^p` times the tag value plus the payload value. -/
theorem val_key_tag_pay {n t p : ℕ} (x : Fin (n * (t + p)) → Bool) (i : Fin n) :
    val (key x i) = val (tagOf x i) * 2 ^ p + val (payOf x i) := by
  rw [key_split x i, val_append]
  rfl

theorem key_eq_tag {n t p : ℕ} (x y : Fin (n * (t + p)) → Bool) (i j : Fin n)
    (h : key x i = key y j) : tagOf x i = tagOf y j := by
  funext c
  have := congrFun h (Fin.castAdd p c)
  exact this

/-- A sorter is a router. -/
theorem router_of_sorter {n t p : ℕ} {C : Circuit (fullSignature 2 Bool) (n * (t + p)) (n * (t + p))}
    (h : Sorts B2 C) : Routes B2 C := by
  intro x hx
  obtain ⟨⟨π, hπ⟩, hs⟩ := h x
  refine ⟨π, hπ, fun i j hij => ?_⟩
  have hle := hs i j hij.le
  rw [val_key_tag_pay, val_key_tag_pay] at hle
  have hi : tagOf (C.eval B2 x) i = tagOf x (π i) := key_eq_tag _ _ _ _ (hπ i)
  have hj : tagOf (C.eval B2 x) j = tagOf x (π j) := key_eq_tag _ _ _ _ (hπ j)
  have hne : val (tagOf x (π i)) ≠ val (tagOf x (π j)) :=
    hx _ _ (fun e => (ne_of_lt hij) (π.injective e))
  rw [hi, hj] at hle ⊢
  have hp : val (payOf (C.eval B2 x) i) < 2 ^ p := val_lt _
  generalize val (tagOf x (π i)) = a at *
  generalize val (tagOf x (π j)) = b at *
  have : a ≤ b := by
    by_contra hc
    push Not at hc
    have : (b + 1) * 2 ^ p ≤ a * 2 ^ p := Nat.mul_le_mul_right _ hc
    have hq := val_lt (payOf (C.eval B2 x) j)
    nlinarith
  omega

/-- If a sorter of size `s` exists then a router of size `s` exists. -/
theorem router_exists_of_sorter_exists {n t p s : ℕ}
    (h : ∃ C : Circuit (fullSignature 2 Bool) (n * (t + p)) (n * (t + p)), Sorts B2 C ∧ C.size = s) :
    ∃ C : Circuit (fullSignature 2 Bool) (n * (t + p)) (n * (t + p)), Routes B2 C ∧ C.size = s := by
  obtain ⟨C, hC, hs⟩ := h
  exact ⟨C, router_of_sorter hC, hs⟩

namespace RoutingTests
open SortVsCheck.Tests

/-- n = 2, t = 1, p = 1: swap iff the first tag is 1; 6 gates. Output tags are (0, 1). -/
def route211 : Circuit (fullSignature 2 Bool) (2 * (1 + 1)) (2 * (1 + 1)) :=
  ⟨((((Program.empty.gate (g2 and (.input 0) (.input 2))).gate (g2 or (.input 0) (.input 2))).gate
      (g2 xor (.input 1) (.input 3))).gate (g2 and (.gate 2) (.input 0))
      |>.gate (g2 xor (.input 1) (.gate 3))).gate (g2 xor (.input 3) (.gate 3)),
    fun k => .gate (![0, 4, 1, 5] k)⟩

example : Routes B2 route211 := by decide +kernel
example : ¬ Routes B2 (Circuit.id _ (2 * (1 + 1))) := by decide +kernel
example : route211.size = 6 := by decide +kernel

end RoutingTests

end SortVsCheck

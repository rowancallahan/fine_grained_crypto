# Reducing the additive sorter bound to one width per key count

Let n ≥ 3, b = ⌈log₂ n⌉, and C(n,w) = 4nw − 2n − 4w + 1, the proved checker upper bound. The additive target with any fixed c > 2 reduces to a sorter-family bound at width b. The existing width and key increments propagate a base bound, but do not supply the missing n log n term.

## Exact lift and separation range

`widthStep_layer` and `sortFamBound_add` give, for every integer t ≥ 0,

```text
SortFamBound n b B  ⇒  SortFamBound n (b+t) (B + 2nt).
```

Thus an additive surplus A(n) over 2nb at the base becomes the same surplus over 2nw for all w ≥ b. In the family-bound formulation the converse is immediate by taking w = b. No additional width hypothesis beyond positivity is used by the lift.

Set D = B − C(n,b), as a signed integer. Since the checker grows by 4(n−1) per layer, the lower bound exceeds the checker upper bound exactly when

```text
D > (2n − 4)t.
```

For n ≥ 3 and D ≥ 1 the certified range is

```text
b ≤ w ≤ b + ⌊(D−1)/(2n−4)⌋.
```

If D ≤ 0, this lower bound alone gives no separation above b. For n = 2 the marginal difference is zero, so any positive margin persists. These are statements about what follows by comparing these bounds. The actual sorter or checker may have a stronger margin.

A direct arithmetic example is n = 8, b = 3, B = 70. Then C(8,3) = 69, but at width four the lifted bound is 86 and C(8,4) = 97. Strict separation certified at the base is insufficient on its own to lift one more layer.

## Base obligation and explicit errors

Write ℓ = log₂ n. A precise hypothesis uses a nonnegative integer error E(n) and integers p,q with q > 0 and p > 2q. With `b := Nat.clog 2 n`, one can use the following form, which avoids truncated subtraction.

```lean
def SortBaseAdditive (p q n0 : ℕ) (E : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, max 3 n0 ≤ n →
    let b := Nat.clog 2 n
    ∀ (S : Finset (BF (n * b))) (F : (Fin (n * b) → Bool) → Fin (n * b) → Bool),
      IsSort F → SL S → (∀ i, IsWire S (fun z => F z i)) →
      (2 * q + p) * n * b ≤ q * N S + q * E n
```

Here c = p/q. This only specifies the base lower bound. To obtain a fixed width interval with explicit threshold, pair it with an explicit error estimate. The lift gives the real lower bound 2nw + cnb − E(n) for w ≥ b. In particular it implies 2nw + cnℓ − E(n). A sufficient strict comparison for the latter expression is

```text
E(n) < n(cℓ − 2w) + 2n + 4w − 1.
```

The base-width formulation keeps the stronger `b` in place of `ℓ` in this inequality. For the exact integer endpoint use B = ⌈(2+c)nb − E(n)⌉ in the formula for D. If the base lower bound is instead stated using ℓ, use B = ⌈2nb + cnℓ − E(n)⌉. Replacing cnb by cnℓ loses less than cn, which matters at an endpoint where the remaining margin itself is O(n).

If E(n) ≤ εnℓ for all n ≥ n₀ and 0 ≤ ε < c−2, the lifted bound certifies every integer b ≤ w ≤ (c−ε)ℓ/2 for n ≥ max(3,n₀). This interval contains its lower endpoint once ℓ ≥ 2/(c−ε−2), since b ≤ ℓ+1. For example, a bound E(n) ≤ Kn is enough once ℓ ≥ max(K/ε, 2/(c−ε−2)) and n ≥ max(3,n₀). A qualitative o(n log n) error gives such an interval for every fixed positive ε < c−2, but supplies no explicit n₀ on its own.

A general o(n log n) error does not cover the full range w < cℓ/2. For c = 3, take n = 2^m with m even, w = 3m/2−1, and E(n) = n⌊√m⌋. This width satisfies b ≤ w < 3ℓ/2. The strict test demands E(n) < 4n+4w−1, whereas for m ≥ 64 the chosen E(n) exceeds the right-hand side. This obstructs the claimed inference from the lower bound and error estimate.

## What the existing bounds supply

The general family theorem gives B = 2nb+n−3, hence A(n) = n−3. Its normalized additive coefficient (n−3)/(n log₂ n) tends to zero. Lifting a bound from fixed width or fixed key count using the existing width and key steps does not change that conclusion. More generally, if an independently proved base bound for k keys at b(k) is 2kb(k)+A(k), then for k ≤ n and b(k) ≤ w the two proved increments give 2nw+A(k). One can maximize over these k, including k < n when w is below b(n). This formula does not sum surpluses over several groups of keys.

The width lift and the checker comparison with the exact term (2n−4)t were checked in a temporary Lean file importing `SortVsCheck.Cell33`. Both theorems used only `propext`, `Classical.choice` and `Quot.sound`. The endpoint arithmetic was also exhaustively checked over n = 2,…,79, offsets t = 0,…,29, and a range of base bounds bracketing the checker cost. The additive base inequality remains open.

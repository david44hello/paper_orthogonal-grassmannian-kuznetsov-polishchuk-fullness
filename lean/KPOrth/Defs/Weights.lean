-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Rat.Cast.Order

/-!
# Weights, the block parameters, and the combinatorics of the Borel–Weil–Bott theorem

Weights are vectors in the standard basis `ε_1, …, ε_n` (coordinate `i` of the paper, counted
from `1`, is coordinate `i - 1` here).

* `rhoSpin l e = (l - 1 + e, l - 2 + e, …, e)`: the half-sum of positive roots of
  `Spin(2l + 2e)` (Section 2.1 and Theorem 2.2), `e ∈ {0, 1/2}`.
* `aInt k t = a_t = ⌊(k - t)/2⌋` and `aHalf k t = a_{t+1/2} = ⌊(k - t - 1)/2⌋ + 1/2`, and
  `wt N k t = w_t = N - k - 2 - t`: the parameters of the Kuznetsov–Polishchuk blocks
  (Section 2.4). For `t = k`, `aInt k k = 0` is the paper's convention `a_k := 0` (Section 5).
* `invCount u = #{i < j | u_i < u_j}`: the number of inversions, the length of the sorting
  permutation in the type-`A` Borel–Weil–Bott theorem (Theorem 2.1).
-/

@[expose] public section

namespace KPOrth

open Finset

/-- `ρ_{Spin(2l+2e)} = (l - 1 + e, l - 2 + e, …, e)`; coordinate `i` (from `0`) is
`l - 1 - i + e`. -/
def rhoSpin (l : ℕ) (e : ℚ) : Fin l → ℚ := fun i => (l : ℚ) - 1 - i + e

/-- `a_t = ⌊(k - t)/2⌋` (Section 2.4). -/
def aInt (k t : ℕ) : ℚ := (((k - t) / 2 : ℕ) : ℚ)

/-- `a_{t+1/2} = ⌊(k - t - 1)/2⌋ + 1/2` (Section 2.4). -/
def aHalf (k t : ℕ) : ℚ := (((k - t - 1) / 2 : ℕ) : ℚ) + 1 / 2

/-- `w_t = N - k - 2 - t` (Section 2.4). -/
def wt (N k t : ℕ) : ℤ := (N : ℤ) - k - 2 - t

/-- The number of inversions `#{i < j | u_i < u_j}`: the length of the permutation sorting `u`
into strictly decreasing order (Theorem 2.1). -/
def invCount {n : ℕ} (u : Fin n → ℚ) : ℕ :=
  (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ u p.1 < u p.2).card

end KPOrth

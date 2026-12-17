-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Data.Fintype.Card

/-!
# The Koszul–Clifford elimination of Section 5.4

Diagrams `β ∈ YD_t^{w_t}` are written as `β : Fin t → ℤ` (row `i` of the paper, counted from
`1`, is `β ⟨i - 1, _⟩`).

* `etaGL k β` is `η = β + ρ_{GL_{k-1}}` on the first `t` coordinates:
  `η_i = β_i + k - 1 - i` for `1 ≤ i ≤ t` (paper's numbering), that is
  `β i + (k - 2 - i)` with `i` counted from `0`.
* `lyap t β j` is the Lyapunov functional (5.6),
  `L(β, j) = ∑_{i=1}^t 2(t + 1 - i) β_i - (max(0, t + 1 - j))^2`.
* `koszulAlpha t β d` is the Koszul parameter `ᾱ = (β_1 + 1, …, β_{d-1} + 1, β_{d+1}, …, β_t)`
  of Case 2 of Theorem 5.6 (`d` counted from `0` here), written with `t` rows: the last row
  is the zero row padding `ᾱ ∈ YD_{t-1}` (Section 5.2).
-/

@[expose] public section

namespace KPOrth

open Finset

/-- `η_i = β_i + k - 1 - i` (paper's numbering from `1`); here `β i + (k - 2 - i)` with `i`
counted from `0`. -/
def etaGL (k : ℕ) {t : ℕ} (β : Fin t → ℤ) : Fin t → ℤ :=
  fun i => β i + ((k : ℤ) - 2 - i)

/-- The Lyapunov functional (5.6): `L(β, j) = ∑_{i=1}^t 2(t + 1 - i) β_i - (max(0, t + 1 - j))^2`.
With `i` counted from `0`, the weight of `β i` is `2(t - i)`. -/
def lyap (t : ℕ) (β : Fin t → ℤ) (j : ℤ) : ℤ :=
  (∑ i : Fin t, 2 * ((t : ℤ) - i) * β i) - (max 0 ((t : ℤ) + 1 - j)) ^ 2

/-- `ᾱ = (β_1 + 1, …, β_{d-1} + 1, β_{d+1}, …, β_t)` (Theorem 5.6, Case 2), with `d` counted
from `0` and a final zero row: row `i < d` is `β i + 1`, row `i ≥ d` is `β (i + 1)`, and the
last row is `0`. -/
def koszulAlpha (t : ℕ) (β : Fin t → ℤ) (d : Fin t) : Fin t → ℤ :=
  fun i =>
    if i < d then β i + 1
    else if h : i.val + 1 < t then β ⟨i.val + 1, h⟩ else 0

end KPOrth

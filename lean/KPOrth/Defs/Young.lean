-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Order.Monotone.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Order.Group.Int

/-!
# Young diagrams as row-length vectors

A Young diagram with at most `h` rows is written as its vector of row lengths
`β : Fin h → ℤ`, weakly decreasing and nonnegative. Row `i` of the paper (counted from `1`) is
`β ⟨i - 1, _⟩` here (counted from `0`).

* `InYD w β` is membership in the paper's `YD_h^w` (Section 2.1): at most `h` rows, all of
  length at most `w`.
-/

@[expose] public section

namespace KPOrth

/-- `β ∈ YD_h^w` (Section 2.1): the row lengths `β` are weakly decreasing, nonnegative and at
most `w`. -/
def InYD {h : ℕ} (w : ℤ) (β : Fin h → ℤ) : Prop :=
  Antitone β ∧ (∀ i, 0 ≤ β i) ∧ ∀ i, β i ≤ w

end KPOrth

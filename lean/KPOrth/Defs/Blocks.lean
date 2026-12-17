-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KPOrth.Defs.Young
public import KPOrth.Defs.Weights

/-!
# The generating weights of the Kuznetsov–Polishchuk blocks (Section 2.4, (2.5)–(2.7))

A generator `𝒰^{(ν; μ)}` of a block on `OGr(k, V)` is recorded by its outer weight `ν : Fin k → ℚ`
(the `𝒰_k^∨`-weight) and its inner weight `μ : Fin l → ℚ` (`l = n - k`).

* `InnerYD Dom a μ` is `μ ∈ YD_l^{Spin, a}` (Section 2.1): `Dom μ` is the `Spin(N - 2k)`-dominance of
  `μ`, kept as a parameter (no row changes inner weights); every entry has absolute value at most
  `a`, and every entry has the integrality of `a`.
* `OuterYD h w base ν` says `ν = λ + base^k` with `λ ∈ YD_h^w` written with `k` rows (rows of index
  `≥ h` are zero).
* `InBlockInt`, `InBigInt`, `InBlockHalf`, `InBigHalf` are the small and enlarged blocks
  `ℬ_t, ℬ̃_t, ℬ_{t+1/2}, ℬ̃_{t+1/2}` of (2.5), `0 ≤ t ≤ k - 1`.
* `InTopTail N k t` is the top tail block `ℬ_t`, `k ≤ t ≤ N - k - 2`, and `InTopBig N k` the
  enlarged top block `ℬ̃_k` (Section 2.4).
* `twist1 ν = ν + (1^k)` is the outer weight of `𝒰^{(ν; μ)} ⊗ 𝒪(1)`.
-/

@[expose] public section

namespace KPOrth

/-- `μ ∈ YD_l^{Spin, a}` (Section 2.1): `Dom μ`, `|μ_j| ≤ a` for every `j`, and every `μ_j` has
the integrality of `a`. -/
def InnerYD {l : ℕ} (Dom : (Fin l → ℚ) → Prop) (a : ℚ) (μ : Fin l → ℚ) : Prop :=
  Dom μ ∧ (∀ j, |μ j| ≤ a) ∧ ∀ j, ∃ z : ℤ, μ j = a + z

/-- `ν = λ + base^k` with `λ ∈ YD_h^w`, written with `k` rows (rows of index `≥ h` are zero). -/
def OuterYD {k : ℕ} (h : ℕ) (w : ℤ) (base : ℚ) (ν : Fin k → ℚ) : Prop :=
  ∃ lam : Fin k → ℤ, InYD w lam ∧ (∀ i : Fin k, h ≤ i.val → lam i = 0) ∧
    ∀ i, ν i = lam i + base

/-- The small integer block `ℬ_t` of (2.5): `(λ + t^k; μ)`, `λ ∈ YD_t^{w_t}`,
`μ ∈ YD_{n-k}^{Spin, a_t}`. -/
def InBlockInt {l : ℕ} (N k t : ℕ) (Dom : (Fin l → ℚ) → Prop) (ν : Fin k → ℚ) (μ : Fin l → ℚ) :
    Prop :=
  OuterYD t (wt N k t) t ν ∧ InnerYD Dom (aInt k t) μ

/-- The enlarged integer block `ℬ̃_t` of (2.5): width `w_t + 1`. -/
def InBigInt {l : ℕ} (N k t : ℕ) (Dom : (Fin l → ℚ) → Prop) (ν : Fin k → ℚ) (μ : Fin l → ℚ) :
    Prop :=
  OuterYD t (wt N k t + 1) t ν ∧ InnerYD Dom (aInt k t) μ

/-- The small half-integer block `ℬ_{t+1/2}` of (2.5): `(α + (t + 1/2)^k; μ)`, `α ∈ YD_t^{w_t}`,
`μ ∈ YD_{n-k}^{Spin, a_{t+1/2}}`. -/
def InBlockHalf {l : ℕ} (N k t : ℕ) (Dom : (Fin l → ℚ) → Prop) (ν : Fin k → ℚ) (μ : Fin l → ℚ) :
    Prop :=
  OuterYD t (wt N k t) ((t : ℚ) + 1 / 2) ν ∧ InnerYD Dom (aHalf k t) μ

/-- The enlarged half-integer block `ℬ̃_{t+1/2}` of (2.5): width `w_t + 1`. -/
def InBigHalf {l : ℕ} (N k t : ℕ) (Dom : (Fin l → ℚ) → Prop) (ν : Fin k → ℚ) (μ : Fin l → ℚ) :
    Prop :=
  OuterYD t (wt N k t + 1) ((t : ℚ) + 1 / 2) ν ∧ InnerYD Dom (aHalf k t) μ

/-- The top tail block `ℬ_t`, `k ≤ t ≤ N - k - 2` (Section 2.4):
`(λ_1, …, λ_{k-1}, t; 0)` with `N - k - 2 ≥ λ_1 ≥ ⋯ ≥ λ_{k-1} ≥ t`. -/
def InTopTail {l : ℕ} (N k t : ℕ) (ν : Fin k → ℚ) (μ : Fin l → ℚ) : Prop :=
  (∀ i, ∃ z : ℤ, ν i = z) ∧ Antitone ν ∧ (∀ i, ν i ≤ (N : ℚ) - k - 2) ∧ (∀ i, (t : ℚ) ≤ ν i) ∧
    (∀ i : Fin k, i.val + 1 = k → ν i = t) ∧ ∀ j, μ j = 0

/-- The enlarged top block `ℬ̃_k` (Section 2.4):
`(λ_1, …, λ_k; 0)` with `N - k - 1 ≥ λ_1 ≥ ⋯ ≥ λ_k ≥ k`. -/
def InTopBig {l : ℕ} (N k : ℕ) (ν : Fin k → ℚ) (μ : Fin l → ℚ) : Prop :=
  (∀ i, ∃ z : ℤ, ν i = z) ∧ Antitone ν ∧ (∀ i, ν i ≤ (N : ℚ) - k - 1) ∧ (∀ i, (k : ℚ) ≤ ν i) ∧
    ∀ j, μ j = 0

/-- `ν + (1^k)`: the outer weight of `𝒰^{(ν; μ)} ⊗ 𝒪(1)`. -/
def twist1 {k : ℕ} (ν : Fin k → ℚ) : Fin k → ℚ := fun i => ν i + 1

/-! ### Block inclusions in Section 6

For a property `InA ν μ` ("`𝒰^{(ν; μ)}` lies in `𝒜`"), a block, or its twist, is contained in `𝒜`
when every one of its generators is. -/

/-- `𝒜_t(1) ⊆ 𝒜`: every twisted generator of `ℬ_t` lies in `𝒜`. -/
def TwIntIn {l : ℕ} (N k t : ℕ) (Dom : (Fin l → ℚ) → Prop)
    (InA : (Fin k → ℚ) → (Fin l → ℚ) → Prop) : Prop :=
  ∀ ν μ, InBlockInt N k t Dom ν μ → InA (twist1 ν) μ

/-- `𝒜_{t+1/2}(1) ⊆ 𝒜`: every twisted generator of `ℬ_{t+1/2}` lies in `𝒜`. -/
def TwHalfIn {l : ℕ} (N k t : ℕ) (Dom : (Fin l → ℚ) → Prop)
    (InA : (Fin k → ℚ) → (Fin l → ℚ) → Prop) : Prop :=
  ∀ ν μ, InBlockHalf N k t Dom ν μ → InA (twist1 ν) μ

/-- `Ã_t ⊆ 𝒜`: every generator of `ℬ̃_t` (for `t < k`), or of `ℬ̃_k` (for `t = k`), lies in `𝒜`. -/
def BigIntIn {l : ℕ} (N k t : ℕ) (Dom : (Fin l → ℚ) → Prop)
    (InA : (Fin k → ℚ) → (Fin l → ℚ) → Prop) : Prop :=
  if t < k then ∀ ν μ, InBigInt N k t Dom ν μ → InA ν μ
  else ∀ ν μ, InTopBig N k ν μ → InA ν μ

/-- `Ã_{t+1/2} ⊆ 𝒜`: every generator of `ℬ̃_{t+1/2}` lies in `𝒜`. -/
def BigHalfIn {l : ℕ} (N k t : ℕ) (Dom : (Fin l → ℚ) → Prop)
    (InA : (Fin k → ℚ) → (Fin l → ℚ) → Prop) : Prop :=
  ∀ ν μ, InBigHalf N k t Dom ν μ → InA ν μ

/-- `𝒜_{≥k}(1) ⊆ 𝒜`: every twisted generator of every top tail block lies in `𝒜`. -/
def TopTwIn {l : ℕ} (N k : ℕ) (InA : (Fin k → ℚ) → (Fin l → ℚ) → Prop) : Prop :=
  ∀ t : ℕ, ∀ ν μ, k ≤ t → (t : ℚ) ≤ (N : ℚ) - k - 2 → InTopTail N k t ν μ → InA (twist1 ν) μ

end KPOrth

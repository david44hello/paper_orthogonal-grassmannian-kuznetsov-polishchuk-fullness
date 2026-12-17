-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KPOrth.Defs.Young
public import KPOrth.Defs.Weights
public import KPOrth.Defs.Lyapunov
public import KPOrth.Defs.Blocks
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Triangulated.Triangulated
public import KPOrth.Proofs.Induction
public import KPOrth.Proofs.Arith
public import KPOrth.Proofs.BBW
public import KPOrth.Proofs.Lyapunov
public import KPOrth.Proofs.Blocks
public import KPOrth.Proofs.Section6
public import KPOrth.Proofs.Case2

/-!
# The paper's claims

One theorem per formalized claim of the paper, named by the paper's numbering.

The paper works in bounded derived categories of coherent sheaves on orthogonal Grassmannians and
flag varieties, with `Spin(V)`-equivariant vector bundles, and uses the Borel–Weil–Bott theorem
and Kuznetsov's Clifford filtrations of spinor bundles; these are not formalized here. The rows
below are selected combinatorial, linear-algebraic and categorical steps of the paper, proved for
all parameters:

* the sign identities behind the type-`D` chirality cancellation (Section 2.3, Lemma 2.3(2));
* the block parameters of Section 2.4 and their identities used in Sections 4.2, 5 and 6;
* the generating weights of the blocks: (2.6), (2.7), the direct inclusions of Proposition 4.2 and
  the inclusion `𝒜_{T-1}(1) ⊆ Ã_T` of Corollary 5.7;
* the purity margin (3.4) and the weight computations to which the paper applies the
  Borel–Weil–Bott theorem in Lemmas 3.1, 3.4, Theorem 4.1 and Lemma 5.4;
* the linear algebra of Proposition 5.1: no nonzero `SO`-invariant alternating form;
* the Lyapunov functional of Theorem 5.6: its strict decrease along every dependency edge, and the
  resulting elimination, for any property `InD β j` ("`X(j, β; μ) ∈ 𝒟_t^unm`") with the inputs
  the paper derives from Propositions 5.2, 5.5 and Lemmas 5.3, 5.4;
* the interlocking induction of Section 6 on generating weights, from the inputs of
  Propositions 4.2, 4.3 and Corollary 5.7;
* the final step of Theorem 1.2 in an arbitrary pretriangulated category.
-/

@[expose] public section

namespace KPOrth

open Finset

/-! ## Signs and block parameters -/

/-- Lemma 2.3(2) and Section 1.3, item 2 (type-`D` chirality cancellation): negating `t`
coordinates and dualizing in `Spin(2(n - k + t))` give `(-1)^t (-1)^{n-k+t} = (-1)^{n-k}`. -/
theorem lemma_2_3_chirality (n k t : ℕ) (hk : k ≤ n) :
    (-1 : ℤ) ^ t * (-1) ^ (n - k + t) = (-1) ^ (n - k) :=
  lemma_2_3_chirality_proof n k t hk

/-- Section 2.3: ambient and residual dualizations contribute `(-1)^n` and `(-1)^{n-m}`, giving
the relative chirality change `(-1)^n (-1)^{n-m} = (-1)^m`. -/
theorem sec_2_3_relative_chirality (n m : ℕ) (hm : m ≤ n) :
    (-1 : ℤ) ^ n * (-1) ^ (n - m) = (-1) ^ m :=
  sec_2_3_relative_chirality_proof n m hm

/-- Section 2.4: `2 a_t ≤ k - t`, with equality iff `k - t` is even, and `2 a_{t+1/2} ≤ k - t`,
with equality iff `k - t` is odd (`0 ≤ t ≤ k - 1`). -/
theorem sec_2_4_two_a_bounds (k t : ℕ) (ht : t < k) :
    (2 * aInt k t ≤ ((k - t : ℕ) : ℚ) ∧ (2 * aInt k t = ((k - t : ℕ) : ℚ) ↔ Even (k - t))) ∧
    (2 * aHalf k t ≤ ((k - t : ℕ) : ℚ) ∧ (2 * aHalf k t = ((k - t : ℕ) : ℚ) ↔ Odd (k - t))) :=
  sec_2_4_two_a_bounds_proof k t ht

/-- The block-parameter identities used in Proposition 4.2 (`a_1 + 1/2 = a_{1/2}`,
`a_{3/2} + 1/2 = a_0`, and `a_0 = a_1` for odd `k`, `a_{1/2} = a_{3/2}` for even `k`), in
Section 5 (`a_{t-1+τ} = a_tgt + 1` with `a_tgt = (k - t - 1)/2`) and in Corollary 5.7
(`a_t = a_{t+1}` for odd `k - t`, `a_{t+1/2} = a_{t+3/2}` for even `k - t`). -/
theorem block_param_identities (k t : ℕ) (hk : 2 ≤ k) (ht : t < k) :
    aInt k 1 + 1 / 2 = aHalf k 0 ∧ aHalf k 1 + 1 / 2 = aInt k 0 ∧
    (Odd k → aInt k 0 = aInt k 1) ∧ (Even k → aHalf k 0 = aHalf k 1) ∧
    (Odd (k - t) →
      aInt k (t + 1) = aInt k t ∧ aInt k t = ((k : ℚ) - t - 1) / 2 ∧
      (1 ≤ t → aInt k (t - 1) = aInt k t + 1)) ∧
    (Even (k - t) →
      aHalf k (t + 1) = aHalf k t ∧ aHalf k t = ((k : ℚ) - t - 1) / 2 ∧
      (1 ≤ t → aHalf k (t - 1) = aHalf k t + 1)) :=
  block_param_identities_proof k t hk ht

/-- Section 4.3 and Theorem 5.6, Case 2: for `1 ≤ k ≤ n + 2e - 2` (`N = 2n + 2e`,
`e ∈ {0, 1/2}`) and `0 ≤ t ≤ k - 1`, `w_t = N - k - 2 - t ≥ N - 2k - 1 ≥ 2`, and
`w_t + k - 1 = N - 3 - t ≤ N - 4` when `t ≥ 1`. -/
theorem sec_4_3_wt_bounds (n N k t : ℕ) (e : ℚ) (he : e = 0 ∨ e = 1 / 2)
    (hN : (N : ℚ) = 2 * n + 2 * e) (hk : (k : ℚ) ≤ n + 2 * e - 2) (ht : t < k) :
    (N : ℤ) - 2 * k - 1 ≤ wt N k t ∧ 2 ≤ wt N k t ∧
    (1 ≤ t → wt N k t + k - 1 = (N : ℤ) - 3 - t ∧ (N : ℤ) - 3 - t ≤ (N : ℤ) - 4) :=
  sec_4_3_wt_bounds_proof n N k t e he hN hk ht

/-! ## Generating weights of the blocks -/

/-- (2.6): the union of the top tail blocks `ℬ_t`, `k ≤ t ≤ N - k - 2`, is the set of generating
weights `(λ; 0)` with `λ` integral and `N - k - 2 ≥ λ_1 ≥ ⋯ ≥ λ_k ≥ k`. -/
theorem eq_2_6_top_union {l : ℕ} (N k : ℕ) (hk : 1 ≤ k) (ν : Fin k → ℚ) (μ : Fin l → ℚ) :
    (∃ t : ℕ, k ≤ t ∧ (t : ℚ) ≤ (N : ℚ) - k - 2 ∧ InTopTail N k t ν μ) ↔
    ((∀ i, ∃ z : ℤ, ν i = z) ∧ Antitone ν ∧ (∀ i, ν i ≤ (N : ℚ) - k - 2) ∧
      (∀ i, (k : ℚ) ≤ ν i) ∧ ∀ j, μ j = 0) :=
  eq_2_6_top_union_proof N k hk ν μ

/-- (2.7): `𝒜_{≥k}(1) ⊆ Ã_k` on generating weights: if `N - k - 2 ≥ λ_1 ≥ ⋯ ≥ λ_k ≥ k` (integral),
then `(λ + 1^k; 0) ∈ ℬ̃_k`. -/
theorem eq_2_7_top_twist {l : ℕ} (N k : ℕ) (ν : Fin k → ℚ) (μ : Fin l → ℚ)
    (hν : (∀ i, ∃ z : ℤ, ν i = z) ∧ Antitone ν ∧ (∀ i, ν i ≤ (N : ℚ) - k - 2) ∧
      (∀ i, (k : ℚ) ≤ ν i) ∧ ∀ j, μ j = 0) :
    InTopBig N k (twist1 ν) μ :=
  eq_2_7_top_twist_proof N k ν μ hν

/-- Corollary 5.7, last step: `𝒜_{T-1}(1) ⊆ Ã_T` as an inclusion of generating weights, because
`a_t = a_{t+1}` (odd `k - t`) and `a_{t+1/2} = a_{t+3/2}` (even `k - t`): for odd `k - t`,
`ℬ_t(1) ⊆ ℬ̃_{t+1}` (and `ℬ_{k-1}(1) ⊆ ℬ̃_k` at `t = k - 1`); for even `k - t`,
`ℬ_{t+1/2}(1) ⊆ ℬ̃_{t+3/2}`. -/
theorem cor_5_7_twist_inclusion {l : ℕ} (N k t : ℕ) (Dom : (Fin l → ℚ) → Prop)
    (ν : Fin k → ℚ) (μ : Fin l → ℚ) :
    (Odd (k - t) → t + 2 ≤ k → InBlockInt N k t Dom ν μ →
      InBigInt N k (t + 1) Dom (twist1 ν) μ) ∧
    (t + 1 = k → InBlockInt N k t Dom ν μ → InTopBig N k (twist1 ν) μ) ∧
    (Even (k - t) → t + 2 ≤ k → InBlockHalf N k t Dom ν μ →
      InBigHalf N k (t + 1) Dom (twist1 ν) μ) :=
  cor_5_7_twist_inclusion_proof N k t Dom ν μ

/-- Proposition 4.2, the direct inclusions (`2 ≤ k ≤ n + 2e - 2`, i.e. `2k + 3 ≤ N`): for even `k`,
`𝒜_{1/2}(1) ⊆ 𝒜_{3/2}` (as `a_{1/2} = a_{3/2}`) and every generator of `𝒜_0(1)` with
`|μ_j| ≤ k/2 - 1` lies in `𝒜_1`; for odd `k`, `𝒜_0(1) ⊆ 𝒜_1` (as `a_0 = a_1`) and every generator
of `𝒜_{1/2}(1)` with `|μ_j| ≤ k/2 - 1` lies in `𝒜_{3/2}`. -/
theorem prop_4_2_twist_inclusions {l : ℕ} (N k : ℕ) (hk : 2 ≤ k) (hN : 2 * k + 3 ≤ N)
    (Dom : (Fin l → ℚ) → Prop) (ν : Fin k → ℚ) (μ : Fin l → ℚ) :
    (Even k → InBlockHalf N k 0 Dom ν μ → InBlockHalf N k 1 Dom (twist1 ν) μ) ∧
    (Even k → InBlockInt N k 0 Dom ν μ → (∀ j, |μ j| ≤ (k : ℚ) / 2 - 1) →
      InBlockInt N k 1 Dom (twist1 ν) μ) ∧
    (Odd k → InBlockInt N k 0 Dom ν μ → InBlockInt N k 1 Dom (twist1 ν) μ) ∧
    (Odd k → InBlockHalf N k 0 Dom ν μ → (∀ j, |μ j| ≤ (k : ℚ) / 2 - 1) →
      InBlockHalf N k 1 Dom (twist1 ν) μ) :=
  prop_4_2_twist_inclusions_proof N k hk hN Dom ν μ

/-! ## Section 3: purity -/

/-- The exact purity margin (3.4): for `0 ≤ t ≤ k - 1` and `a ∈ {a_t, a_{t+1/2}}`,
`(2a + N - 2k) - w_t = (2a - m) + 2 ≥ 1` (`m = k - t`), and in the matched-parity case
`2a = m` (even `m` for `a_t`, odd `m` for `a_{t+1/2}`), `(2a + N - 2k) - (w_t + 1) = 1`. -/
theorem eq_3_4_purity_margin (N k t : ℕ) (ht : t < k) :
    1 ≤ 2 * aInt k t + N - 2 * k - (wt N k t : ℚ) ∧
    1 ≤ 2 * aHalf k t + N - 2 * k - (wt N k t : ℚ) ∧
    (Even (k - t) → 2 * aInt k t + N - 2 * k - ((wt N k t : ℚ) + 1) = 1) ∧
    (Odd (k - t) → 2 * aHalf k t + N - 2 * k - ((wt N k t : ℚ) + 1) = 1) :=
  eq_3_4_purity_margin_proof N k t ht

/-- Proof of Theorem 1.1, the top tail blocks `k ≤ t ≤ N - k - 2`: with `a = 0` and
`w = N - k - 2 - t`, the purity margin is `(N - 2k) - w = t - k + 2 ≥ 2`. -/
theorem thm_1_1_top_tail_margin (N k t : ℕ) (hkt : k ≤ t) :
    ((N : ℤ) - 2 * k) - ((N : ℤ) - k - 2 - t) = (t : ℤ) - k + 2 ∧ 2 ≤ (t : ℤ) - k + 2 :=
  thm_1_1_top_tail_margin_proof N k t hkt

/-- Lemma 3.1, the vanishing and degree-`0` cases. Let `ε ∈ {0, 1/2}`, `γ_t ∈ ε + ℤ` with
`γ_t ≥ ε - m`. If `γ_t < ε`, then `t - 1 - γ_t` lies in `{t - ε, t + 1 - ε, …, k - 1 - ε}` (the
first `m` entries of `(-ε)^m + ρ_{GL_k}`, `k = m + t`), so the weight is singular; if
`γ_t ≥ ε`, then `t - 1 - γ_t < t - ε`, so the weight is already dominant. -/
theorem lemma_3_1_collision (t m : ℕ) (ε γt : ℚ) (hε : ε = 0 ∨ ε = 1 / 2)
    (hint : ∃ z : ℤ, γt = z + ε) (hlow : ε - m ≤ γt) :
    (γt < ε → ∃ i : ℕ, i < m ∧ (t : ℚ) - 1 - γt = t - ε + i) ∧
    (ε ≤ γt → (t : ℚ) - 1 - γt < t - ε) :=
  lemma_3_1_collision_proof t m ε γt hε hint hlow

/-- Lemma 3.4, the Borel–Weil–Bott weight core. On the fibre `OGr(t, 2l + 2e)` with
`l = t + l'` (`l' = n - k`) and `ρ = ρ_{Spin(2l+2e)}`, let `γ` be weakly decreasing with
`γ_i ≥ a - w`, let `η, μ` have entries of absolute value at most `a`, and assume the purity
margin `(2a + N - 2k) - w ≥ 1`, where `N - 2k = 2(l' + e)`. If the multiset of absolute values
of `(γ; η) + ρ` equals that of `((a)^t; μ) + ρ`, then `γ = (a)^t`. -/
theorem lemma_3_4_bbw_core (t l' : ℕ) (e a w : ℚ) (he : 0 ≤ e) (ha : 0 ≤ a)
    (γ : Fin t → ℚ) (hγ : Antitone γ) (hγw : ∀ i, a - w ≤ γ i)
    (hmargin : w + 1 ≤ 2 * a + 2 * (l' + e))
    (η μ : Fin l' → ℚ) (hη : ∀ j, |η j| ≤ a) (hμ : ∀ j, |μ j| ≤ a)
    (hmult : univ.val.map (fun i => |(Fin.append γ η + rhoSpin (t + l') e) i|) =
      univ.val.map (fun i => |(Fin.append (fun _ : Fin t => a) μ + rhoSpin (t + l') e) i|)) :
    ∀ i, γ i = a :=
  lemma_3_4_bbw_core_proof t l' e a w he ha γ hγ hγw hmargin η μ hη hμ hmult

/-! ## Section 4: the orthogonal Clifford-staircase filtration -/

/-- Theorem 4.1(2), the bottom endpoint and the intermediate pieces. With `N = 2(l + m) + 2e`
(`l = n - m`), `a = m/2`, `K = N - m - 1` and `ρ_1 = l - 1 + e`:
* for `j = K - 2`, `ζ^{(K-2)}_1 + ρ_1 = (a - 1 - (K - 2)) + ρ_1 = -(a + ρ_1)`, the fibre degree is
  `d = N - 2m - 2` (`= 2l - 1` in type `B`, `2l - 2` in type `D`), and the placed shift is
  `(K - 2) - d = m - 1`;
* for every `0 ≤ j ≤ K - 3`, `|ζ^{(j)}_1 + ρ_1| = |a - 1 - j + ρ_1| ≤ ρ_1 + a - 1`. -/
theorem thm_4_1_2_endpoints (N m l : ℕ) (e a : ℚ) (he : e = 0 ∨ e = 1 / 2)
    (hN : (N : ℚ) = 2 * (l + m) + 2 * e) (ha : (m : ℚ) = 2 * a) :
    (a - 1 - (((N : ℚ) - m - 1) - 2)) + (l - 1 + e) = -(a + (l - 1 + e)) ∧
    ((N : ℚ) - 2 * m - 2 = 2 * l - 2 + 2 * e) ∧
    ((((N : ℚ) - m - 1) - 2) - ((N : ℚ) - 2 * m - 2) = (m : ℚ) - 1) ∧
    ∀ j : ℕ, (j : ℚ) + 3 ≤ (N : ℚ) - m - 1 →
      |a - 1 - j + (l - 1 + e)| ≤ (l - 1 + e) + a - 1 :=
  thm_4_1_2_endpoints_proof N m l e a he hN ha

/-- Theorem 4.1(3), the collisions and the `q`-bound. With `ρ_i = l - i + e` (`1 ≤ i ≤ l`,
paper's numbering), `ζ^{(j)}_1 + ρ_1 = a + ρ_{j+2}` for every `j` (an exact collision with the
entry `a + ρ_{j+2}` of `(a^{t-1}, μ) + ρ` when `j ≤ t - 2`, and with `μ_1 + ρ_{t+1}` when `j = t - 1`
and `μ_1 = a`); with `K = N - m - 1` and `m = k - t`, `(K - 2) - t = N - k - 3` and
`(K - 2) - (t - 1) = N - k - 2`. -/
theorem thm_4_1_3_collision (N k t l : ℕ) (e a : ℚ) (hkt : t ≤ k) :
    (∀ j : ℕ, (a - 1 - j) + ((l : ℚ) - 1 + e) = a + ((l : ℚ) - (j + 2) + e)) ∧
    ((((N : ℚ) - (k - t) - 1) - 2) - t = (N : ℚ) - k - 3) ∧
    ((((N : ℚ) - (k - t) - 1) - 2) - (t - 1) = (N : ℚ) - k - 2) :=
  thm_4_1_3_collision_proof N k t l e a hkt

/-- Theorem 4.1(3), the boundary piece (`t ≥ 1`, `μ_1 ≤ a - 1`). On `Spin(2l + 2e)` with
`l = t + l'`, the vector `v = ζ^{(t-1)} + ρ`, where `ζ^{(t-1)} = (a - t, a^{t-1}, μ)`, is
sorted into `u = ((a - 1)^t, μ) + ρ` by moving its first entry `(a - 1) + ρ_t` past the `t - 1`
entries `a + ρ_2, …, a + ρ_t`: `u` is strictly decreasing, `u_i = v_{i+1}` for `i < t - 1`,
`u_{t-1} = v_0`, `u` and `v` agree on the last `l'` coordinates, and `v` has exactly `t - 1`
inversions (the fibre degree `d = t - 1`). -/
theorem thm_4_1_3_boundary_sort (t l' : ℕ) (ht : 1 ≤ t) (e a : ℚ)
    (μ : Fin l' → ℚ) (hμ : Antitone μ) (hμa : ∀ j, μ j ≤ a - 1) :
    let v : Fin (t + l') → ℚ :=
      Fin.append (fun i : Fin t => if i.val = 0 then a - t else a) μ + rhoSpin (t + l') e
    let u : Fin (t + l') → ℚ :=
      Fin.append (fun _ : Fin t => a - 1) μ + rhoSpin (t + l') e
    StrictAnti u ∧
    (∀ i : Fin t, ∀ i' : Fin t, i'.val = i.val + 1 → u (Fin.castAdd l' i) = v (Fin.castAdd l' i')) ∧
    (∀ i : Fin t, i.val + 1 = t → ∀ i₀ : Fin t, i₀.val = 0 →
      u (Fin.castAdd l' i) = v (Fin.castAdd l' i₀)) ∧
    (∀ j : Fin l', u (Fin.natAdd t j) = v (Fin.natAdd t j)) ∧
    invCount v = t - 1 :=
  thm_4_1_3_boundary_sort_proof t l' ht e a μ hμ hμa

/-! ## Section 5: Koszul–Clifford elimination -/

/-- Proposition 5.1, the invariant-theory step: for `d ≥ 3` (`S_{N-4}` with `N - 4 ≥ 3` and
orthonormal basis `s_1, …, s_d`), `SO(d)` has no nonzero invariant alternating form, so
`(Λ^2 S_{N-4})^{SO} = 0`. Here `ω` is an alternating bilinear form on `K^d` (characteristic
`0`) invariant under every `g` with `gᵀ g = 1` and `det g = 1`. -/
theorem prop_5_1_no_invariant_two_form (K : Type*) [Field K] [CharZero K] (d : ℕ) (hd : 3 ≤ d)
    (ω : LinearMap.BilinForm K (Fin d → K)) (halt : ∀ v, ω v v = 0)
    (hinv : ∀ g : Matrix (Fin d) (Fin d) K, g.transpose * g = 1 → g.det = 1 →
      ∀ v w, ω (g.mulVec v) (g.mulVec w) = ω v w) :
    ω = 0 :=
  prop_5_1_no_invariant_two_form_proof K d hd ω halt hinv

/-- Lemma 5.4(2)–(3), the weight bounds (`τ ∈ {0, 1/2}`, `T = t + 1 + τ`, `w_t = N - k - 2 - t`).
For the term `a` of the right resolution with landing position `k`, `w_1 = a - k + t + 1 + τ`:
if `a ≤ N - j` with `j ≥ t + 3`, then `w_1 ≤ N - k - 2 + τ`; if `a ≤ N - t - 2`, then
`w_1 ≤ N - k - 1 + τ`, with equality iff `a = N - t - 2`, where
`η_1 = -a + k - 1 = -(w_t + 1)`. -/
theorem lemma_5_4_weight_bounds (N k t j : ℕ) (τ : ℚ) (aa : ℕ) :
    ((t + 3 ≤ j → aa + j ≤ N → (aa : ℚ) - k + t + 1 + τ ≤ (N : ℚ) - k - 2 + τ) ∧
     (aa + t + 2 ≤ N → (aa : ℚ) - k + t + 1 + τ ≤ (N : ℚ) - k - 1 + τ ∧
       ((aa : ℚ) - k + t + 1 + τ = (N : ℚ) - k - 1 + τ ↔ aa + t + 2 = N)) ∧
     (aa + t + 2 = N → -(aa : ℤ) + k - 1 = -(wt N k t + 1))) :=
  lemma_5_4_weight_bounds_proof N k t j τ aa

/-- Theorem 5.6, Case 1: for `j ∈ {t + 1, t + 2}` and `1 ≤ j' ≤ t`, `L(β, j') ≤ L(β, j) - 1`
(the paper computes the difference `-(t + 1 - j')^2`). -/
theorem thm_5_6_case1 (t : ℕ) (β : Fin t → ℤ) (j j' : ℤ) (hj : j = t + 1 ∨ j = t + 2)
    (hj'1 : 1 ≤ j') (hj't : j' ≤ t) :
    lyap t β j' + 1 ≤ lyap t β j :=
  thm_5_6_case1_proof t β j j' hj hj'1 hj't

/-- Theorem 5.6, Case 2, the Koszul parameters. For `β ∈ YD_t^{w}` and `d` (counted from `0`),
`ᾱ ∈ YD_{t-1}^{w+1}` (its padding row is `0`); the first `t - 1` entries of
`(ᾱ - 1) + ρ_{GL_{k-1}}` are `η` with `η_d` deleted; and the last entry
`b' - j' = β_d + k - 1 - 2r - j'` equals `η_d + Δ` with `Δ = d - j' - 2r` (paper's numbering). -/
theorem thm_5_6_koszul_params (k t : ℕ) (w : ℤ) (β : Fin t → ℤ) (hβ : InYD w β) (d : Fin t) :
    InYD (w + 1) (koszulAlpha t β d) ∧
    (∀ i : Fin t, i.val + 1 = t → koszulAlpha t β d i = 0) ∧
    (∀ i i' : Fin t, i.val + 1 < t → (i'.val = if i.val < d.val then i.val else i.val + 1) →
      koszulAlpha t β d i - 1 + ((k : ℤ) - 2 - i) = etaGL k β i') ∧
    (∀ r j' : ℤ, β d + k - 1 - 2 * r - j' = etaGL k β d + (((d : ℤ) + 1) - j' - 2 * r)) :=
  thm_5_6_koszul_params_proof k t w β hβ d

/-- Theorem 5.6, Case 2 (Subcases 2a–2c): the Lyapunov functional strictly decreases along
every dependency edge. Let `β, γ` be weakly decreasing, `d` counted from `0`, `r ≥ 0`,
`1 ≤ j' ≤ t + 2`, `(r, j') ≠ (0, d + 1)`, and let `η(γ)` arise from `η(β)` by deleting `η_d`
and inserting `X' = η_d + Δ`, `Δ = (d + 1) - j' - 2r` (the Borel–Weil–Bott sorting along
`ℙ(𝒰_k/𝒰_1)`). Then `L(γ, j') ≤ L(β, d + 1) - 1`. -/
theorem thm_5_6_lyapunov (k t : ℕ) (β γ : Fin t → ℤ) (hβ : Antitone β) (hγ : Antitone γ)
    (d : Fin t) (r j' : ℤ) (hr : 0 ≤ r) (hj'1 : 1 ≤ j') (hj'2 : j' ≤ t + 2)
    (hne : ¬ (r = 0 ∧ j' = (d : ℤ) + 1))
    (himg : univ.image (etaGL k γ) =
      insert (etaGL k β d + (((d : ℤ) + 1) - j' - 2 * r))
        ((univ.image (etaGL k β)).erase (etaGL k β d))) :
    lyap t γ j' + 1 ≤ lyap t β ((d : ℤ) + 1) :=
  thm_5_6_lyapunov_proof k t β γ hβ hγ d r j' hr hj'1 hj'2 hne himg

/-- Theorem 5.6, Case 2, the range of the surviving terms. Let `β ∈ YD_t^w`, `γ` weakly decreasing, `d`
counted from `0`, `r ≥ 0`, `j' ≥ 0`, and let `η(γ)` arise from `η(β)` by deleting `η_d` and inserting
`X' = η_d + Δ`, `Δ = (d + 1) - j' - 2r`, with `X' ≥ k - 1 - t` (above the fixed entries
`k - 2 - t, …, 1, 0` of `(ᾱ - 1; b' - j') + ρ_{GL_{k-1}}`). Then `γ ∈ YD_t^w` if `j' ≥ 1`, `γ ∈ YD_t^{w+1}`
if `j' = 0`, and `(r, j') = (0, d + 1)` gives back `γ = β`. -/
theorem thm_5_6_case2_range (k t : ℕ) (w : ℤ) (β γ : Fin t → ℤ) (hβ : InYD w β) (hγ : Antitone γ)
    (d : Fin t) (r j' : ℤ) (hr : 0 ≤ r) (hj' : 0 ≤ j')
    (hx : (k : ℤ) - 1 - t ≤ etaGL k β d + (((d : ℤ) + 1) - j' - 2 * r))
    (himg : univ.image (etaGL k γ) =
      insert (etaGL k β d + (((d : ℤ) + 1) - j' - 2 * r))
        ((univ.image (etaGL k β)).erase (etaGL k β d))) :
    (1 ≤ j' → InYD w γ) ∧ (j' = 0 → InYD (w + 1) γ) ∧ (r = 0 → j' = (d : ℤ) + 1 → γ = β) :=
  thm_5_6_case2_range_proof k t w β γ hβ hγ d r j' hr hj' hx himg

/-- Theorem 5.6, the elimination. Let `InD β j` be any property ("`X(j, β; μ) ∈ 𝒟_t^unm`") such
that
* (Proposition 5.5) for `β ∈ YD_t^w` and `j ∈ {t + 1, t + 2}`: if `InD β j'` for every
  `1 ≤ j' ≤ t` with `j' ≡ j (mod 2)`, then `InD β j`;
* (Case 2: the Koszul complex `E_b^•`, the sequences (5.3), formula (5.5) and Lemmas 5.3, 5.4)
  for `β ∈ YD_t^w` and `d` (counted from `0`): if `InD γ j'` for every weakly decreasing `γ` and
  `1 ≤ j' ≤ t + 2` that arise from `(β, d)` as in `thm_5_6_lyapunov` with some `r ≥ 0`,
  `(r, j') ≠ (0, d + 1)`, and inserted value `X' ≥ k - 1 - t` (the regular terms above the fixed
  entries), then `InD β (d + 1)`. That such `γ` lie in `YD_t^w` is proved (`thm_5_6_case2_range`),
  not assumed.

Then `InD β j` for every `(β, j) ∈ 𝓘_t`, i.e. `β ∈ YD_t^w` and `1 ≤ j ≤ t + 2`. -/
theorem thm_5_6_elimination (k t : ℕ) (w : ℤ) (InD : (Fin t → ℤ) → ℤ → Prop)
    (h55 : ∀ β, InYD w β → ∀ j : ℤ, (j = t + 1 ∨ j = t + 2) →
      (∀ j' : ℤ, 1 ≤ j' → j' ≤ t → (j' - j) % 2 = 0 → InD β j') → InD β j)
    (hkoszul : ∀ β, InYD w β → ∀ d : Fin t,
      (∀ γ : Fin t → ℤ, Antitone γ → ∀ j' : ℤ, 1 ≤ j' → j' ≤ t + 2 →
        (∃ r : ℤ, 0 ≤ r ∧ ¬ (r = 0 ∧ j' = (d : ℤ) + 1) ∧
          (k : ℤ) - 1 - t ≤ etaGL k β d + (((d : ℤ) + 1) - j' - 2 * r) ∧
          univ.image (etaGL k γ) =
            insert (etaGL k β d + (((d : ℤ) + 1) - j' - 2 * r))
              ((univ.image (etaGL k β)).erase (etaGL k β d))) →
        InD γ j') →
      InD β ((d : ℤ) + 1)) :
    ∀ β, InYD w β → ∀ j : ℤ, 1 ≤ j → j ≤ t + 2 → InD β j :=
  thm_5_6_elimination_proof k t w InD h55 hkoszul

/-! ## Section 6: the interlocking induction and Theorem 1.2 -/

/-- Section 6, the interlocking integer-first induction `(P_t)`, `0 ≤ t ≤ k - 1`, on generating
weights. Let `InA ν μ` be any property ("`𝒰^{(ν; μ)}` lies in `𝒜`"); `TwIntIn t`, `TwHalfIn t`,
`BigIntIn t`, `BigHalfIn t` and `TopTwIn` say that every generator of `𝒜_t(1)`, `𝒜_{t+1/2}(1)`,
`Ã_t` (`Ã_k` for `t = k`), `Ã_{t+1/2}` and `𝒜_{≥k}(1)` satisfies `InA` (`Defs/Blocks.lean`); the
untwisted blocks lie in `𝒜` by definition. Assume (for `2 ≤ k`):
* (Proposition 4.2) `𝒜_0(1), 𝒜_{1/2}(1), Ã_1, Ã_{3/2} ⊆ 𝒜`;
* (Proposition 4.3(1), `k - t` even) `𝒟_t^even ⊆ 𝒜` gives `𝒜_t(1) ⊆ 𝒜` and `Ã_{t+1} ⊆ 𝒜`;
* (Proposition 4.3(2), `k - t` odd) `𝒟_t^odd ⊆ 𝒜` gives `𝒜_{t+1/2}(1) ⊆ 𝒜`, and `Ã_{t+3/2} ⊆ 𝒜` if
  `t ≤ k - 2`;
* (Corollary 5.7(1), `k - t` odd) `𝒟_t^unm ⊆ 𝒜` gives `Ã_{t+1} ⊆ 𝒜`;
* (Corollary 5.7(2), `k - t` even) `𝒟_t^unm ⊆ 𝒜` gives `Ã_{t+3/2} ⊆ 𝒜`.
Then `𝒜(1) ⊆ 𝒜`: `𝒜_t(1), 𝒜_{t+1/2}(1) ⊆ 𝒜` for every `t < k`, and `𝒜_{≥k}(1) ⊆ 𝒜`. The inclusions
`𝒜_{T-1}(1) ⊆ Ã_T` of Corollary 5.7 and (2.7) are not assumed: they hold on generating weights. -/
theorem sec_6_twist_closed {l : ℕ} (N k : ℕ) (hk : 2 ≤ k) (Dom : (Fin l → ℚ) → Prop)
    (InA : (Fin k → ℚ) → (Fin l → ℚ) → Prop)
    (h42 : TwIntIn N k 0 Dom InA ∧ TwHalfIn N k 0 Dom InA ∧ BigIntIn N k 1 Dom InA ∧
      BigHalfIn N k 1 Dom InA)
    (h43e : ∀ t, 1 ≤ t → t + 1 ≤ k → Even (k - t) →
      (∀ s, s < t → TwIntIn N k s Dom InA) → BigIntIn N k t Dom InA →
      (∀ s, s < t → TwHalfIn N k s Dom InA) → BigHalfIn N k t Dom InA →
      TwIntIn N k t Dom InA ∧ BigIntIn N k (t + 1) Dom InA)
    (h43o : ∀ t, 1 ≤ t → t + 1 ≤ k → Odd (k - t) →
      (∀ s, s < t → TwIntIn N k s Dom InA) → BigIntIn N k t Dom InA →
      BigIntIn N k (t + 1) Dom InA →
      (∀ s, s < t → TwHalfIn N k s Dom InA) → BigHalfIn N k t Dom InA →
      TwHalfIn N k t Dom InA ∧ (t + 2 ≤ k → BigHalfIn N k (t + 1) Dom InA))
    (h57o : ∀ t, 1 ≤ t → t + 1 ≤ k → Odd (k - t) →
      (∀ s, s < t → TwIntIn N k s Dom InA) → BigIntIn N k t Dom InA →
      BigIntIn N k (t + 1) Dom InA)
    (h57e : ∀ t, 1 ≤ t → t + 2 ≤ k → Even (k - t) →
      (∀ s, s < t → TwHalfIn N k s Dom InA) → BigHalfIn N k t Dom InA →
      TwIntIn N k t Dom InA → BigHalfIn N k (t + 1) Dom InA) :
    (∀ t, t < k → TwIntIn N k t Dom InA ∧ TwHalfIn N k t Dom InA) ∧ TopTwIn N k InA :=
  sec_6_twist_closed_proof N k hk Dom InA h42 h43e h43o h57o h57e

section Triangulated

open CategoryTheory Limits Pretriangulated

/-- Theorem 1.2, the final step (Section 6), in a pretriangulated category `C` (`D^b(X)`). Let
`𝒜` be a triangulated subcategory closed under isomorphisms, `twist` (`- ⊗ 𝒪_X(1)`) with
`𝒜(1) ⊆ 𝒜`, and `O ∈ 𝒜` (`𝒪_X ∈ 𝒜_0`). Assume `𝒜` is admissible (every `X` sits in a
distinguished triangle `F → X → A' →` with `A' ∈ 𝒜` and `F ∈ ⊥𝒜`), and (Serre vanishing, or
[Orl09, Theorem 4]) every `F` with `Hom(F, 𝒪_X(m)[i]) = 0` for all `m ≥ 0`, `i ∈ ℤ` is zero.
Then `𝒜 = C`. -/
theorem thm_1_2_final_step {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ m : ℤ, (shiftFunctor C m).Additive] [Pretriangulated C]
    (A : ObjectProperty C) [A.IsTriangulated] [A.IsClosedUnderIsomorphisms]
    (twist : C ⥤ C) (htwist : ∀ X, A X → A (twist.obj X)) (O : C) (hO : A O)
    (hadm : ∀ X : C, ∃ T ∈ distTriang C, Nonempty (T.obj₂ ≅ X) ∧ A T.obj₃ ∧
      ∀ Y : C, A Y → ∀ f : T.obj₁ ⟶ Y, f = 0)
    (hserre : ∀ F : C, (∀ m : ℕ, ∀ i : ℤ,
      ∀ f : F ⟶ (shiftFunctor C i).obj (twist.obj^[m] O), f = 0) → IsZero F) :
    ∀ X : C, A X :=
  thm_1_2_final_step_proof A twist htwist O hO hadm hserre

end Triangulated

end KPOrth

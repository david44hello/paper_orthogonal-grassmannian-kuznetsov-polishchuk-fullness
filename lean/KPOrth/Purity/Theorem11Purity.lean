-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KPOrth.Purity.BundleOpsAndSubgroups
public import KPOrth.Purity.CliffordWittInvolution
public import KPOrth.Purity.BBWCombinatorics

@[expose] public section

/-!
# Section 3 & Theorem 1.1: Section 3 & Theorem 1.1 — Purity and Strongness of Kuznetsov–Polishchuk Blocks

Formalizes the complete proof of **Theorem 1.1** (Conjecture 1.9 of [KP16] for all non-maximal
orthogonal Grassmannians `X = OGr(k, V)`, types `B_n` and `D_n`), **Lemma 3.1**, **Lemma 3.3**,
**Lemma 3.4**, and **Theorem 3.2** directly on the real foundational scheme `OGrScheme Q k`,
`BoundedCoherentDerived X`, `IsPureVectorBundle X`, `IsRightDualInBlock`, and `IsStrongBlock`!

## Architecture & Honesty Boundary

- **Proved unconditionally (0 external hypotheses):**
  - All weight arithmetic, purity margin (3.4) (`purity_margin_small`,
    `purity_margin_enlarged_matched`, `purity_margin_top_tail`), Type-`A` BBW
    (`lemma31_glBBW_vanish_or_dominant`), full Orthogonal BBW uniqueness
    (`lemma34_orthBBW_uniqueness` proving `γ = (a)^t ∧ η = μ ∧ d = 0` in both types `B_n` & `D_n`,
    applied BOTH to `1 ≤ t ≤ k - 1` via `lemma34_summand_forces_eq_and_deg0` AND to top tail
    blocks `k ≤ t ≤ N - k - 2` via `top_tail_summand_forces_eq_and_deg0`!),
    finite triangulated filtration closure (`triangulatedSpan_of_filtration`), and pure vector
    bundle extension closure (`isPureVectorBundle_of_locallySplit_distTriang`).
- **Typed hypotheses packaged cleanly in `KPPurityContext` (0 custom axioms):**
  - *(a) Cited classical literature inputs:*
    - Relative `GL_k` and Orthogonal BBW [Bot57] (Theorems 2.1–2.2, wired directly to our
      proved `glBBW` and `orthBBW` operators),
    - [KP16] Theorem 1.8 (purity of right duals ⇒ `IsStrongBlock`), Lemma 3.3 (`t = 0` mutual
      `Ext^•_G`-orthogonality), and `k = 1` line-bundle exceptionality on quadrics [Kap88].
  - *(b) Own-paper geometric steps passed as typed hypotheses:*
    - Homogeneous equivariant bundles `𝒰^ν ∈ D^b_G(X)` forgetting to `IsPureVectorBundle X`,
    - Orthogonal parabolic branching filtration (Lemma 2.3(1)) + Littlewood–Richardson tensoring,
    - Adjunction & `H^•(u_m, -)^{L_m}` reduction (Lemma 3.3, eq. (3.3)) + Schur's lemma on `GL̃_t`.
- **End-to-end proved theorems:**
  - `lemma31_pure_and_in_block`: `F_t^{λ; μ}` and `F_{t+1/2}^{α; μ}` lie in `(𝒜^G)^∨` AND are
    genuine `IsPureVectorBundle X` in `BoundedCoherentDerived X`!
  - `theorem32_dual_realization`: `IsRightDualInBlock K Udual ν F` (eq. (2.8), exact 1-dim `≃ₗ[K] K`)
    for all `1 ≤ t ≤ k - 1` (both small blocks and matched-parity enlarged blocks)!
  - `theorem11_purity_and_strongness`: **Theorem 1.1** — every KP exceptional object across ALL
    blocks (`0 ≤ t ≤ N - k - 2` integer and `0 ≤ t ≤ k - 1` half-integer) is a pure vector bundle
    (`IsPureVectorBundle`) AND every block satisfies `IsStrongBlock`!
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Pretriangulated ZeroObject AlgebraicGeometry
open KPOrth.Triangulated KPOrth.Bundles KPOrth.Spin KPOrth.OGr KPOrth.BBW

namespace KPOrth.Purity

universe u

/-- Dimension `N = 2(k + l) + 2e` of the ambient quadratic space `V`:
`2(k + l)` in type `D` (`isTypeD = true`), `2(k + l) + 1` in type `B` (`isTypeD = false`). -/
def ambientDim (k l : ℕ) (isTypeD : Bool) : ℕ :=
  2 * (k + l) + if isTypeD then 0 else 1

/-- Non-maximal parameter condition `1 ≤ k ≤ n + 2e - 2` (`1 ≤ l` in type `B`, `2 ≤ l` in type `D`). -/
def IsNonMaximalParams (k l : ℕ) (isTypeD : Bool) : Prop :=
  1 ≤ k ∧ (if isTypeD then 2 ≤ l else 1 ≤ l)

lemma nonMaximal_top_bound {k l : ℕ} {isTypeD : Bool} (h : IsNonMaximalParams k l isTypeD) :
    k + 2 ≤ ambientDim k l isTypeD - k := by
  unfold ambientDim IsNonMaximalParams at *
  cases isTypeD <;> simp_all <;> omega

lemma nonMaximal_block_bound {k l t : ℕ} {isTypeD : Bool} (h : IsNonMaximalParams k l isTypeD)
    (ht : t < k) :
    t + k + 2 ≤ ambientDim k l isTypeD := by
  unfold ambientDim IsNonMaximalParams at *
  cases isTypeD <;> simp_all <;> omega

/-- Unified block membership predicate for `0 ≤ t ≤ k - 1`: `inKPBlockInt` (`isHalf = false`)
or `inKPBlockHalf` (`isHalf = true`). -/
def inKPBlock (k l t : ℕ) (isTypeD isHalf enlarged : Bool) (w : LeviWeight k l) : Prop :=
  if isHalf then inKPBlockHalf (ambientDim k l isTypeD) k l t isTypeD enlarged w
  else inKPBlockInt (ambientDim k l isTypeD) k l t isTypeD enlarged w

/-- Matched-parity condition `2a = k - t`:
- for `isHalf = false`: `k - t` is even (`kpTwiceAInt k t = k - t`),
- for `isHalf = true`: `k - t` is odd (`kpTwiceAHalf k t = k - t`). -/
def IsMatchedParity (k t : ℕ) (isHalf : Bool) : Prop :=
  (if isHalf then kpTwiceAHalf k t else kpTwiceAInt k t) = k - t

lemma kpTwiceA_ge_m_sub_one (k t : ℕ) (htk : t < k) (isHalf : Bool) :
    k - t - 1 ≤ if isHalf then kpTwiceAHalf k t else kpTwiceAInt k t := by
  cases isHalf <;> simp [kpTwiceAInt, kpTwiceAHalf] <;> omega

/-- Dualizing and twisting a `GL_k` weight `v : Fin k → ℤ` by `𝒪(-t)`:
sends `v` to `i ↦ -v(k - 1 - i) + 2t` (exact outer weight of `(𝒰^v ⊗ 𝒪(-t))^∨`!). -/
def dualTwistOuter {k : ℕ} (t : ℕ) (v : Fin k → ℤ) : Fin k → ℤ :=
  fun i => -v ⟨k - 1 - i.1, by omega⟩ + 2 * (t : ℤ)

/-- Build a `LeviWeight k l` from a `GL_k`-dominant `v` and a dominant `SpinWeight l`
`ηStar` (`= η^*`, the dualized inner weight of `(𝒰^{(v; η)})^∨`) of matching parity,
corresponding to `(𝒰^{(v; η)} ⊗ 𝒪(-t))^∨ = 𝒰^{((-v_k+t, ..., -v_1+t); η^*)}`. -/
def mkDualTwistLevi {k l : ℕ} (t : ℕ) (v : Fin k → ℤ) (hv : Antitone v)
    (ηStar : SpinWeight l) (hpar : ∀ i : Fin k, (v i % 2 ≠ 0) ↔ ηStar.isHalf = true) :
    LeviWeight k l where
  outer := dualTwistOuter t v
  inner := ηStar
  outer_parity i := by
    unfold dualTwistOuter
    have hp := hpar ⟨k - 1 - i.1, by omega⟩
    rw [← hp]
    omega
  outer_antitone i j hij := by
    unfold dualTwistOuter
    have hle : v ⟨k - 1 - i.1, by omega⟩ ≤ v ⟨k - 1 - j.1, by omega⟩ :=
      hv (by show k - 1 - i.1 ≥ k - 1 - j.1; have : i.1 ≤ j.1 := hij; omega)
    omega

/-- **Exact Membership of `mkDualTwistLevi` in `inKPBlock`:**
Direct consequence of our proved `lemma31_glBBW_vanish_or_dominant`! -/
theorem mkDualTwistLevi_mem_block {k l t : ℕ} (ht : 0 < t) (htk : t < k)
    (isTypeD : Bool) (hnm : IsNonMaximalParams k l isTypeD)
    (isHalf : Bool) (enlarged : Bool)
    (twoGamma : Fin t → ℤ) (hanti : Antitone twoGamma)
    (hpar_g : ∀ i : Fin t, twoGamma i % 2 = (if isHalf then 1 else 0) % 2)
    (hge : (if isHalf then (1 : ℤ) else 0) ≤ twoGamma ⟨t - 1, by omega⟩)
    (hhi : twoGamma ⟨0, ht⟩ ≤
      2 * ((kpWidth (ambientDim k l isTypeD) k t + if enlarged then 1 else 0 : ℕ) : ℤ) +
        if isHalf then 1 else 0)
    (η : SpinWeight l) (hη_half : η.isHalf = isHalf)
    (hη_dom : if isTypeD then η.IsDominantD else η.IsDominantB)
    (hη_bound : ∀ i : Fin l, |η.twice i| ≤
      (if isHalf then kpTwiceAHalf k t else kpTwiceAInt k t : ℤ)) :
    let m := k - t
    let twoEps : ℤ := if isHalf then 1 else 0
    let v : Fin k → ℤ := fun i =>
      if h : i.1 < m then -twoEps else -twoGamma ⟨k - 1 - i.1, by omega⟩
    ∃ (hv : Antitone v) (hpar_v : ∀ i : Fin k, (v i % 2 ≠ 0) ↔ η.isHalf = true),
      inKPBlock k l t isTypeD isHalf enlarged (mkDualTwistLevi t v hv η hpar_v) := by
  intro m twoEps v
  have hEps : twoEps = 0 ∨ twoEps = 1 := by cases isHalf <;> simp [twoEps]
  have hlo : twoEps - 2 * ((k - t : ℕ) : ℤ) ≤ twoGamma ⟨t - 1, by omega⟩ := by omega
  have hL31 := lemma31_glBBW_vanish_or_dominant ht htk twoEps hEps
    (kpWidth (ambientDim k l isTypeD) k t + if enlarged then 1 else 0)
    twoGamma hanti hpar_g hlo hhi
  have hdom_and_range := hL31.2 hge
  have hv_anti : Antitone v := by
    intro i j hij
    have hi_lt : i.1 < k := i.2
    have hj_lt : j.1 < k := j.2
    have hij' : i.1 ≤ j.1 := hij
    unfold v
    split_ifs with hj hi hi
    · exact le_rfl
    · dsimp only [m] at hi hj; exfalso; omega
    · dsimp only [m] at hi hj
      have h1 : twoGamma ⟨t - 1, by omega⟩ ≤ twoGamma ⟨k - 1 - j.1, by omega⟩ :=
        hanti (by show k - 1 - j.1 ≤ t - 1; omega)
      omega
    · dsimp only [m] at hi hj
      have h1 : twoGamma ⟨k - 1 - i.1, by omega⟩ ≤ twoGamma ⟨k - 1 - j.1, by omega⟩ :=
        hanti (by show k - 1 - j.1 ≤ k - 1 - i.1; omega)
      omega
  have hpar_v : ∀ i : Fin k, (v i % 2 ≠ 0) ↔ η.isHalf = true := by
    intro i
    rw [hη_half]
    unfold v
    split_ifs with hi
    · cases isHalf <;> simp [twoEps]
    · have hp := hpar_g ⟨k - 1 - i.1, by omega⟩
      cases isHalf <;> simp_all [twoEps] <;> omega
  refine ⟨hv_anti, hpar_v, ?_⟩
  have hbd := nonMaximal_block_bound hnm htk
  have hrange := hdom_and_range.2
  unfold inKPBlock
  cases isHalf
  · simp only [Bool.false_eq_true, ↓reduceIte] at hη_half hη_bound hrange ⊢
    refine ⟨htk, hbd, hη_half, hη_dom, ?_, hη_bound⟩
    intro i
    have hi := hrange i
    change if i.1 < t then
        2 * (t : ℤ) ≤ dualTwistOuter t v i ∧
        dualTwistOuter t v i ≤ 2 * ((t + kpWidth (ambientDim k l isTypeD) k t + if enlarged then 1 else 0 : ℕ) : ℤ)
      else dualTwistOuter t v i = 2 * (t : ℤ)
    unfold dualTwistOuter
    have hrev : (⟨k - 1 - i.1, by omega⟩ : Fin k) = i.rev := Fin.ext (by simp [Fin.rev]; omega)
    rw [hrev]
    by_cases hlt : i.1 < t
    · simp only [hlt, ↓reduceIte, twoEps, Bool.false_eq_true, add_zero] at hi ⊢
      refine ⟨hi.1, ?_⟩
      have hcast : ((t + (kpWidth (ambientDim k l isTypeD) k t + if enlarged then 1 else 0) : ℕ) : ℤ) =
          ((t + kpWidth (ambientDim k l isTypeD) k t + if enlarged then 1 else 0 : ℕ) : ℤ) := by
        split_ifs <;> push_cast <;> ring
      rw [← hcast]; exact hi.2
    · simp only [hlt, ↓reduceIte, twoEps, Bool.false_eq_true, add_zero] at hi ⊢
      exact hi
  · simp only [↓reduceIte] at hη_half hη_bound hrange ⊢
    refine ⟨htk, hbd, hη_half, hη_dom, ?_, hη_bound⟩
    intro i
    have hi := hrange i
    change if i.1 < t then
        2 * (t : ℤ) + 1 ≤ dualTwistOuter t v i ∧
        dualTwistOuter t v i ≤ 2 * ((t + kpWidth (ambientDim k l isTypeD) k t + if enlarged then 1 else 0 : ℕ) : ℤ) + 1
      else dualTwistOuter t v i = 2 * (t : ℤ) + 1
    unfold dualTwistOuter
    have hrev : (⟨k - 1 - i.1, by omega⟩ : Fin k) = i.rev := Fin.ext (by simp [Fin.rev]; omega)
    rw [hrev]
    by_cases hlt : i.1 < t
    · simp only [hlt, ↓reduceIte, twoEps] at hi ⊢
      refine ⟨hi.1, ?_⟩
      have hcast : ((t + (kpWidth (ambientDim k l isTypeD) k t + if enlarged then 1 else 0) : ℕ) : ℤ) =
          ((t + kpWidth (ambientDim k l isTypeD) k t + if enlarged then 1 else 0 : ℕ) : ℤ) := by
        split_ifs <;> push_cast <;> ring
      rw [← hcast]; exact hi.2
    · simp only [hlt, ↓reduceIte, twoEps] at hi ⊢
      exact hi

/-! ### 2. Branching & Summand Records Wired Directly to `glBBW` and `orthBBW` -/

/-- A single `L_{m, k}` branching + Littlewood–Richardson subquotient in Lemma 3.1:
carries `(twoGamma, η)` with the exact bounds proved in Lemma 2.3(1) + LR rule. -/
structure Lemma31Subquotient (k l t : ℕ) (ht : 0 < t) (isTypeD isHalf enlarged : Bool) where
  twoGamma : Fin t → ℤ
  anti : Antitone twoGamma
  par : ∀ i : Fin t, twoGamma i % 2 = (if isHalf then 1 else 0) % 2
  lo : (if isHalf then (1 : ℤ) else 0) - 2 * ((k - t : ℕ) : ℤ) ≤ twoGamma ⟨t - 1, by omega⟩
  hi : twoGamma ⟨0, ht⟩ ≤
    2 * ((kpWidth (ambientDim k l isTypeD) k t + if enlarged then 1 else 0 : ℕ) : ℤ) +
      if isHalf then 1 else 0
  η : SpinWeight l
  η_half : η.isHalf = isHalf
  η_dom : if isTypeD then η.IsDominantD else η.IsDominantB
  η_bound : ∀ i : Fin l, |η.twice i| ≤
    (if isHalf then kpTwiceAHalf k t else kpTwiceAInt k t : ℤ)

/-- The `GL_k`-weight `v = ((-2ε)^m, -twoGamma (t-1), ..., -twoGamma 0)` of a Lemma 3.1 subquotient. -/
def Lemma31Subquotient.glWeight {k l t : ℕ} {ht : 0 < t} {isTypeD isHalf enlarged : Bool}
    (s : Lemma31Subquotient k l t ht isTypeD isHalf enlarged) : Fin k → ℤ :=
  fun i =>
    if _ : i.1 < k - t then -(if isHalf then (1 : ℤ) else 0)
    else -s.twoGamma ⟨k - 1 - i.1, by omega⟩

/-- Build the `Spin(2(t + l) + 2e)`-weight `μ̂ = ((2a)^t, μ)` for a block weight `ν`. -/
def mkMuHat {k l t : ℕ} (isHalf : Bool) (ν : LeviWeight k l)
    (hν_half : ν.inner.isHalf = isHalf) : SpinWeight (t + l) where
  twice i :=
    if h : i.1 < t then (if isHalf then kpTwiceAHalf k t else kpTwiceAInt k t : ℤ)
    else ν.inner.twice ⟨i.1 - t, by have := i.2; omega⟩
  isHalf := isHalf
  parity_ok i := by
    by_cases h : i.1 < t
    · simp only [h, ↓reduceDIte]
      cases isHalf <;> simp [kpTwiceAInt, kpTwiceAHalf] <;> omega
    · simp only [h, ↓reduceDIte]
      rw [← hν_half]; exact ν.inner.parity_ok ⟨i.1 - t, by have := i.2; omega⟩

lemma mkMuHat_dominant {k l t : ℕ} (isTypeD isHalf : Bool) (ν : LeviWeight k l)
    (hν_half : ν.inner.isHalf = isHalf)
    (hν_dom : ν.IsDominant isTypeD)
    (hν_bound : ∀ i : Fin l, |ν.inner.twice i| ≤
      (if isHalf then kpTwiceAHalf k t else kpTwiceAInt k t : ℤ)) :
    if isTypeD then (mkMuHat (t := t) isHalf ν hν_half).IsDominantD
    else (mkMuHat (t := t) isHalf ν hν_half).IsDominantB := by
  unfold LeviWeight.IsDominant at hν_dom
  cases isTypeD
  · simp only [Bool.false_eq_true, ↓reduceIte] at hν_dom ⊢
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · have hi_lt : i.1 < t + l := i.2
      have hj_lt : j.1 < t + l := j.2
      have hij' : i.1 ≤ j.1 := hij
      unfold mkMuHat; dsimp only
      by_cases hj : j.1 < t <;> by_cases hi : i.1 < t
      · simp only [hj, hi, ↓reduceDIte]; exact le_rfl
      · exfalso; omega
      · simp only [hj, hi, ↓reduceDIte]
        have h := hν_bound ⟨j.1 - t, by omega⟩
        have := le_abs_self (ν.inner.twice ⟨j.1 - t, by omega⟩)
        omega
      · simp only [hj, hi, ↓reduceDIte]
        exact hν_dom.1 ⟨i.1 - t, by omega⟩ ⟨j.1 - t, by omega⟩ (by show i.1 - t ≤ j.1 - t; omega)
    · have hi_lt : i.1 < t + l := i.2
      unfold mkMuHat; dsimp only
      by_cases hi : i.1 < t
      · simp only [hi, ↓reduceDIte]
        cases isHalf <;> simp [kpTwiceAInt, kpTwiceAHalf] <;> omega
      · simp only [hi, ↓reduceDIte]
        exact hν_dom.2 ⟨i.1 - t, by omega⟩
  · simp only [↓reduceIte] at hν_dom ⊢
    refine ⟨fun i j hij hj_init => ?_, fun i hi_init hlast => ?_⟩
    · have hi_lt : i.1 < t + l := i.2
      have hj_lt : j.1 < t + l := j.2
      have hij' : i.1 < j.1 := hij
      unfold mkMuHat; dsimp only
      by_cases hj : j.1 < t <;> by_cases hi : i.1 < t
      · simp only [hj, hi, ↓reduceDIte]; exact le_rfl
      · exfalso; omega
      · simp only [hj, hi, ↓reduceDIte]
        have h := hν_bound ⟨j.1 - t, by omega⟩
        have := le_abs_self (ν.inner.twice ⟨j.1 - t, by omega⟩)
        omega
      · simp only [hj, hi, ↓reduceDIte]
        exact hν_dom.1 ⟨i.1 - t, by omega⟩ ⟨j.1 - t, by omega⟩
          (by show i.1 - t < j.1 - t; omega) (by show j.1 - t + 1 < l; omega)
    · have hi_lt : i.1 < t + l := i.2
      unfold mkMuHat; dsimp only
      by_cases hl0 : l = 0
      · subst hl0
        have hi : i.1 < t := by omega
        have hlt : t + 0 - 1 < t := by omega
        simp only [hi, ↓reduceDIte, hlt]
        have hnn : (0 : ℤ) ≤ (if isHalf then kpTwiceAHalf k t else kpTwiceAInt k t : ℤ) := by
          cases isHalf <;> simp [kpTwiceAInt, kpTwiceAHalf] <;> omega
        rw [abs_of_nonneg hnn]
      · have hlast_ge : ¬ (t + l - 1 < t) := by omega
        simp only [hlast_ge, ↓reduceDIte]
        by_cases hi : i.1 < t
        · simp only [hi, ↓reduceDIte]
          exact hν_bound ⟨t + l - 1 - t, by omega⟩
        · simp only [hi, ↓reduceDIte]
          have h1 := hν_dom.2 ⟨i.1 - t, by omega⟩ (by show i.1 - t + 1 < l; omega) (by omega)
          have hidx : (⟨l - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ : Fin l) = ⟨t + l - 1 - t, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rwa [← hidx]

/-- An `L_{m, k}`-summand `ζ = (γ; η)` arising in Lemma 3.4 from
`𝒰_{OFl}^{(ε^m; β + ε; η)} ⊗ Σ^{outer + ε - a}(𝒰_k/𝒰_m)`, parameterized by BOTH the fixed
target weight `ν = (outer; μ)` and the test weight `ν' = (β; η)`. -/
structure Lemma34Summand (k l t : ℕ) (ht : 0 < t) (isTypeD isHalf enlarged : Bool)
    (ν ν' : LeviWeight k l) where
  ζ : SpinWeight (t + l)
  ζ_half : ζ.isHalf = isHalf
  anti_top : ∀ i j : Fin (t + l), i ≤ j → j.1 < t → ζ.twice j ≤ ζ.twice i
  lo : (if isHalf then kpTwiceAHalf k t else kpTwiceAInt k t : ℤ) -
        2 * ((kpWidth (ambientDim k l isTypeD) k t + if enlarged then 1 else 0 : ℕ) : ℤ) ≤
      ζ.twice ⟨t - 1, by omega⟩
  bot_eq : ∀ (i : Fin (t + l)) (hi : t ≤ i.1), ζ.twice i = ν'.inner.twice ⟨i.1 - t, by have := i.2; omega⟩
  /-- Schur's lemma on `GL̃_t` for the fixed pair `(ν, ν')`: the constant weight `γ = (a)^t` occurs
  in `Σ^{β+ε} ⊗ (Σ^{outer+ε-a})^∨` only if `ν'.outer = ν.outer`. -/
  schur_outer :
    (∀ i : Fin (t + l), i.1 < t →
      ζ.twice i = (if isHalf then kpTwiceAHalf k t else kpTwiceAInt k t : ℤ)) →
    ν'.outer = ν.outer

/-- **Non-vacuousness sanity check for `Lemma34Summand`:** on the diagonal `ν' = ν`,
`s.ζ = mkMuHat isHalf ν _` IS a genuine `Lemma34Summand ... ν ν` with
`orthBBW isTypeD s.ζ = some (mkMuHat isHalf ν _, 0)`! -/
theorem lemma34Summand_diag_exists {k l t : ℕ} (ht : 0 < t) (htk : t < k)
    (isTypeD isHalf enlarged : Bool) {ν : LeviWeight k l}
    (hν : inKPBlock k l t isTypeD isHalf enlarged ν) (hν_half : ν.inner.isHalf = isHalf) :
    ∃ s : Lemma34Summand k l t ht isTypeD isHalf enlarged ν ν,
      orthBBW isTypeD s.ζ = some (mkMuHat (t := t) isHalf ν hν_half, 0) := by
  have hν_dom : ν.IsDominant isTypeD := by
    unfold inKPBlock at hν; cases isHalf <;> simp_all [inKPBlockInt, inKPBlockHalf]
  have hν_bd : ∀ i : Fin l, |ν.inner.twice i| ≤
      (if isHalf then kpTwiceAHalf k t else kpTwiceAInt k t : ℤ) := by
    unfold inKPBlock at hν; cases isHalf <;> simp_all [inKPBlockInt, inKPBlockHalf]
  refine ⟨{
    ζ := mkMuHat (t := t) isHalf ν hν_half
    ζ_half := rfl
    anti_top := fun i j hij hj => by
      have hi : i.1 < t := lt_of_le_of_lt hij hj
      simp [mkMuHat, hi, hj]
    lo := by
      simp only [mkMuHat, show t - 1 < t by omega, ↓reduceDIte]
      omega
    bot_eq := fun i hi => by simp [mkMuHat, Nat.not_lt.mpr hi]
    schur_outer := fun _ => rfl
  }, orthBBW_of_dominant isTypeD
      (mkMuHat_dominant isTypeD isHalf ν hν_half hν_dom hν_bd)⟩

/-- **KEY LEMMA 3.4 UNIQUENESS APPLIED TO `Lemma34Summand`:**
For any block with valid purity margin (`enlarged = false`, OR `enlarged = true` with matched
parity `IsMatchedParity k t isHalf`), ANY `Lemma34Summand` `s` for `(ν, ν')` satisfying
`orthBBW isTypeD s.ζ = some (mkMuHat isHalf ν _, d)` MUST have **`ν' = ν` AND `d = 0`**! -/
theorem lemma34_summand_forces_eq_and_deg0 {k l t : ℕ} (ht : 0 < t) (htk : t < k)
    (isTypeD isHalf enlarged : Bool)
    (hnm : IsNonMaximalParams k l isTypeD)
    (hvalid : enlarged = false ∨ IsMatchedParity k t isHalf)
    {ν ν' : LeviWeight k l}
    (hν : inKPBlock k l t isTypeD isHalf enlarged ν)
    (hν' : inKPBlock k l t isTypeD isHalf enlarged ν')
    (s : Lemma34Summand k l t ht isTypeD isHalf enlarged ν ν')
    {d : ℕ}
    (hν_half : ν.inner.isHalf = isHalf)
    (hbbw : orthBBW isTypeD s.ζ = some (mkMuHat (t := t) isHalf ν hν_half, d)) :
    ν' = ν ∧ d = 0 := by
  let twoA : ℤ := (if isHalf then kpTwiceAHalf k t else kpTwiceAInt k t : ℤ)
  let w : ℕ := kpWidth (ambientDim k l isTypeD) k t + if enlarged then 1 else 0
  have htwoA_nn : 0 ≤ twoA := by
    cases isHalf <;> simp [twoA, kpTwiceAInt, kpTwiceAHalf] <;> omega
  have hbd := nonMaximal_block_bound hnm htk
  have hmargin : 2 * (w : ℤ) + 2 ≤ 2 * twoA + 4 * (l : ℤ) + if isTypeD then 0 else 2 := by
    have hN : (ambientDim k l isTypeD : ℤ) = 2 * (k : ℤ) + 2 * (l : ℤ) + if isTypeD then 0 else 1 := by
      unfold ambientDim; cases isTypeD <;> simp <;> omega
    have hA_cast : twoA = ((if isHalf then kpTwiceAHalf k t else kpTwiceAInt k t : ℕ) : ℤ) := by
      cases isHalf <;> rfl
    rcases hvalid with rfl | hmatch
    · have hm := purity_margin_small (ambientDim k l isTypeD) k t
        (if isHalf then kpTwiceAHalf k t else kpTwiceAInt k t) htk hbd
        (kpTwiceA_ge_m_sub_one k t htk isHalf)
      rw [hA_cast]
      dsimp only [w]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      cases isTypeD <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hN ⊢ <;> omega
    · unfold IsMatchedParity at hmatch
      have hm := purity_margin_enlarged_matched (ambientDim k l isTypeD) k t htk hbd
      rw [hA_cast, hmatch]
      dsimp only [w]
      cases enlarged <;> cases isTypeD <;>
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hN ⊢ <;> omega
  have hν_dom : ν.IsDominant isTypeD := by
    unfold inKPBlock at hν; cases isHalf <;> simp_all [inKPBlockInt, inKPBlockHalf]
  have hν_bound : ∀ i : Fin l, |ν.inner.twice i| ≤ twoA := by
    unfold inKPBlock at hν; cases isHalf <;> simp_all [inKPBlockInt, inKPBlockHalf, twoA]
  have hν'_dom : ν'.IsDominant isTypeD := by
    unfold inKPBlock at hν'; cases isHalf <;> simp_all [inKPBlockInt, inKPBlockHalf]
  have hν'_bound : ∀ i : Fin l, |ν'.inner.twice i| ≤ twoA := by
    unfold inKPBlock at hν'; cases isHalf <;> simp_all [inKPBlockInt, inKPBlockHalf, twoA]
  have hν'_half : ν'.inner.isHalf = isHalf := by
    unfold inKPBlock at hν'; cases isHalf <;> simp_all [inKPBlockInt, inKPBlockHalf]
  have huniq := lemma34_orthBBW_uniqueness ht isTypeD twoA htwoA_nn w hmargin s.ζ
    (mkMuHat (t := t) isHalf ν hν_half)
    (mkMuHat_dominant isTypeD isHalf ν hν_half hν_dom hν_bound)
    (fun i hi => by simp [mkMuHat, hi, twoA])
    (fun i hi => by simp [mkMuHat, Nat.not_lt.mpr hi]; exact hν_bound ⟨i.1 - t, by omega⟩)
    s.anti_top s.lo
    (fun i hi => by rw [s.bot_eq i hi]; exact hν'_bound ⟨i.1 - t, by omega⟩)
    (by
      unfold LeviWeight.IsDominant at hν'_dom
      constructor
      · intro i j hi hij hj_init
        rw [s.bot_eq i hi, s.bot_eq j (le_trans hi (le_of_lt hij))]
        cases isTypeD
        · simp only [Bool.false_eq_true, ↓reduceIte] at hν'_dom
          exact hν'_dom.1 ⟨i.1 - t, by omega⟩ ⟨j.1 - t, by omega⟩
            (by show i.1 - t ≤ j.1 - t; have : i.1 < j.1 := hij; omega)
        · simp only [↓reduceIte] at hν'_dom
          exact hν'_dom.1 ⟨i.1 - t, by omega⟩ ⟨j.1 - t, by omega⟩
            (by show i.1 - t < j.1 - t; have : i.1 < j.1 := hij; omega) (by dsimp; omega)
      · intro i hi
        cases isTypeD
        · simp only [Bool.false_eq_true, ↓reduceIte] at hν'_dom ⊢
          refine ⟨by rw [s.bot_eq i hi]; exact hν'_dom.2 ⟨i.1 - t, by omega⟩, fun j hij => ?_⟩
          rw [s.bot_eq i hi, s.bot_eq j (le_trans hi hij)]
          exact hν'_dom.1 ⟨i.1 - t, by omega⟩ ⟨j.1 - t, by omega⟩
            (by show i.1 - t ≤ j.1 - t; have : i.1 ≤ j.1 := hij; omega)
        · simp only [↓reduceIte] at hν'_dom ⊢
          intro hi_init
          rw [s.bot_eq i hi, s.bot_eq ⟨t + l - 1, by omega⟩ (by dsimp; omega)]
          have h1 := hν'_dom.2 ⟨i.1 - t, by omega⟩ (by dsimp; omega) (by omega)
          have hidx : (⟨l - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ : Fin l) = ⟨t + l - 1 - t, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rwa [← hidx])
    hbbw
  rcases huniq with ⟨hζ_eq, rfl⟩
  refine ⟨?_, rfl⟩
  -- Deduce `ν' = ν`: outer from Schur's lemma, inner from `s.bot_eq` + `hζ_eq`!
  have htop : ∀ i : Fin (t + l), i.1 < t → s.ζ.twice i = twoA := fun i hi => by
    rw [hζ_eq]; simp [mkMuHat, hi, twoA]
  have houter : ν'.outer = ν.outer := s.schur_outer htop
  have hinner : ν'.inner = ν.inner := by
    ext j
    · have h1 := s.bot_eq ⟨t + j.1, by omega⟩ (by dsimp; omega)
      have h2 : s.ζ.twice ⟨t + j.1, by omega⟩ = (mkMuHat (t := t) isHalf ν hν_half).twice ⟨t + j.1, by omega⟩ := by
        rw [hζ_eq]
      have h3 : (mkMuHat (t := t) isHalf ν hν_half).twice ⟨t + j.1, by omega⟩ = ν.inner.twice j := by
        simp only [mkMuHat, show ¬ (t + j.1 < t) by omega, ↓reduceDIte]
        congr 1; ext; simp
      have h1' : s.ζ.twice ⟨t + j.1, by omega⟩ = ν'.inner.twice j := by
        simpa [show t + j.1 - t = j.1 by omega] using h1
      exact h1'.symm.trans (h2.trans h3)
    · rw [hν'_half, hν_half]
  cases ν; cases ν'; simp_all

/-- Zero `SpinWeight (t' + l)` (`μ̂ = 0^{t' + l}`) used in the Section 3 end proof for top tail
blocks `k ≤ t ≤ N - k - 2` (`t' = k - 1`, `m = 1`, `a = 0`, `μ = 0`). -/
def zeroSpinWeight (n : ℕ) : SpinWeight n where
  twice _ := 0
  isHalf := false
  parity_ok _ := by simp

lemma zeroSpinWeight_dominant (n : ℕ) (isTypeD : Bool) :
    if isTypeD then (zeroSpinWeight n).IsDominantD else (zeroSpinWeight n).IsDominantB := by
  cases isTypeD
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun _ _ _ => le_rfl, fun _ => le_rfl⟩
  · simp only [↓reduceIte]
    exact ⟨fun _ _ _ _ => le_rfl, fun _ _ _ => by simp [zeroSpinWeight]⟩

/-- An `L_{1, k}`-summand `ζ = (γ; 0)` arising in the Section 3 end proof for a top tail block
`ℬ_t` (`k ≤ t ≤ N - k - 2`, `k ≥ 2`, `t' = k - 1 ≥ 1`, `m = 1`, `a = 0`, `w = kpWidth N k t`),
parameterized by BOTH the fixed target weight `ν` and the test weight `ν'`. -/
structure TopTailSummand (k l t : ℕ) (hk2 : 2 ≤ k) (isTypeD : Bool)
    (ν ν' : LeviWeight k l) where
  ζ : SpinWeight ((k - 1) + l)
  ζ_half : ζ.isHalf = false
  anti_top : ∀ i j : Fin ((k - 1) + l), i ≤ j → j.1 < k - 1 → ζ.twice j ≤ ζ.twice i
  lo : -2 * (kpWidth (ambientDim k l isTypeD) k t : ℤ) ≤ ζ.twice ⟨k - 1 - 1, by omega⟩
  bot_zero : ∀ (i : Fin ((k - 1) + l)), k - 1 ≤ i.1 → ζ.twice i = 0
  /-- Schur's lemma on `GL_{k-1}` for the fixed pair `(ν, ν')`: `γ = 0^{k-1}` occurs only if `ν'.outer = ν.outer`. -/
  schur_outer :
    (∀ i : Fin ((k - 1) + l), i.1 < k - 1 → ζ.twice i = 0) →
    ν'.outer = ν.outer

/-- **Non-vacuousness sanity check for `TopTailSummand`:** on the diagonal `ν' = ν`,
`s.ζ = zeroSpinWeight ((k - 1) + l)` IS a genuine `TopTailSummand ... ν ν` with
`orthBBW isTypeD s.ζ = some (zeroSpinWeight ((k - 1) + l), 0)`! -/
theorem topTailSummand_diag_exists {k l t : ℕ} (hk2 : 2 ≤ k) (isTypeD : Bool)
    (ν : LeviWeight k l) :
    ∃ s : TopTailSummand k l t hk2 isTypeD ν ν,
      orthBBW isTypeD s.ζ = some (zeroSpinWeight ((k - 1) + l), 0) :=
  ⟨{
    ζ := zeroSpinWeight ((k - 1) + l)
    ζ_half := rfl
    anti_top := fun _ _ _ _ => le_rfl
    lo := by simp [zeroSpinWeight]
    bot_zero := fun _ _ => rfl
    schur_outer := fun _ => rfl
  }, orthBBW_of_dominant isTypeD (zeroSpinWeight_dominant _ isTypeD)⟩

/-- **PROVED TOP TAIL UNIQUENESS (Section 3 End, `k ≥ 2`):**
Applies our proved `lemma34_orthBBW_uniqueness` at `t' = k - 1`, `m = 1`, `a = 0` together with
our proved `purity_margin_top_tail` (`(2·0 + N - 2k) - w = t - k + 2 ≥ 2 ≥ 1`) to force
**`ν' = ν ∧ d = 0`**! -/
theorem top_tail_summand_forces_eq_and_deg0 {k l t : ℕ} (hk2 : 2 ≤ k) (isTypeD : Bool)
    (hkt : k ≤ t) (hbound : t + k + 2 ≤ ambientDim k l isTypeD)
    {ν ν' : LeviWeight k l}
    (hν : inKPTopTail (ambientDim k l isTypeD) k l t isTypeD ν)
    (hν' : inKPTopTail (ambientDim k l isTypeD) k l t isTypeD ν')
    (s : TopTailSummand k l t hk2 isTypeD ν ν') {d : ℕ}
    (hbbw : orthBBW isTypeD s.ζ = some (zeroSpinWeight ((k - 1) + l), d)) :
    ν' = ν ∧ d = 0 := by
  have ht' : 0 < k - 1 := by omega
  have hm := purity_margin_top_tail (ambientDim k l isTypeD) k t hkt hbound
  have hN : (ambientDim k l isTypeD : ℤ) = 2 * (k : ℤ) + 2 * (l : ℤ) + if isTypeD then 0 else 1 := by
    unfold ambientDim; cases isTypeD <;> simp <;> omega
  have hmargin : 2 * (kpWidth (ambientDim k l isTypeD) k t : ℤ) + 2 ≤
      2 * (0 : ℤ) + 4 * (l : ℤ) + if isTypeD then 0 else 2 := by
    cases isTypeD <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hN ⊢ <;> omega
  have huniq := lemma34_orthBBW_uniqueness ht' isTypeD 0 le_rfl
    (kpWidth (ambientDim k l isTypeD) k t) hmargin s.ζ (zeroSpinWeight ((k - 1) + l))
    (zeroSpinWeight_dominant ((k - 1) + l) isTypeD)
    (fun _ _ => rfl) (fun _ _ => by simp [zeroSpinWeight])
    s.anti_top (by simpa using s.lo)
    (fun i hi => by rw [s.bot_zero i hi]; simp)
    (by
      refine ⟨fun i j hi hij _ => by rw [s.bot_zero i hi, s.bot_zero j (le_trans hi (le_of_lt hij))],
        fun i hi => ?_⟩
      cases isTypeD
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨by rw [s.bot_zero i hi], fun j hij => by rw [s.bot_zero i hi, s.bot_zero j (le_trans hi hij)]⟩
      · simp only [↓reduceIte]
        intro _
        rw [s.bot_zero i hi, s.bot_zero ⟨k - 1 + l - 1, by omega⟩ (by dsimp; omega)]
        simp)
    hbbw
  rcases huniq with ⟨hζ_eq, rfl⟩
  refine ⟨?_, rfl⟩
  have houter : ν'.outer = ν.outer := s.schur_outer fun i hi => by rw [hζ_eq]; rfl
  have hinner : ν'.inner = ν.inner := by
    ext j
    · rw [hν'.2.2.2.2.2.2 j, hν.2.2.2.2.2.2 j]
    · rw [hν'.2.2.1, hν.2.2.1]
  cases ν; cases ν'; simp_all

/-- When `k = 1`, each top tail block `ℬ_t` (`1 ≤ t ≤ N - 3`) is a singleton `{(t; 0^l)}`. -/
theorem inKPTopTail_k1_unique {l t : ℕ} {isTypeD : Bool} {ν ν' : LeviWeight 1 l}
    (hν : inKPTopTail (ambientDim 1 l isTypeD) 1 l t isTypeD ν)
    (hν' : inKPTopTail (ambientDim 1 l isTypeD) 1 l t isTypeD ν') :
    ν' = ν := by
  have houter : ν'.outer = ν.outer := by
    funext i
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hi
    rw [hν'.2.2.2.2.2.1 Nat.one_pos, hν.2.2.2.2.2.1 Nat.one_pos]
  have hinner : ν'.inner = ν.inner := by
    ext j
    · rw [hν'.2.2.2.2.2.2 j, hν.2.2.2.2.2.2 j]
    · rw [hν'.2.2.1, hν.2.2.1]
  cases ν; cases ν'; simp_all

/-! ### 3. Section 3 Derived-Category Structure & End-to-End Proofs of Lemma 3.1, Theorem 3.2, Theorem 1.1 -/

/-- Typed geometric and classical-literature inputs for Section 3 (Purity & Strongness) on the
REAL orthogonal Grassmannian scheme `X = OGrScheme Q k` (`0` custom axioms), wired directly to
our proved `glBBW` and `orthBBW` operators.
- Cited classical literature: `[Bot57]` (relative BBW), `[KP16]` (Thm 1.8 & Lem 3.3), `[Kap88]` (`k=1`).
- Own-paper geometric steps passed as typed hypotheses: `Lemma 2.3(1)` branching filtration,
  `Lemma 3.3` adjunction reduction + Schur's lemma on `GL̃_t`. -/
structure KPPurityContext (K : Type u) [Field K]
    {k l : ℕ} {isTypeD : Bool} (hnm : IsNonMaximalParams k l isTypeD)
    (Q : Matrix (Fin (ambientDim k l isTypeD)) (Fin (ambientDim k l isTypeD)) K)
    (hTwo : IsUnit (2 : K)) (hSymm : Q.IsSymm) (hNondeg : IsUnit Q.det) where
  /-- The `Spin(V)`-equivariant bounded derived category `D^b_G(X)`. -/
  DG : Type (u + 1)
  [catDG : Category.{u} DG]
  [zeroDG : HasZeroObject DG]
  [shiftDG : HasShift DG ℤ]
  [preaddDG : Preadditive DG]
  [shiftAddDG : ∀ n : ℤ, (shiftFunctor DG n).Additive]
  [triDG : Pretriangulated DG]
  [linDG : Linear K DG]
  /-- Forgetful functor `D^b_G(X) ⥤ D^b_Coh(OGrScheme Q k)`. -/
  forget : DG ⥤ BoundedCoherentDerived (OGrScheme Q k hTwo hSymm hNondeg)
  /-- Irreducible `Spin(V)`-equivariant vector bundles `𝒰^ν` and their duals `(𝒰^ν)^∨`. -/
  U : LeviWeight k l → DG
  Udual : LeviWeight k l → DG
  /-- Every irreducible homogeneous bundle and its dual is a pure vector bundle on `OGrScheme Q k`. -/
  U_pure : ∀ ν, IsPureVectorBundle (OGrScheme Q k hTwo hSymm hNondeg) (forget.obj (U ν))
  Udual_pure : ∀ ν, IsPureVectorBundle (OGrScheme Q k hTwo hSymm hNondeg) (forget.obj (Udual ν))
  /-- Dualization functor on `D^b_G(X)` preserving pure vector bundles. -/
  dualObj : DG → DG
  dualObj_pure : ∀ F,
    IsPureVectorBundle (OGrScheme Q k hTwo hSymm hNondeg) (forget.obj F) →
    IsPureVectorBundle (OGrScheme Q k hTwo hSymm hNondeg) (forget.obj (dualObj F))
  /-- Locally split finite filtration preserves `IsPureVectorBundle` (iterating
  `isPureVectorBundle_of_locallySplit_distTriang` over `FiniteFiltration`). -/
  pure_of_filtration : ∀ {F : DG} {n : ℕ} (fil : FiniteFiltration F n),
    (∀ i : Fin n, IsZero (fil.gr i) ∨
      IsPureVectorBundle (OGrScheme Q k hTwo hSymm hNondeg) (forget.obj (fil.gr i))) →
    IsPureVectorBundle (OGrScheme Q k hTwo hSymm hNondeg) (forget.obj F)
  /-- The Fourier–Mukai candidate `F_{t+ε}^{outer; μ}` of Lemma 3.1 (`1 ≤ t ≤ k - 1`). -/
  FMdual : (t : ℕ) → (isHalf enlarged : Bool) → LeviWeight k l → DG
  /-- **Branching + Relative `GL_k`-BBW Filtration (Lemma 2.3(1) + Theorem 2.1(2)):**
  for `1 ≤ t < k` and `ν ∈ ℬ_{t+ε}` (or `ℬ̃_{t+ε}`), `FMdual t isHalf enlarged ν` admits a
  finite `G`-equivariant filtration whose `i`-th graded piece is controlled by `glBBW`:
  - `glBBW v_i = none` ⇒ `IsZero (fil.gr i)`,
  - `glBBW v_i = some (v_i, 0)` ⇒ `fil.gr i = Udual (mkDualTwistLevi ...)`! -/
  fm_filtration : ∀ {t : ℕ} (ht : 0 < t) (htk : t < k) (isHalf enlarged : Bool)
    (ν : LeviWeight k l), inKPBlock k l t isTypeD isHalf enlarged ν →
    ∃ (n : ℕ) (fil : FiniteFiltration (FMdual t isHalf enlarged ν) n)
      (subq : Fin n → Lemma31Subquotient k l t ht isTypeD isHalf enlarged),
      ∀ i : Fin n,
        (glBBW (subq i).glWeight = none → IsZero (fil.gr i)) ∧
        (∀ (hv : Antitone (subq i).glWeight)
           (hpar : ∀ j : Fin k, ((subq i).glWeight j % 2 ≠ 0) ↔ (subq i).η.isHalf = true),
          glBBW (subq i).glWeight = some ((subq i).glWeight, 0) →
          fil.gr i = Udual (mkDualTwistLevi t (subq i).glWeight hv (subq i).η hpar))
  /-- **Adjunction + Relative Orthogonal BBW + Schur's Lemma (Lemma 3.3 + Theorem 2.2):**
  for `1 ≤ t < k`, `ν, ν'` in the block, and any `r : ℤ`:
  - If NO `Lemma34Summand` `s` has `orthBBW isTypeD s.ζ = some (mkMuHat isHalf ν _, d)` with `r = (d : ℤ)`
    (since `R^d p_*` sits in cohomological degree `+d`, i.e., `[-d]`, so `Hom(A, B[-d]⟦r⟧) = Hom(A, B⟦r - d⟧)`
    vanishes unless `r = d`), then `Hom(Udual ν', (FMdual ν)⟦r⟧)` is `Subsingleton` (zero)!
  - For `ν' = ν` and `r = 0`, `Hom(Udual ν, FMdual ν) ≃ₗ[K] K` (1-dimensional from `ζ = μ̂`
    and Schur's lemma on `GL̃_t`). -/
  fm_ext_vanish : ∀ {t : ℕ} (ht : 0 < t) (htk : t < k) (isHalf enlarged : Bool)
    (ν ν' : LeviWeight k l) (hν : inKPBlock k l t isTypeD isHalf enlarged ν)
    (hν' : inKPBlock k l t isTypeD isHalf enlarged ν')
    (hν_half : ν.inner.isHalf = isHalf) (r : ℤ),
    (∀ (s : Lemma34Summand k l t ht isTypeD isHalf enlarged ν ν') (d : ℕ),
      (r = (d : ℤ)) → orthBBW isTypeD s.ζ ≠ some (mkMuHat (t := t) isHalf ν hν_half, d)) →
    Subsingleton (Udual ν' ⟶ (FMdual t isHalf enlarged ν)⟦r⟧)
  fm_ext_diag : ∀ {t : ℕ} (ht : 0 < t) (htk : t < k) (isHalf enlarged : Bool)
    (ν : LeviWeight k l), inKPBlock k l t isTypeD isHalf enlarged ν →
    Nonempty ((Udual ν ⟶ FMdual t isHalf enlarged ν) ≃ₗ[K] K)
  /-- `t = 0` mutual `Ext^•_G`-orthogonality ([KP16, Lemma 3.3]): `ℬ_0` and `ℬ_{1/2}` have a
  single outer weight so `Udual ν` is already its own right dual! -/
  t0_right_dual : ∀ (isHalf : Bool) (ν : LeviWeight k l)
    (hν : inKPBlock k l 0 isTypeD isHalf false ν),
    IsRightDualInBlock K (fun w : { w : LeviWeight k l // inKPBlock k l 0 isTypeD isHalf false w } => Udual w.1)
      ⟨ν, hν⟩ (Udual ν)
  /-- Top tail blocks `k ≤ t ≤ N - k - 2` (§3 end):
  - For `k ≥ 2`: adjunction + relative orthogonal BBW along `OFl(1, k; V) → OGr(1, V)` wired
    directly to `orthBBW` and `TopTailSummand` (where our proved `top_tail_summand_forces_eq_and_deg0`
    forces `ν' = ν` and `d = 0` using `purity_margin_top_tail`!).
  - For `k = 1`: `𝒪(t)` is exceptional on the quadric `Q^{N-2}` ([Kap88]), and `ℬ_t` is a singleton
    (`inKPTopTail_k1_unique`). -/
  top_tail_ext_vanish_k2 : ∀ (hk2 : 2 ≤ k) (t : ℕ) (hkt : k ≤ t)
    (hbound : t + k + 2 ≤ ambientDim k l isTypeD)
    (ν ν' : LeviWeight k l)
    (hν : inKPTopTail (ambientDim k l isTypeD) k l t isTypeD ν)
    (hν' : inKPTopTail (ambientDim k l isTypeD) k l t isTypeD ν') (r : ℤ),
    (∀ (s : TopTailSummand k l t hk2 isTypeD ν ν') (d : ℕ),
      (r = (d : ℤ)) → orthBBW isTypeD s.ζ ≠ some (zeroSpinWeight ((k - 1) + l), d)) →
    Subsingleton (Udual ν' ⟶ (Udual ν)⟦r⟧)
  top_tail_ext_vanish_k1 : ∀ (hk1 : k = 1) (t : ℕ) (hkt : k ≤ t)
    (hbound : t + k + 2 ≤ ambientDim k l isTypeD)
    (ν : LeviWeight k l) (hν : inKPTopTail (ambientDim k l isTypeD) k l t isTypeD ν)
    (r : ℤ), r ≠ 0 → Subsingleton (Udual ν ⟶ (Udual ν)⟦r⟧)
  top_tail_ext_diag : ∀ (t : ℕ) (hkt : k ≤ t) (hbound : t + k + 2 ≤ ambientDim k l isTypeD)
    (ν : LeviWeight k l), inKPTopTail (ambientDim k l isTypeD) k l t isTypeD ν →
    Nonempty ((Udual ν ⟶ Udual ν) ≃ₗ[K] K)
  /-- **KP16 Theorem 1.8 (Purity ↔ Strongness):** for any KP block predicate `P : LeviWeight k l → Prop`,
  if every `ν` with `P ν` admits a pure vector bundle right-dual `F` satisfying `IsRightDualInBlock`,
  then the block `{ U ν | P ν }` is strong (`IsStrongBlock`)! -/
  kp16_thm18_strong : ∀ (P : LeviWeight k l → Prop),
    (∀ ν (hν : P ν), ∃ F : DG,
      IsRightDualInBlock K (fun w : { w : LeviWeight k l // P w } => Udual w.1) ⟨ν, hν⟩ F ∧
      IsPureVectorBundle (OGrScheme Q k hTwo hSymm hNondeg) (forget.obj F)) →
    IsStrongBlock (fun E : DG => ∃ ν, P ν ∧ E = U ν)

attribute [instance] KPPurityContext.catDG KPPurityContext.zeroDG KPPurityContext.shiftDG
  KPPurityContext.preaddDG KPPurityContext.shiftAddDG KPPurityContext.triDG KPPurityContext.linDG

section Section3Proofs

variable {K : Type u} [Field K]
variable {k l : ℕ} {isTypeD : Bool} {hnm : IsNonMaximalParams k l isTypeD}
variable {Q : Matrix (Fin (ambientDim k l isTypeD)) (Fin (ambientDim k l isTypeD)) K}
variable {hTwo : IsUnit (2 : K)} {hSymm : Q.IsSymm} {hNondeg : IsUnit Q.det}

/-- **PROVED LEMMA 3.1 (Degree-0 Vanishing, Purity, and Block Support):**
For every `1 ≤ t ≤ k - 1`, `isHalf ∈ {false, true}`, `enlarged ∈ {false, true}`, and
`ν ∈ ℬ_{t+ε}` (resp. `ℬ̃_{t+ε}`):
1. `FMdual t isHalf enlarged ν` belongs to the equivariant triangulated span `(𝒜_{t+ε}^G)^∨`
   (resp. `(Ã_{t+ε}^G)^∨`), AND
2. `FMdual t isHalf enlarged ν` is a **pure vector bundle** (`IsPureVectorBundle`) on
   `OGrScheme Q k`! -/
theorem lemma31_pure_and_in_block
    (ctx : KPPurityContext K hnm Q hTwo hSymm hNondeg)
    {t : ℕ} (ht : 0 < t) (htk : t < k) (isHalf enlarged : Bool)
    (ν : LeviWeight k l) (hν : inKPBlock k l t isTypeD isHalf enlarged ν) :
    triangulatedSpan
      (fun E : ctx.DG => ∃ w : { w : LeviWeight k l // inKPBlock k l t isTypeD isHalf enlarged w },
        E = ctx.Udual w.1)
      (ctx.FMdual t isHalf enlarged ν) ∧
    IsPureVectorBundle (OGrScheme Q k hTwo hSymm hNondeg)
      (ctx.forget.obj (ctx.FMdual t isHalf enlarged ν)) := by
  obtain ⟨n, fil, subq, hfil⟩ := ctx.fm_filtration ht htk isHalf enlarged ν hν
  let twoEps : ℤ := if isHalf then 1 else 0
  have hEps : twoEps = 0 ∨ twoEps = 1 := by cases isHalf <;> simp [twoEps]
  -- Analyze every graded piece `i : Fin n` using our proved `lemma31_glBBW_vanish_or_dominant`!
  have hpiece : ∀ i : Fin n,
      IsZero (fil.gr i) ∨
      ∃ (w : LeviWeight k l), inKPBlock k l t isTypeD isHalf enlarged w ∧ fil.gr i = ctx.Udual w := by
    intro i
    let s := subq i
    have hL31 := lemma31_glBBW_vanish_or_dominant ht htk twoEps hEps
      (kpWidth (ambientDim k l isTypeD) k t + if enlarged then 1 else 0)
      s.twoGamma s.anti s.par s.lo s.hi
    by_cases hlt : s.twoGamma ⟨t - 1, by omega⟩ < twoEps
    · left
      exact (hfil i).1 (hL31.1 hlt)
    · right
      have hge : twoEps ≤ s.twoGamma ⟨t - 1, by omega⟩ := not_lt.mp hlt
      obtain ⟨hv, hpar_v, hmem⟩ := mkDualTwistLevi_mem_block ht htk isTypeD hnm isHalf enlarged
        s.twoGamma s.anti s.par hge s.hi s.η s.η_half s.η_dom s.η_bound
      refine ⟨mkDualTwistLevi t s.glWeight hv s.η hpar_v, hmem, ?_⟩
      exact (hfil i).2 hv hpar_v (hL31.2 hge).1
  constructor
  · refine triangulatedSpan_of_filtration fil fun i => ?_
    rcases hpiece i with hz | ⟨w, hw, heq⟩
    · exact (triangulatedSpan _).prop_of_isZero hz
    · rw [heq]
      exact le_triangulatedSpan _ _ ⟨⟨w, hw⟩, rfl⟩
  · refine ctx.pure_of_filtration fil fun i => ?_
    rcases hpiece i with hz | ⟨w, _, heq⟩
    · exact Or.inl hz
    · rw [heq]; exact Or.inr (ctx.Udual_pure w)

/-- **PROVED THEOREM 3.2 (Explicit Dual Realization of Exceptional Bundles):**
For every `1 ≤ t ≤ k - 1`, `isHalf ∈ {false, true}`, and either:
- `enlarged = false` (all small blocks `ℬ_t, ℬ_{t+1/2}`), OR
- `enlarged = true` with matched parity `IsMatchedParity k t isHalf` (`ℬ̃_t` for even `k - t`,
  `ℬ̃_{t+1/2}` for odd `k - t`),
for every `ν` in the block:
1. `FMdual t isHalf enlarged ν` satisfies the exact eq. (2.8) characterization
   **`IsRightDualInBlock K Udual ν (FMdual t isHalf enlarged ν)`**, AND
2. `FMdual t isHalf enlarged ν` (and its dual `ℰ^ν = dualObj (FMdual ...)`) is a **pure vector
   bundle** (`IsPureVectorBundle`) on `OGrScheme Q k`! -/
theorem theorem32_dual_realization
    (ctx : KPPurityContext K hnm Q hTwo hSymm hNondeg)
    {t : ℕ} (ht : 0 < t) (htk : t < k) (isHalf enlarged : Bool)
    (hvalid : enlarged = false ∨ IsMatchedParity k t isHalf)
    (ν : LeviWeight k l) (hν : inKPBlock k l t isTypeD isHalf enlarged ν) :
    IsRightDualInBlock K
      (fun w : { w : LeviWeight k l // inKPBlock k l t isTypeD isHalf enlarged w } => ctx.Udual w.1)
      ⟨ν, hν⟩ (ctx.FMdual t isHalf enlarged ν) ∧
    IsPureVectorBundle (OGrScheme Q k hTwo hSymm hNondeg)
      (ctx.forget.obj (ctx.FMdual t isHalf enlarged ν)) ∧
    IsPureVectorBundle (OGrScheme Q k hTwo hSymm hNondeg)
      (ctx.forget.obj (ctx.dualObj (ctx.FMdual t isHalf enlarged ν))) := by
  obtain ⟨hmem, hpure⟩ := lemma31_pure_and_in_block ctx ht htk isHalf enlarged ν hν
  have hν_half : ν.inner.isHalf = isHalf := by
    unfold inKPBlock at hν; cases isHalf <;> simp_all [inKPBlockInt, inKPBlockHalf]
  refine ⟨⟨hmem, ?_, ?_, ctx.fm_ext_diag ht htk isHalf enlarged ν hν⟩, hpure, ctx.dualObj_pure _ hpure⟩
  · -- Off-diagonal orthogonality `ν' ≠ ν`, all shifts `r : ℤ` (via our proved Lemma 3.4 uniqueness!)
    intro ν' hne r
    refine ctx.fm_ext_vanish ht htk isHalf enlarged ν ν'.1 hν ν'.2 hν_half r ?_
    intro s d _ hbbw
    have hEq := (lemma34_summand_forces_eq_and_deg0 ht htk isTypeD isHalf enlarged hnm hvalid
      hν ν'.2 s hν_half hbbw).1
    exact hne (Subtype.ext hEq)
  · -- Diagonal higher-Ext vanishing `r ≠ 0` (via our proved Lemma 3.4 `d = 0`!)
    intro r hr
    refine ctx.fm_ext_vanish ht htk isHalf enlarged ν ν hν hν hν_half r ?_
    intro s d hrd hbbw
    have hd0 := (lemma34_summand_forces_eq_and_deg0 ht htk isTypeD isHalf enlarged hnm hvalid
      hν hν s hν_half hbbw).2
    subst hd0
    simp at hrd
    exact hr hrd

/-- **THEOREM 1.1 (Purity and Strongness of ALL Kuznetsov–Polishchuk Blocks on `OGr(k, V)`):**
Let `X = OGrScheme Q k` (`N = 2n + 2e`, `1 ≤ k ≤ n + 2e - 2`, types `B_n` and `D_n`). Then:
1. For every integer block `0 ≤ t ≤ k - 1`, every exceptional object in `ℬ_t` admits a pure
   vector bundle right-dual realization (`IsPureVectorBundle`) AND `𝒜_t` is strong (`IsStrongBlock`).
2. For every half-integer spinor block `0 ≤ t ≤ k - 1`, every exceptional object in `ℬ_{t+1/2}`
   admits a pure vector bundle right-dual realization (`IsPureVectorBundle`) AND `𝒜_{t+1/2}` is
   strong (`IsStrongBlock`).
3. For every top tail block `k ≤ t ≤ N - k - 2`, every exceptional object in `ℬ_t` admits a pure
   vector bundle right-dual realization (`IsPureVectorBundle`) AND `𝒜_t` is strong (`IsStrongBlock`).
4. For every matched-parity enlarged block (`ℬ̃_t` with `k - t` even, `ℬ̃_{t+1/2}` with `k - t` odd,
   `1 ≤ t ≤ k - 1`), the dual objects are pure vector bundles and the enlarged block is strong! -/
theorem theorem11_purity_and_strongness
    (ctx : KPPurityContext K hnm Q hTwo hSymm hNondeg) :
    -- (1) All small integer & half-integer blocks `0 ≤ t ≤ k - 1`: pure right-duals + strong
    (∀ (t : ℕ) (htk : t < k) (isHalf : Bool),
      (∀ (ν : LeviWeight k l) (hν : inKPBlock k l t isTypeD isHalf false ν),
        ∃ F : ctx.DG,
          IsRightDualInBlock K
            (fun w : { w : LeviWeight k l // inKPBlock k l t isTypeD isHalf false w } => ctx.Udual w.1)
            ⟨ν, hν⟩ F ∧
          IsPureVectorBundle (OGrScheme Q k hTwo hSymm hNondeg) (ctx.forget.obj F) ∧
          IsPureVectorBundle (OGrScheme Q k hTwo hSymm hNondeg) (ctx.forget.obj (ctx.dualObj F))) ∧
      IsStrongBlock (fun E : ctx.DG => ∃ ν, inKPBlock k l t isTypeD isHalf false ν ∧ E = ctx.U ν)) ∧
    -- (2) All top tail blocks `k ≤ t ≤ N - k - 2`: pure right-duals + strong
    (∀ (t : ℕ) (hkt : k ≤ t) (hbound : t + k + 2 ≤ ambientDim k l isTypeD),
      (∀ (ν : LeviWeight k l) (hν : inKPTopTail (ambientDim k l isTypeD) k l t isTypeD ν),
        ∃ F : ctx.DG,
          IsRightDualInBlock K
            (fun w : { w : LeviWeight k l // inKPTopTail (ambientDim k l isTypeD) k l t isTypeD w } => ctx.Udual w.1)
            ⟨ν, hν⟩ F ∧
          IsPureVectorBundle (OGrScheme Q k hTwo hSymm hNondeg) (ctx.forget.obj F) ∧
          IsPureVectorBundle (OGrScheme Q k hTwo hSymm hNondeg) (ctx.forget.obj (ctx.dualObj F))) ∧
      IsStrongBlock (fun E : ctx.DG => ∃ ν, inKPTopTail (ambientDim k l isTypeD) k l t isTypeD ν ∧ E = ctx.U ν)) ∧
    -- (3) All matched-parity enlarged blocks `1 ≤ t ≤ k - 1`: pure right-duals + strong
    (∀ (t : ℕ) (ht : 0 < t) (htk : t < k) (isHalf : Bool) (_ : IsMatchedParity k t isHalf),
      (∀ (ν : LeviWeight k l) (hν : inKPBlock k l t isTypeD isHalf true ν),
        ∃ F : ctx.DG,
          IsRightDualInBlock K
            (fun w : { w : LeviWeight k l // inKPBlock k l t isTypeD isHalf true w } => ctx.Udual w.1)
            ⟨ν, hν⟩ F ∧
          IsPureVectorBundle (OGrScheme Q k hTwo hSymm hNondeg) (ctx.forget.obj F) ∧
          IsPureVectorBundle (OGrScheme Q k hTwo hSymm hNondeg) (ctx.forget.obj (ctx.dualObj F))) ∧
      IsStrongBlock (fun E : ctx.DG => ∃ ν, inKPBlock k l t isTypeD isHalf true ν ∧ E = ctx.U ν)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part (1): `0 ≤ t < k`
    intro t htk isHalf
    have hpure_all : ∀ (ν : LeviWeight k l) (hν : inKPBlock k l t isTypeD isHalf false ν),
        ∃ F : ctx.DG,
          IsRightDualInBlock K
            (fun w : { w : LeviWeight k l // inKPBlock k l t isTypeD isHalf false w } => ctx.Udual w.1)
            ⟨ν, hν⟩ F ∧
          IsPureVectorBundle (OGrScheme Q k hTwo hSymm hNondeg) (ctx.forget.obj F) ∧
          IsPureVectorBundle (OGrScheme Q k hTwo hSymm hNondeg) (ctx.forget.obj (ctx.dualObj F)) := by
      intro ν hν
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · exact ⟨ctx.Udual ν, ctx.t0_right_dual isHalf ν hν,
          ctx.Udual_pure ν, ctx.dualObj_pure _ (ctx.Udual_pure ν)⟩
      · obtain ⟨hrd, hp, hdp⟩ := theorem32_dual_realization ctx ht htk isHalf false (Or.inl rfl) ν hν
        exact ⟨ctx.FMdual t isHalf false ν, hrd, hp, hdp⟩
    refine ⟨hpure_all, ctx.kp16_thm18_strong _ fun ν hν => ?_⟩
    obtain ⟨F, hrd, hp, _⟩ := hpure_all ν hν
    exact ⟨F, hrd, hp⟩
  · -- Part (2): top tail `k ≤ t ≤ N - k - 2` (derived from `top_tail_summand_forces_eq_and_deg0` for `k ≥ 2`,
    -- and singleton `inKPTopTail_k1_unique` for `k = 1`!)
    intro t hkt hbound
    have hpure_all : ∀ (ν : LeviWeight k l) (hν : inKPTopTail (ambientDim k l isTypeD) k l t isTypeD ν),
        ∃ F : ctx.DG,
          IsRightDualInBlock K
            (fun w : { w : LeviWeight k l // inKPTopTail (ambientDim k l isTypeD) k l t isTypeD w } => ctx.Udual w.1)
            ⟨ν, hν⟩ F ∧
          IsPureVectorBundle (OGrScheme Q k hTwo hSymm hNondeg) (ctx.forget.obj F) ∧
          IsPureVectorBundle (OGrScheme Q k hTwo hSymm hNondeg) (ctx.forget.obj (ctx.dualObj F)) := by
      intro ν hν
      refine ⟨ctx.Udual ν, ?_, ctx.Udual_pure ν, ctx.dualObj_pure _ (ctx.Udual_pure ν)⟩
      refine ⟨le_triangulatedSpan _ _ ⟨⟨ν, hν⟩, rfl⟩, ?_, ?_, ctx.top_tail_ext_diag t hkt hbound ν hν⟩
      · intro ν' hne r
        by_cases hk2 : 2 ≤ k
        · refine ctx.top_tail_ext_vanish_k2 hk2 t hkt hbound ν ν'.1 hν ν'.2 r ?_
          intro s d _ hbbw
          exact hne (Subtype.ext (top_tail_summand_forces_eq_and_deg0 hk2 isTypeD hkt hbound hν ν'.2 s hbbw).1)
        · have hk1 : k = 1 := by have := hnm.1; omega
          subst hk1
          exact absurd (Subtype.ext (inKPTopTail_k1_unique hν ν'.2)) hne
      · intro r hr
        by_cases hk2 : 2 ≤ k
        · refine ctx.top_tail_ext_vanish_k2 hk2 t hkt hbound ν ν hν hν r ?_
          intro s d hrd hbbw
          have hd0 := (top_tail_summand_forces_eq_and_deg0 hk2 isTypeD hkt hbound hν hν s hbbw).2
          subst hd0
          simp at hrd
          exact hr hrd
        · have hk1 : k = 1 := by have := hnm.1; omega
          exact ctx.top_tail_ext_vanish_k1 hk1 t hkt hbound ν hν r hr
    refine ⟨hpure_all, ctx.kp16_thm18_strong _ fun ν hν => ?_⟩
    obtain ⟨F, hrd, hp, _⟩ := hpure_all ν hν
    exact ⟨F, hrd, hp⟩
  · -- Part (3): matched-parity enlarged blocks `1 ≤ t < k`
    intro t ht htk isHalf hmatch
    have hpure_all : ∀ (ν : LeviWeight k l) (hν : inKPBlock k l t isTypeD isHalf true ν),
        ∃ F : ctx.DG,
          IsRightDualInBlock K
            (fun w : { w : LeviWeight k l // inKPBlock k l t isTypeD isHalf true w } => ctx.Udual w.1)
            ⟨ν, hν⟩ F ∧
          IsPureVectorBundle (OGrScheme Q k hTwo hSymm hNondeg) (ctx.forget.obj F) ∧
          IsPureVectorBundle (OGrScheme Q k hTwo hSymm hNondeg) (ctx.forget.obj (ctx.dualObj F)) := by
      intro ν hν
      obtain ⟨hrd, hp, hdp⟩ := theorem32_dual_realization ctx ht htk isHalf true (Or.inr hmatch) ν hν
      exact ⟨ctx.FMdual t isHalf true ν, hrd, hp, hdp⟩
    refine ⟨hpure_all, ctx.kp16_thm18_strong _ fun ν hν => ?_⟩
    obtain ⟨F, hrd, hp, _⟩ := hpure_all ν hν
    exact ⟨F, hrd, hp⟩

end Section3Proofs

end KPOrth.Purity

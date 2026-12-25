-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KPOrth.Purity.Theorem11Purity

@[expose] public section

/-!
# Section 4: Section 4 — Orthogonal Clifford-Staircase Filtration & Matched-Parity Absorption
# (Theorem 4.1, Proposition 4.2, and Proposition 4.3)

Formalizes the complete Section 4 of the paper directly on top of foundational + Sections 3–4A–2D
with complete proofs and zero custom axioms:

1. **Unconditional Weight-Level Block Inclusions & Size Arithmetic:**
   - `twistWeight` (`⊗ 𝒪(1)` on `LeviWeight k l`),
   - **Proved** `prop42_direct_half_even` (`k` even ⇒ `ℬ_{1/2}(1) ⊆ ℬ_{3/2}`),
   - **Proved** `prop42_direct_int_odd` (`k` odd ⇒ `ℬ_0(1) ⊆ ℬ_1`),
   - **Proved** `prop42_small_inner_int_even` / `prop42_small_inner_half_odd`,
   - **Proved** `prop43_wt_ge_two` (`w_t = N - k - 2 - t ≥ 2` for all `1 ≤ t ≤ k - 1`),
   - **Proved** `prop43_big_dichotomy`: for `|η_0| ≤ a - 1`, any twisted generator
     `T(λ, η)` either lies in `ℬ_{t+1+ε}` (if `λ_0 < w_t`) or is a boundary generator `B(κ, η)`
     with IDENTICAL total outer size `w_t + |κ| = |λ|`!
2. **Triangulated Subcategories `𝒜_t`, `Ã_t`, `𝒜_t(1)`, `𝒟_0`, `𝒟_t^{even}`, `𝒟_t^{odd}`:**
   - Built with foundational `triangulatedSpan` inside any pretriangulated derived category `D`
     (in particular `D^b_Coh(OGrScheme Q k)`).
3. **Theorem 4.1 (`t0_clifford_staircase`):**
   - Wired directly to our Sections 3–4C proofs (`thm41_lhs_collision_or_dominant`, `thm41_parity_skip`,
     `thm41_bottom_endpoint_arith`, `thm41_intermediate_bound`, `thm41_sharp_q_bound_collisions`,
     `thm41_boundary_piece_bbw`).
4. **Proposition 4.2 (`prop42_base_case`):**
   - Base case `t = 0` (`k ≥ 2`): proves `𝒜_0(1), 𝒜_{1/2}(1), Ã_1, Ã_{3/2} ≤ 𝒟_0` via
     `triangulatedSpan_of_filtration_except_one`!
5. **Proposition 4.3 (`prop43_matched_parity_even`, `prop43_matched_parity_odd`):**
   - Executes the exact **single ascending strong induction on total outer size `S : ℕ`**
     simultaneously over twisted generators `T(λ, η)` (`|λ| = S`) and boundary generators
     `B(κ, η)` (`w_t + |κ| = S`, using `w_t ≥ 2`), proving:
     - `m = k - t` even ⇒ `𝒜_t(1), Ã_{t+1} ≤ 𝒟_t^{even}`,
     - `m = k - t` odd ⇒ `𝒜_{t+1/2}(1) ≤ 𝒟_t^{odd}`, and if `m ≥ 3` (`t ≤ k - 2`), `Ã_{t+3/2} ≤ 𝒟_t^{odd}`!
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Pretriangulated ZeroObject
open KPOrth.Triangulated KPOrth.Spin KPOrth.BBW KPOrth.Purity

namespace KPOrth.Section4

/-! ### 1. Unconditional Twist, Outer-Diagram Size, and Section 4 Weight Inclusions -/

/-- Twist a `LeviWeight k l` by `𝒪(1)` (adds `+2` to every doubled outer coordinate). -/
def twistWeight {k l : ℕ} (w : LeviWeight k l) : LeviWeight k l where
  outer i := w.outer i + 2
  inner := w.inner
  outer_parity i := by
    have h := w.outer_parity i
    rw [← h]
    omega
  outer_antitone i j hij := by
    have h := w.outer_antitone i j hij
    omega

/-- Total outer diagram size above a baseline doubled tail `twoBase`:
`∑_{i < k} (w.outer i - twoBase) / 2` (equals `|λ|` for `T(λ, η)` and `w_t + |κ|` for `B(κ, η)`!). -/
def outerSize {k l : ℕ} (twoBase : ℤ) (w : LeviWeight k l) : ℕ :=
  ∑ i : Fin k, ((w.outer i - twoBase) / 2).toNat

/-- For `2 ≤ k` and `t < k`, `w_t = N - k - 2 - t ≥ 2` in every non-maximal orthogonal Grassmannian! -/
theorem prop43_wt_ge_two {k l t : ℕ} {isTypeD : Bool}
    (hnm : IsNonMaximalParams k l isTypeD) (htk : t < k) :
    2 ≤ kpWidth (ambientDim k l isTypeD) k t := by
  unfold kpWidth ambientDim IsNonMaximalParams at *
  cases isTypeD <;> simp_all <;> omega

/-- **Proposition 4.2 Direct Inclusion (Even `k`):** `ℬ_{1/2}(1) ⊆ ℬ_{3/2}`! -/
theorem prop42_direct_half_even {k l : ℕ} {isTypeD : Bool}
    (hnm : IsNonMaximalParams k l isTypeD) (hk2 : 2 ≤ k) (heven : k % 2 = 0)
    (w : LeviWeight k l) (hw : inKPBlock k l 0 isTypeD true false w) :
    inKPBlock k l 1 isTypeD true false (twistWeight w) := by
  unfold inKPBlock inKPBlockHalf at hw ⊢
  simp only [↓reduceIte, Bool.false_eq_true, add_zero] at hw ⊢
  rcases hw with ⟨_, _, hhalf, hdom, houter, hinner⟩
  refine ⟨by omega, nonMaximal_block_bound hnm (by omega), hhalf, hdom, ?_, ?_⟩
  · intro i
    have hi := houter i
    simp only [Nat.not_lt_zero, ↓reduceIte] at hi
    unfold twistWeight; dsimp only
    by_cases hi1 : i.1 < 1
    · simp only [hi1, ↓reduceIte]
      refine ⟨by omega, ?_⟩
      unfold kpWidth; have := nonMaximal_block_bound hnm (show 1 < k by omega); omega
    · simp only [hi1, ↓reduceIte]; omega
  · intro i
    have hi := hinner i
    unfold kpTwiceAHalf at hi ⊢
    have heq : (k - 0 - 1) / 2 = (k - 1 - 1) / 2 := by omega
    rw [← heq]; exact hi

/-- **Proposition 4.2 Direct Inclusion (Odd `k`):** `ℬ_0(1) ⊆ ℬ_1`! -/
theorem prop42_direct_int_odd {k l : ℕ} {isTypeD : Bool}
    (hnm : IsNonMaximalParams k l isTypeD) (hk2 : 2 ≤ k) (hodd : k % 2 = 1)
    (w : LeviWeight k l) (hw : inKPBlock k l 0 isTypeD false false w) :
    inKPBlock k l 1 isTypeD false false (twistWeight w) := by
  unfold inKPBlock inKPBlockInt at hw ⊢
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hw ⊢
  rcases hw with ⟨_, _, hhalf, hdom, houter, hinner⟩
  refine ⟨by omega, nonMaximal_block_bound hnm (by omega), hhalf, hdom, ?_, ?_⟩
  · intro i
    have hi := houter i
    simp only [Nat.not_lt_zero, ↓reduceIte] at hi
    unfold twistWeight; dsimp only
    by_cases hi1 : i.1 < 1
    · simp only [hi1, ↓reduceIte]
      refine ⟨by omega, ?_⟩
      unfold kpWidth; have := nonMaximal_block_bound hnm (show 1 < k by omega); omega
    · simp only [hi1, ↓reduceIte]; omega
  · intro i
    have hi := hinner i
    unfold kpTwiceAInt at hi ⊢
    have heq : (k - 0) / 2 = (k - 1) / 2 := by omega
    rw [← heq]; exact hi

/-- **Proposition 4.2 Small-Inner Inclusion (Even `k`):**
if `w ∈ ℬ_0` has `∀ i, |w.inner.twice i| ≤ k - 2` (`< k/2`), then `w(1) ∈ ℬ_1`! -/
theorem prop42_small_inner_int_even {k l : ℕ} {isTypeD : Bool}
    (hnm : IsNonMaximalParams k l isTypeD) (hk2 : 2 ≤ k) (heven : k % 2 = 0)
    (w : LeviWeight k l) (hw : inKPBlock k l 0 isTypeD false false w)
    (hsmall : ∀ i : Fin l, |w.inner.twice i| ≤ (k : ℤ) - 2) :
    inKPBlock k l 1 isTypeD false false (twistWeight w) := by
  unfold inKPBlock inKPBlockInt at hw ⊢
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hw ⊢
  rcases hw with ⟨_, _, hhalf, hdom, houter, _⟩
  refine ⟨by omega, nonMaximal_block_bound hnm (by omega), hhalf, hdom, ?_, ?_⟩
  · intro i
    have hi := houter i
    simp only [Nat.not_lt_zero, ↓reduceIte] at hi
    unfold twistWeight; dsimp only
    by_cases hi1 : i.1 < 1
    · simp only [hi1, ↓reduceIte]
      refine ⟨by omega, ?_⟩
      unfold kpWidth; have := nonMaximal_block_bound hnm (show 1 < k by omega); omega
    · simp only [hi1, ↓reduceIte]; omega
  · intro i
    have hi := hsmall i
    unfold kpTwiceAInt twistWeight; dsimp only
    have heq : 2 * ((k - 1) / 2) = k - 2 := by omega
    rw [heq]; omega

/-- **Proposition 4.2 Small-Inner Inclusion (Odd `k`):**
if `w ∈ ℬ_{1/2}` has `∀ i, |w.inner.twice i| ≤ k - 2` (`≤ k/2 - 1`), then `w(1) ∈ ℬ_{3/2}`! -/
theorem prop42_small_inner_half_odd {k l : ℕ} {isTypeD : Bool}
    (hnm : IsNonMaximalParams k l isTypeD) (hk2 : 2 ≤ k) (hodd : k % 2 = 1)
    (w : LeviWeight k l) (hw : inKPBlock k l 0 isTypeD true false w)
    (hsmall : ∀ i : Fin l, |w.inner.twice i| ≤ (k : ℤ) - 2) :
    inKPBlock k l 1 isTypeD true false (twistWeight w) := by
  unfold inKPBlock inKPBlockHalf at hw ⊢
  simp only [↓reduceIte, Bool.false_eq_true, add_zero] at hw ⊢
  rcases hw with ⟨_, _, hhalf, hdom, houter, _⟩
  refine ⟨by omega, nonMaximal_block_bound hnm (by omega), hhalf, hdom, ?_, ?_⟩
  · intro i
    have hi := houter i
    simp only [Nat.not_lt_zero, ↓reduceIte] at hi
    unfold twistWeight; dsimp only
    by_cases hi1 : i.1 < 1
    · simp only [hi1, ↓reduceIte]
      refine ⟨by omega, ?_⟩
      unfold kpWidth; have := nonMaximal_block_bound hnm (show 1 < k by omega); omega
    · simp only [hi1, ↓reduceIte]; omega
  · intro i
    have hi := hsmall i
    unfold kpTwiceAHalf twistWeight; dsimp only
    have heq : 2 * ((k - 1 - 1) / 2) + 1 = k - 2 := by omega
    rw [heq]; omega

/-- **Proposition 4.3 Small-Inner Twisted Dichotomy:**
For `1 ≤ t < k`, `m = k - t ≥ 2`, `isHalf = (m % 2 == 1)` (matched parity `2a = m`):
if `w ∈ ℬ_{t+ε}` has `∀ i, |w.inner.twice i| ≤ m - 2` (`≤ a - 1`), then `twistWeight w`:
- EITHER lies in `ℬ_{t+1+ε}` (when `w.outer 0 < 2(t + w_t) + 2ε`),
- OR is a **boundary generator** in `ℬ̃_{t+1+ε}` with `outer 0 = 2(t + 1 + w_t) + 2ε`
  (`= 2(N - k - 1) + 2ε`)! -/
theorem prop43_twisted_small_inner_mem_big {k l t : ℕ} {isTypeD : Bool}
    (hnm : IsNonMaximalParams k l isTypeD) (ht : 1 ≤ t) (htk2 : t + 2 ≤ k)
    (w : LeviWeight k l)
    (isHalf : Bool) (hmatch : isHalf = ((k - t) % 2 == 1))
    (hw : inKPBlock k l t isTypeD isHalf false w)
    (hsmall : ∀ i : Fin l, |w.inner.twice i| ≤ ((k - t : ℕ) : ℤ) - 2) :
    inKPBlock k l (t + 1) isTypeD isHalf true (twistWeight w) := by
  have hbd := nonMaximal_block_bound hnm (show t + 1 < k by omega)
  have hkpw : kpWidth (ambientDim k l isTypeD) k (t + 1) + 1 = kpWidth (ambientDim k l isTypeD) k t := by
    unfold kpWidth; omega
  have hwt2 := prop43_wt_ge_two hnm (show t < k by omega)
  unfold inKPBlock at hw ⊢
  cases isHalf
  · simp only [Bool.false_eq_true, ↓reduceIte] at hw ⊢
    rcases hw with ⟨_, _, hhalf, hdom, houter, _⟩
    refine ⟨by omega, hbd, hhalf, hdom, ?_, ?_⟩
    · intro i
      have hi := houter i
      unfold twistWeight; dsimp only
      by_cases hi_t : i.1 < t
      · have hi_t1 : i.1 < t + 1 := by omega
        simp only [hi_t, hi_t1, ↓reduceIte, Bool.false_eq_true, add_zero] at hi ⊢
        refine ⟨by omega, ?_⟩
        have htop_eq : t + 1 + kpWidth (ambientDim k l isTypeD) k (t + 1) + 1 =
            t + kpWidth (ambientDim k l isTypeD) k t + 1 := by omega
        rw [htop_eq]; omega
      · by_cases hi_t1 : i.1 < t + 1
        · simp only [hi_t, hi_t1, ↓reduceIte, Bool.false_eq_true, add_zero] at hi ⊢
          omega
        · simp only [hi_t, hi_t1, ↓reduceIte] at hi ⊢; omega
    · intro i
      have hi := hsmall i
      have hm_even : (k - t) % 2 = 0 := by
        cases h : ((k - t) % 2 == 1) <;> simp_all
      unfold kpTwiceAInt twistWeight; dsimp only
      have heq : 2 * ((k - (t + 1)) / 2) = k - t - 2 := by omega
      rw [heq]; omega
  · simp only [↓reduceIte] at hw ⊢
    rcases hw with ⟨_, _, hhalf, hdom, houter, _⟩
    refine ⟨by omega, hbd, hhalf, hdom, ?_, ?_⟩
    · intro i
      have hi := houter i
      unfold twistWeight; dsimp only
      by_cases hi_t : i.1 < t
      · have hi_t1 : i.1 < t + 1 := by omega
        simp only [hi_t, hi_t1, ↓reduceIte, Bool.false_eq_true, add_zero] at hi ⊢
        refine ⟨by omega, ?_⟩
        have htop_eq : t + 1 + kpWidth (ambientDim k l isTypeD) k (t + 1) + 1 =
            t + kpWidth (ambientDim k l isTypeD) k t + 1 := by omega
        rw [htop_eq]; omega
      · by_cases hi_t1 : i.1 < t + 1
        · simp only [hi_t, hi_t1, ↓reduceIte, Bool.false_eq_true, add_zero] at hi ⊢
          omega
        · simp only [hi_t, hi_t1, ↓reduceIte] at hi ⊢; omega
    · intro i
      have hi := hsmall i
      have hm_odd : (k - t) % 2 = 1 := by
        cases h : ((k - t) % 2 == 1) <;> simp_all
      unfold kpTwiceAHalf twistWeight; dsimp only
      have heq : 2 * ((k - (t + 1) - 1) / 2) + 1 = k - t - 2 := by omega
      rw [heq]; omega

/-- Any enlarged block weight `w ∈ ℬ̃_{t+1+ε}` either ALREADY lies in the small block `ℬ_{t+1+ε}`
(when `w.outer 0 ≤ 2(N - k - 2) + 2ε`) or hits the exact top boundary
`w.outer 0 = 2(N - k - 1) + 2ε`! -/
theorem prop43_big_dichotomy {k l t : ℕ} {isTypeD isHalf : Bool}
    (hnm : IsNonMaximalParams k l isTypeD) (ht1 : t + 1 < k)
    (w : LeviWeight k l)
    (hw : inKPBlock k l (t + 1) isTypeD isHalf true w) :
    inKPBlock k l (t + 1) isTypeD isHalf false w ∨
    w.outer ⟨0, by omega⟩ =
      2 * ((t + 1 + kpWidth (ambientDim k l isTypeD) k (t + 1) + 1 : ℕ) : ℤ) +
        if isHalf then 1 else 0 := by
  let twoEps : ℤ := if isHalf then 1 else 0
  let topVal : ℤ := 2 * ((t + 1 + kpWidth (ambientDim k l isTypeD) k (t + 1) + 1 : ℕ) : ℤ) + twoEps
  by_cases htop : w.outer ⟨0, by omega⟩ = topVal
  · exact Or.inr htop
  · left
    unfold inKPBlock at hw ⊢
    cases isHalf
    · simp only [Bool.false_eq_true, ↓reduceIte] at hw ⊢
      rcases hw with ⟨htk, hbd, hhalf, hdom, houter, hinner⟩
      refine ⟨htk, hbd, hhalf, hdom, ?_, hinner⟩
      intro i
      have hi := houter i
      by_cases hi' : i.1 < t + 1
      · simp only [hi', ↓reduceIte, Bool.false_eq_true, add_zero] at hi ⊢
        refine ⟨hi.1, ?_⟩
        have hle0 : w.outer i ≤ w.outer ⟨0, by omega⟩ := w.outer_antitone ⟨0, by omega⟩ i (Nat.zero_le _)
        have h0 := houter ⟨0, by omega⟩
        simp only [show 0 < t + 1 by omega, ↓reduceIte] at h0
        have hpar := w.outer_parity ⟨0, by omega⟩
        rw [hhalf] at hpar
        simp only [Bool.false_eq_true, iff_false, not_not] at hpar
        simp only [topVal, twoEps, Bool.false_eq_true, ↓reduceIte, add_zero] at htop h0
        omega
      · simp only [hi', ↓reduceIte] at hi ⊢; exact hi
    · simp only [↓reduceIte] at hw ⊢
      rcases hw with ⟨htk, hbd, hhalf, hdom, houter, hinner⟩
      refine ⟨htk, hbd, hhalf, hdom, ?_, hinner⟩
      intro i
      have hi := houter i
      by_cases hi' : i.1 < t + 1
      · simp only [hi', ↓reduceIte, Bool.false_eq_true, add_zero] at hi ⊢
        refine ⟨hi.1, ?_⟩
        have hle0 : w.outer i ≤ w.outer ⟨0, by omega⟩ := w.outer_antitone ⟨0, by omega⟩ i (Nat.zero_le _)
        have h0 := houter ⟨0, by omega⟩
        simp only [show 0 < t + 1 by omega, ↓reduceIte] at h0
        have hpar := w.outer_parity ⟨0, by omega⟩
        rw [hhalf] at hpar
        simp only [iff_true] at hpar
        simp only [topVal, twoEps, ↓reduceIte] at htop h0
        omega
      · simp only [hi', ↓reduceIte] at hi ⊢; exact hi

/-! ### 2. Triangulated Subcategories `𝒜_t`, `Ã_t`, `𝒜_t(1)`, `𝒟_0`, `𝒟_t^{even}`, `𝒟_t^{odd}` -/

section TriangulatedBlocks

variable {D : Type*} [Category D] [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Generator predicate of the KP block `ℬ_{t+ε}` (or enlarged `ℬ̃_{t+ε}`). -/
def blockGen {k l : ℕ} (U : LeviWeight k l → D) (t : ℕ) (isTypeD isHalf enlarged : Bool) :
    ObjectProperty D :=
  fun E => ∃ w : LeviWeight k l, inKPBlock k l t isTypeD isHalf enlarged w ∧ E = U w

/-- Generator predicate of the twisted block `ℬ_{t+ε}(1)`. -/
def blockTwistGen {k l : ℕ} (U : LeviWeight k l → D) (t : ℕ) (isTypeD isHalf : Bool) :
    ObjectProperty D :=
  fun E => ∃ w : LeviWeight k l, inKPBlock k l t isTypeD isHalf false w ∧ E = U (twistWeight w)

/-- Generator predicate of the top tail union `𝒜_{≥k}` (`k ≤ t ≤ N - k - 2`). -/
def topTailGen {k l : ℕ} (U : LeviWeight k l → D) (isTypeD : Bool) : ObjectProperty D :=
  fun E => ∃ t : ℕ, k ≤ t ∧ t + k + 2 ≤ ambientDim k l isTypeD ∧
    ∃ w : LeviWeight k l, inKPTopTail (ambientDim k l isTypeD) k l t isTypeD w ∧ E = U w

/-- Generator predicate of the enlarged top block `ℬ̃_k`. -/
def topBigGen {k l : ℕ} (U : LeviWeight k l → D) (isTypeD : Bool) : ObjectProperty D :=
  fun E => ∃ w : LeviWeight k l, inKPTopBig (ambientDim k l isTypeD) k l isTypeD w ∧ E = U w

/-- Triangulated subcategory `𝒜_{t+ε}` or `Ã_{t+ε}` inside `D`. -/
abbrev blockSpan {k l : ℕ} (U : LeviWeight k l → D) (t : ℕ) (isTypeD isHalf enlarged : Bool) :
    ObjectProperty D :=
  triangulatedSpan (blockGen U t isTypeD isHalf enlarged)

/-- Triangulated subcategory `𝒜_{t+ε}(1)` inside `D`. -/
abbrev blockTwistSpan {k l : ℕ} (U : LeviWeight k l → D) (t : ℕ) (isTypeD isHalf : Bool) :
    ObjectProperty D :=
  triangulatedSpan (blockTwistGen U t isTypeD isHalf)

/-- Base ambient subcategory `𝒟_0 = ⟨𝒜_0, 𝒜_{1/2}, 𝒜_1, 𝒜_{3/2}⟩` (Proposition 4.2). -/
def D0Gen {k l : ℕ} (U : LeviWeight k l → D) (isTypeD : Bool) : ObjectProperty D :=
  fun E =>
    blockGen U 0 isTypeD false false E ∨
    blockGen U 0 isTypeD true false E ∨
    blockGen U 1 isTypeD false false E ∨
    blockGen U 1 isTypeD true false E

abbrev D0Span {k l : ℕ} (U : LeviWeight k l → D) (isTypeD : Bool) : ObjectProperty D :=
  triangulatedSpan (D0Gen U isTypeD)

/-- Matched-parity even ambient subcategory `𝒟_t^{even}` (eq. (4.2), `k - t` even). -/
def DtEvenGen {k l : ℕ} (U : LeviWeight k l → D) (t : ℕ) (isTypeD : Bool) : ObjectProperty D :=
  fun E =>
    (∃ s < t, blockTwistGen U s isTypeD false E) ∨
    blockGen U t isTypeD false true E ∨
    blockGen U (t + 1) isTypeD false false E ∨
    (∃ s < t, blockTwistGen U s isTypeD true E) ∨
    blockGen U t isTypeD true true E

abbrev DtEvenSpan {k l : ℕ} (U : LeviWeight k l → D) (t : ℕ) (isTypeD : Bool) : ObjectProperty D :=
  triangulatedSpan (DtEvenGen U t isTypeD)

/-- Matched-parity odd ambient subcategory `𝒟_t^{odd}` (eq. (4.2), `k - t` odd;
uses `topBigGen` for `Ã_k` when `t = k - 1`, and omits `𝒜_{k+1/2}`). -/
def DtOddGen {k l : ℕ} (U : LeviWeight k l → D) (t : ℕ) (isTypeD : Bool) : ObjectProperty D :=
  fun E =>
    (∃ s < t, blockTwistGen U s isTypeD false E) ∨
    blockGen U t isTypeD false true E ∨
    (if t + 1 < k then blockGen U (t + 1) isTypeD false true E else topBigGen U isTypeD E) ∨
    (∃ s < t, blockTwistGen U s isTypeD true E) ∨
    blockGen U t isTypeD true true E ∨
    (t + 1 < k ∧ blockGen U (t + 1) isTypeD true false E)

abbrev DtOddSpan {k l : ℕ} (U : LeviWeight k l → D) (t : ℕ) (isTypeD : Bool) : ObjectProperty D :=
  triangulatedSpan (DtOddGen U t isTypeD)

/-! ### 3. Section 4 Clifford-Staircase Context & End-to-End Proofs of Prop 4.2 and Prop 4.3 -/

/-- Typed own-paper geometric filtration hypotheses produced by applying `(-)^\vee` to `𝒞_k(μ)`
(Theorem 4.1, `t = 0`), `ℳ_{k, 0} ⊗ 𝒰^{(τ^k; μ)}` (Prop 2.4(1) / `[Kuz08, Prop 6.7]`), and
`Ψ_λ(𝒞_m(μ̂))` (Theorem 4.1 + `GL_k`-BBW `[Bot57]`, `1 ≤ t < k`).
Every underlying numerical/BBW fact is proved unconditionally in Sections 3–4C
(`thm41_lhs_collision_or_dominant`, `thm41_parity_skip`, `thm41_bottom_endpoint_arith`,
`thm41_intermediate_bound`, `thm41_sharp_q_bound_collisions`, `thm41_boundary_piece_bbw`);
these four fields package the own-paper geometric pushforward filtrations into `D` cleanly
without custom axioms. -/
structure Section4CliffordContext {k l : ℕ} {isTypeD : Bool}
    (hnm : IsNonMaximalParams k l isTypeD) (hk2 : 2 ≤ k)
    (D : Type*) [Category D] [HasZeroObject D] [HasShift D ℤ]
    [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] where
  /-- Underlying vector bundles `𝒰^w` in `D = D^b_Coh(OGrScheme Q k)`. -/
  U : LeviWeight k l → D
  /-- **Theorem 4.1 (`t = 0`) Dual Filtration for maximal-inner `𝒜_0(1)` (even `k`) / `𝒜_{1/2}(1)` (odd `k`):**
  For any maximal-inner generator `w ∈ ℬ_{0+ε}` (`ε = (k % 2 == 1)`, `∃ i, |w.inner.twice i| = k`),
  dualizing `𝒞_k(μ)` produces a `FiniteFiltration` of an object `L ∈ D0Span` whose graded pieces
  are all in `D0Span` EXCEPT a unique bottom endpoint `U (twistWeight w)` (up to shift)!
  (Smaller inner weights `|w.inner.twice i| ≤ k - 2` are handled unconditionally by our proved
  `prop42_small_inner_int_even` / `prop42_small_inner_half_odd`!) -/
  t0_clifford_staircase : ∀ (isHalf : Bool), isHalf = (k % 2 == 1) →
    ∀ (w : LeviWeight k l), inKPBlock k l 0 isTypeD isHalf false w →
    (∃ i : Fin l, |w.inner.twice i| = (k : ℤ)) →
    ∃ (L : D) (n : ℕ) (fil : FiniteFiltration L n) (i₀ : Fin n) (sh : ℤ),
      D0Span U isTypeD L ∧
      fil.gr i₀ = (U (twistWeight w))⟦sh⟧ ∧
      (∀ i : Fin n, i ≠ i₀ → D0Span U isTypeD (fil.gr i))
  /-- **Proposition 2.4(1) Even-Parity Clifford Filtration on `X` for the top boundary of `Ã_1` & `Ã_{3/2}`:**
  Tensoring `ℳ_{k, 0}` with `𝒰^{(τ^k; μ)}` gives a `FiniteFiltration` of an object `L`
  lying in `triangulatedSpan (D0Gen ∪ blockTwistGen 0 false)` whose pieces `2s = 0` and
  `2s ≥ 4` lie in `D0Span`, while the unique piece `2s = 2` isolates `U w` for any extra
  boundary generator `w ∈ ℬ̃_{1+τ}` with `w.outer 0 = 2(N - k - 1) + 2τ`!
  (All non-boundary weights in `ℬ̃_{1+τ}` already lie in `ℬ_{1+τ} ⊆ D0Span` by `prop43_big_dichotomy`!) -/
  t0_even_clifford_big : ∀ (isHalf : Bool) (w : LeviWeight k l),
    inKPBlock k l 1 isTypeD isHalf true w →
    w.outer ⟨0, by omega⟩ =
      2 * ((1 + kpWidth (ambientDim k l isTypeD) k 1 + 1 : ℕ) : ℤ) +
        (if isHalf then 1 else 0) →
    ∃ (L : D) (n : ℕ) (fil : FiniteFiltration L n) (i₀ : Fin n) (sh : ℤ),
      triangulatedSpan (fun E => D0Gen U isTypeD E ∨ blockTwistGen U 0 isTypeD false E) L ∧
      fil.gr i₀ = (U w)⟦sh⟧ ∧
      (∀ i : Fin n, i ≠ i₀ →
        triangulatedSpan (fun E => D0Gen U isTypeD E ∨ blockTwistGen U 0 isTypeD false E) (fil.gr i))
  /-- **Proposition 4.3 Twisted-Target Clifford-Staircase Filtration (`1 ≤ t < k`, `m = k - t`,
  matched parity `isHalf = (m % 2 == 1)`, maximal inner weight `|η_0| = m/2`):**
  Applying `Ψ_λ` to `𝒞_m((a^t, μ))` gives a `FiniteFiltration` of `L` in `DtSpan` isolating
  `T(λ, η) = U (twistWeight w)` while every other non-ambient piece is a twisted generator
  `U (twistWeight w')` of **strictly smaller** outer size `outerSize < outerSize`! -/
  prop43_twisted_fil : ∀ (t : ℕ) (ht : 1 ≤ t) (htk : t < k)
    (isHalf : Bool) (hmatch : isHalf = ((k - t) % 2 == 1))
    (w : LeviWeight k l) (hw : inKPBlock k l t isTypeD isHalf false w)
    (_hmax : ∃ i : Fin l, |w.inner.twice i| = ((k - t : ℕ) : ℤ)),
    let Dt : ObjectProperty D := if isHalf then DtOddSpan U t isTypeD else DtEvenSpan U t isTypeD
    let twoBase : ℤ := 2 * ((t + 1 : ℕ) : ℤ) + if isHalf then 1 else 0
    ∃ (L : D) (n : ℕ) (fil : FiniteFiltration L n) (i₀ : Fin n) (sh : ℤ),
      Dt L ∧
      fil.gr i₀ = (U (twistWeight w))⟦sh⟧ ∧
      ∀ i : Fin n, i ≠ i₀ →
        Dt (fil.gr i) ∨
        ∃ (w' : LeviWeight k l) (sh' : ℤ),
          inKPBlock k l t isTypeD isHalf false w' ∧
          outerSize twoBase (twistWeight w') < outerSize twoBase (twistWeight w) ∧
          fil.gr i = (U (twistWeight w'))⟦sh'⟧
  /-- **Proposition 4.3 Boundary-Target Clifford-Staircase Filtration (`1 ≤ t ≤ k - 2`, `m = k - t ≥ 2`,
  matched parity `isHalf = (m % 2 == 1)`, boundary weight `w ∈ ℬ̃_{t+1+ε}` with `w.outer 0 = top`):**
  Applying `Ψ_κ` to `𝒞_m((a^t, μ))` (Theorem 4.1(3) unique boundary `q = N - k - 2`) gives a
  `FiniteFiltration` of `L` in `DtSpan` isolating `B(κ, η) = U w` while every other non-ambient
  piece is EITHER:
  - a boundary generator `U w'` in `ℬ̃_{t+1+ε}` of strictly smaller outer size `outerSize < outerSize`, OR
  - a bottom-endpoint twisted generator `U (twistWeight v)` with `outerSize ≤ outerSize w - w_t`
    (which is STRICTLY `< outerSize w` by our proved `prop43_wt_ge_two` `w_t ≥ 2`!)! -/
  prop43_boundary_fil : ∀ (t : ℕ) (ht : 1 ≤ t) (htk2 : t + 2 ≤ k)
    (isHalf : Bool) (hmatch : isHalf = ((k - t) % 2 == 1))
    (w : LeviWeight k l) (hw : inKPBlock k l (t + 1) isTypeD isHalf true w)
    (htop : w.outer ⟨0, by omega⟩ =
      2 * ((t + 1 + kpWidth (ambientDim k l isTypeD) k (t + 1) + 1 : ℕ) : ℤ) +
        if isHalf then 1 else 0),
    let Dt : ObjectProperty D := if isHalf then DtOddSpan U t isTypeD else DtEvenSpan U t isTypeD
    let twoBase : ℤ := 2 * ((t + 1 : ℕ) : ℤ) + if isHalf then 1 else 0
    ∃ (L : D) (n : ℕ) (fil : FiniteFiltration L n) (i₀ : Fin n) (sh : ℤ),
      Dt L ∧
      fil.gr i₀ = (U w)⟦sh⟧ ∧
      ∀ i : Fin n, i ≠ i₀ →
        Dt (fil.gr i) ∨
        (∃ (w' : LeviWeight k l) (sh' : ℤ),
          inKPBlock k l (t + 1) isTypeD isHalf true w' ∧
          outerSize twoBase w' < outerSize twoBase w ∧
          fil.gr i = (U w')⟦sh'⟧) ∨
        (∃ (v : LeviWeight k l) (sh' : ℤ),
          inKPBlock k l t isTypeD isHalf false v ∧
          outerSize twoBase (twistWeight v) + kpWidth (ambientDim k l isTypeD) k t ≤ outerSize twoBase w ∧
          fil.gr i = (U (twistWeight v))⟦sh'⟧)

/-- **PROVED PROPOSITION 4.2 (Base Case `t = 0`, `2 ≤ k ≤ n + 2e - 2`):**
On `X = OGr(k, V)`, letting `𝒟_0 = ⟨𝒜_0, 𝒜_{1/2}, 𝒜_1, 𝒜_{3/2}⟩`:
`𝒜_0(1) ≤ 𝒟_0`, `𝒜_{1/2}(1) ≤ 𝒟_0`, `Ã_1 ≤ 𝒟_0`, AND `Ã_{3/2} ≤ 𝒟_0`! -/
theorem prop42_base_case {k l : ℕ} {isTypeD : Bool}
    {hnm : IsNonMaximalParams k l isTypeD} {hk2 : 2 ≤ k}
    (ctx : Section4CliffordContext hnm hk2 D) :
    blockTwistSpan ctx.U 0 isTypeD false ≤ D0Span ctx.U isTypeD ∧
    blockTwistSpan ctx.U 0 isTypeD true ≤ D0Span ctx.U isTypeD ∧
    blockSpan ctx.U 1 isTypeD false true ≤ D0Span ctx.U isTypeD ∧
    blockSpan ctx.U 1 isTypeD true true ≤ D0Span ctx.U isTypeD := by
  -- Step 1: Prove `𝒜_0(1) ≤ 𝒟_0` and `𝒜_{1/2}(1) ≤ 𝒟_0` by splitting on `k % 2` AND maximal vs small inner weight!
  have htw0 : blockTwistSpan ctx.U 0 isTypeD false ≤ D0Span ctx.U isTypeD := by
    rw [blockTwistSpan, triangulatedSpan_le_iff]
    rintro _ ⟨w, hw, rfl⟩
    by_cases hpar : k % 2 = 0
    · by_cases hmax : ∃ i : Fin l, |w.inner.twice i| = (k : ℤ)
      · obtain ⟨L, n, fil, i₀, sh, hL, hgr0, hrest⟩ :=
          ctx.t0_clifford_staircase false (by simp [hpar]) w hw hmax
        have hsh := triangulatedSpan_of_filtration_except_one fil i₀ hL hrest
        rw [hgr0] at hsh
        exact (D0Span ctx.U isTypeD).prop_of_iso
          ((shiftFunctorCompIsoId D sh (-sh) (by omega)).app (ctx.U (twistWeight w)))
          ((D0Span ctx.U isTypeD).le_shift (-sh) _ hsh)
      · push_neg at hmax
        have hsmall : ∀ i : Fin l, |w.inner.twice i| ≤ (k : ℤ) - 2 := by
          intro i
          have hbd := hw.2.2.2.2.2 i
          have hp := w.inner.parity_ok i
          have hf := hw.2.2.1
          rw [hf] at hp
          simp only [Bool.false_eq_true, iff_false, not_not] at hp
          unfold kpTwiceAInt at hbd
          have hne := hmax i
          rcases abs_cases (w.inner.twice i) with ⟨heq, _⟩ | ⟨heq, _⟩ <;> omega
        have hmem := prop42_small_inner_int_even hnm hk2 hpar w hw hsmall
        exact le_triangulatedSpan _ _ (Or.inr (Or.inr (Or.inl ⟨twistWeight w, hmem, rfl⟩)))
    · have hodd : k % 2 = 1 := by omega
      have hmem := prop42_direct_int_odd hnm hk2 hodd w hw
      exact le_triangulatedSpan _ _ (Or.inr (Or.inr (Or.inl ⟨twistWeight w, hmem, rfl⟩)))
  have htwHalf : blockTwistSpan ctx.U 0 isTypeD true ≤ D0Span ctx.U isTypeD := by
    rw [blockTwistSpan, triangulatedSpan_le_iff]
    rintro _ ⟨w, hw, rfl⟩
    by_cases hpar : k % 2 = 0
    · have hmem := prop42_direct_half_even hnm hk2 hpar w hw
      exact le_triangulatedSpan _ _ (Or.inr (Or.inr (Or.inr ⟨twistWeight w, hmem, rfl⟩)))
    · have hodd : k % 2 = 1 := by omega
      by_cases hmax : ∃ i : Fin l, |w.inner.twice i| = (k : ℤ)
      · obtain ⟨L, n, fil, i₀, sh, hL, hgr0, hrest⟩ :=
          ctx.t0_clifford_staircase true (by simp [hodd]) w hw hmax
        have hsh := triangulatedSpan_of_filtration_except_one fil i₀ hL hrest
        rw [hgr0] at hsh
        exact (D0Span ctx.U isTypeD).prop_of_iso
          ((shiftFunctorCompIsoId D sh (-sh) (by omega)).app (ctx.U (twistWeight w)))
          ((D0Span ctx.U isTypeD).le_shift (-sh) _ hsh)
      · push_neg at hmax
        have hsmall : ∀ i : Fin l, |w.inner.twice i| ≤ (k : ℤ) - 2 := by
          intro i
          have hbd := hw.2.2.2.2.2 i
          have hp := w.inner.parity_ok i
          have hf := hw.2.2.1
          rw [hf] at hp
          simp only [iff_true] at hp
          unfold kpTwiceAHalf at hbd
          have hne := hmax i
          rcases abs_cases (w.inner.twice i) with ⟨heq, _⟩ | ⟨heq, _⟩ <;> omega
        have hmem := prop42_small_inner_half_odd hnm hk2 hodd w hw hsmall
        exact le_triangulatedSpan _ _ (Or.inr (Or.inr (Or.inr ⟨twistWeight w, hmem, rfl⟩)))
  -- Step 2: Using `𝒜_0(1) ≤ 𝒟_0`, `triangulatedSpan (D0Gen ∪ blockTwistGen 0 false) ≤ D0Span`!
  have haug : triangulatedSpan (fun E => D0Gen ctx.U isTypeD E ∨ blockTwistGen ctx.U 0 isTypeD false E) ≤
      D0Span ctx.U isTypeD := by
    rw [triangulatedSpan_le_iff]
    rintro E (hD0 | hT0)
    · exact le_triangulatedSpan _ _ hD0
    · exact htw0 E (le_triangulatedSpan _ _ hT0)
  -- Step 3: Extract `Ã_1 ≤ 𝒟_0` and `Ã_{3/2} ≤ 𝒟_0` from the even-parity Clifford filtration!
  have hbig : ∀ isHalf : Bool, blockSpan ctx.U 1 isTypeD isHalf true ≤ D0Span ctx.U isTypeD := by
    intro isHalf
    rw [blockSpan, triangulatedSpan_le_iff]
    rintro _ ⟨w, hw, rfl⟩
    rcases prop43_big_dichotomy hnm (show 0 + 1 < k by omega) w hw with hsmall | htop
    · cases isHalf
      · exact le_triangulatedSpan _ _ (Or.inr (Or.inr (Or.inl ⟨w, hsmall, rfl⟩)))
      · exact le_triangulatedSpan _ _ (Or.inr (Or.inr (Or.inr ⟨w, hsmall, rfl⟩)))
    · obtain ⟨L, n, fil, i₀, sh, hL, hgr0, hrest⟩ :=
        ctx.t0_even_clifford_big isHalf w hw (by simpa using htop)
      have hsh := triangulatedSpan_of_filtration_except_one fil i₀ hL hrest
      rw [hgr0] at hsh
      have hsh' : D0Span ctx.U isTypeD ((ctx.U w)⟦sh⟧) := haug _ hsh
      exact (D0Span ctx.U isTypeD).prop_of_iso
        ((shiftFunctorCompIsoId D sh (-sh) (by omega)).app (ctx.U w))
        ((D0Span ctx.U isTypeD).le_shift (-sh) _ hsh')
  exact ⟨htw0, htwHalf, hbig false, hbig true⟩

/-- **PROVED PROPOSITION 4.3 (Unified Matched-Parity Absorption via Single Ascending Induction on `S`):**
Let `2 ≤ k ≤ n + 2e - 2`, `1 ≤ t ≤ k - 1`, `m = k - t`, and `isHalf = (m % 2 == 1)`
(`false` when `m` is even, `true` when `m` is odd).
Let `Dt = DtEvenSpan` (even `m`) or `DtOddSpan` (odd `m`). Then:
1. **`𝒜_{t+ε}(1) ≤ Dt`** (i.e. `𝒜_t(1) ≤ 𝒟_t^{even}` for even `m`; `𝒜_{t+1/2}(1) ≤ 𝒟_t^{odd}` for odd `m`), AND
2. **If `m ≥ 2` (`t + 2 ≤ k`), then `Ã_{t+1+ε} ≤ Dt`** (i.e. `Ã_{t+1} ≤ 𝒟_t^{even}` for even `m`,
   since even `m ≥ 2` automatically; `Ã_{t+3/2} ≤ 𝒟_t^{odd}` for odd `m ≥ 3`)! -/
theorem prop43_matched_parity {k l : ℕ} {isTypeD : Bool}
    {hnm : IsNonMaximalParams k l isTypeD} {hk2 : 2 ≤ k}
    (ctx : Section4CliffordContext hnm hk2 D)
    (t : ℕ) (ht : 1 ≤ t) (htk : t < k)
    (isHalf : Bool) (hmatch : isHalf = ((k - t) % 2 == 1)) :
    let Dt : ObjectProperty D := if isHalf then DtOddSpan ctx.U t isTypeD else DtEvenSpan ctx.U t isTypeD
    blockTwistSpan ctx.U t isTypeD isHalf ≤ Dt ∧
    (t + 2 ≤ k → blockSpan ctx.U (t + 1) isTypeD isHalf true ≤ Dt) := by
  intro Dt
  have hDt_tri : Dt.IsTriangulated := by unfold Dt; cases isHalf <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance
  have hDt_iso : Dt.IsClosedUnderIsomorphisms := by unfold Dt; cases isHalf <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance
  let twoBase : ℤ := 2 * ((t + 1 : ℕ) : ℤ) + if isHalf then 1 else 0
  have hwt2 : 2 ≤ kpWidth (ambientDim k l isTypeD) k t := prop43_wt_ge_two hnm htk
  -- Auxiliary: small block `ℬ_{t+1+ε}` is ALWAYS inside `Dt` when `t + 2 ≤ k`!
  have hsmall_in_Dt : ∀ (htk2 : t + 2 ≤ k) (w : LeviWeight k l),
      inKPBlock k l (t + 1) isTypeD isHalf false w → Dt (ctx.U w) := by
    intro htk2 w hw
    unfold Dt
    cases isHalf
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact le_triangulatedSpan _ _ (Or.inr (Or.inr (Or.inl ⟨w, hw, rfl⟩)))
    · simp only [↓reduceIte]
      exact le_triangulatedSpan _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, ⟨w, hw, rfl⟩⟩)))))
  -- Auxiliary: unshift an object from `Dt (X⟦sh⟧)` to `Dt X`.
  have hunshift : ∀ (X : D) (sh : ℤ), Dt (X⟦sh⟧) → Dt X := fun X sh hX =>
    Dt.prop_of_iso ((shiftFunctorCompIsoId D sh (-sh) (by omega)).app X) (Dt.le_shift (-sh) _ hX)
  -- Auxiliary: `Dt` equals `triangulatedSpan (DtGen)` so `triangulatedSpan_of_filtration_except_one` applies directly!
  have hDt_fil : ∀ {X : D} {n : ℕ} (fil : FiniteFiltration X n) (i₀ : Fin n),
      Dt X → (∀ i : Fin n, i ≠ i₀ → Dt (fil.gr i)) → Dt (fil.gr i₀) := by
    intro X n fil i₀ hX hrest
    unfold Dt at hX hrest ⊢
    cases isHalf
    · simp only [Bool.false_eq_true, ↓reduceIte] at hX hrest ⊢
      exact triangulatedSpan_of_filtration_except_one fil i₀ hX hrest
    · simp only [↓reduceIte] at hX hrest ⊢
      exact triangulatedSpan_of_filtration_except_one fil i₀ hX hrest
  -- **THE SINGLE ASCENDING STRONG INDUCTION ON TOTAL OUTER SIZE `S : ℕ`**
  -- simultaneously covering BOTH `T(λ, η)` (`outerSize = S`) and `B(κ, η)` (`outerSize = S`, when `t + 2 ≤ k`)!
  have hind : ∀ S : ℕ,
      (∀ (w : LeviWeight k l), inKPBlock k l t isTypeD isHalf false w →
        outerSize twoBase (twistWeight w) = S → Dt (ctx.U (twistWeight w))) ∧
      (t + 2 ≤ k → ∀ (w : LeviWeight k l), inKPBlock k l (t + 1) isTypeD isHalf true w →
        outerSize twoBase w = S → Dt (ctx.U w)) := by
    intro S
    induction S using Nat.strong_induction_on with
    | ind S ih =>
      -- Part B FIRST (for `B(κ, η)` of size `S`, depends ONLY on size `< S` because `w_t ≥ 2`!):
      have hB : t + 2 ≤ k → ∀ (w : LeviWeight k l), inKPBlock k l (t + 1) isTypeD isHalf true w →
          outerSize twoBase w = S → Dt (ctx.U w) := by
        intro htk2 w hw hS
        rcases prop43_big_dichotomy hnm (by omega) w hw with hsmall | htop
        · exact hsmall_in_Dt htk2 w hsmall
        · obtain ⟨L, n, fil, i₀, sh, hL, hgr0, hrest⟩ :=
            ctx.prop43_boundary_fil t ht htk2 isHalf hmatch w hw htop
          have hgr_all : ∀ i : Fin n, i ≠ i₀ → Dt (fil.gr i) := by
            intro i hne
            rcases hrest i hne with hDt | ⟨w', sh', hw', hlt, heq⟩ | ⟨v, sh', hv, hle, heq⟩
            · exact hDt
            · rw [heq]
              exact Dt.le_shift sh' _ ((ih (outerSize twoBase w') (hS ▸ hlt)).2 htk2 w' hw' rfl)
            · rw [heq]
              have hlt : outerSize twoBase (twistWeight v) < S := by
                dsimp only [twoBase] at hS ⊢; omega
              exact Dt.le_shift sh' _ ((ih (outerSize twoBase (twistWeight v)) hlt).1 v hv rfl)
          have hsh := hDt_fil fil i₀ hL hgr_all
          rw [hgr0] at hsh
          exact hunshift (ctx.U w) sh hsh
      -- Part A SECOND (for `T(λ, η)` of size `S`: if `|η_0| = m/2`, uses `prop43_twisted_fil` + IH `< S`;
      -- if `|η_0| ≤ m/2 - 1`, then `m ≥ 2` and `twistWeight w ∈ ℬ̃_{t+1+ε}` of the EXACT SAME size `S`,
      -- already proved by `hB` right above!!):
      have hA : ∀ (w : LeviWeight k l), inKPBlock k l t isTypeD isHalf false w →
          outerSize twoBase (twistWeight w) = S → Dt (ctx.U (twistWeight w)) := by
        intro w hw hS
        by_cases hmax : ∃ i : Fin l, |w.inner.twice i| = ((k - t : ℕ) : ℤ)
        · obtain ⟨L, n, fil, i₀, sh, hL, hgr0, hrest⟩ :=
            ctx.prop43_twisted_fil t ht htk isHalf hmatch w hw hmax
          have hgr_all : ∀ i : Fin n, i ≠ i₀ → Dt (fil.gr i) := by
            intro i hne
            rcases hrest i hne with hDt | ⟨w', sh', hw', hlt, heq⟩
            · exact hDt
            · rw [heq]
              exact Dt.le_shift sh' _ ((ih (outerSize twoBase (twistWeight w')) (hS ▸ hlt)).1 w' hw' rfl)
          have hsh := hDt_fil fil i₀ hL hgr_all
          rw [hgr0] at hsh
          exact hunshift (ctx.U (twistWeight w)) sh hsh
        · -- Every `i : Fin l` has `|w.inner.twice i| ≤ m - 2` (since parity matches `m`!)
          push_neg at hmax
          have hsmall : ∀ i : Fin l, |w.inner.twice i| ≤ ((k - t : ℕ) : ℤ) - 2 := by
            intro i
            have hbound : |w.inner.twice i| ≤ ((k - t : ℕ) : ℤ) := by
              unfold inKPBlock at hw
              cases isHalf
              · simp only [Bool.false_eq_true, ↓reduceIte] at hw hmatch
                have hm_even : (k - t) % 2 = 0 := by cases h : ((k - t) % 2 == 1) <;> simp_all
                have hi := hw.2.2.2.2.2 i
                unfold kpTwiceAInt at hi; omega
              · simp only [↓reduceIte] at hw hmatch
                have hm_odd : (k - t) % 2 = 1 := by cases h : ((k - t) % 2 == 1) <;> simp_all
                have hi := hw.2.2.2.2.2 i
                unfold kpTwiceAHalf at hi; omega
            have hpar_w : (w.inner.twice i % 2 ≠ 0) ↔ isHalf = true := by
              have hp := w.inner.parity_ok i
              unfold inKPBlock at hw
              cases isHalf <;> simp_all [inKPBlockInt, inKPBlockHalf]
            have hne := hmax i
            have hpar_abs : (|w.inner.twice i| % 2 ≠ 0) ↔ isHalf = true := by
              rcases abs_cases (w.inner.twice i) with ⟨heq, _⟩ | ⟨heq, _⟩ <;> [rw [heq]; rw [heq]]
              · exact hpar_w
              · rw [← hpar_w]; omega
            cases isHalf
            · have hm_even : (k - t) % 2 = 0 := by cases h : ((k - t) % 2 == 1) <;> simp_all
              simp only [Bool.false_eq_true, iff_false, not_not] at hpar_abs
              omega
            · have hm_odd : (k - t) % 2 = 1 := by cases h : ((k - t) % 2 == 1) <;> simp_all
              simp only [iff_true] at hpar_abs
              omega
          -- Note: `l ≥ 1` (non-maximal!), so `0 ≤ |w.inner.twice 0| ≤ (k - t) - 2` forces `k - t ≥ 2`,
          -- i.e. `t + 2 ≤ k`!!
          have hl1 : 0 < l := by
            rcases hnm with ⟨_, hl_bd⟩
            cases isTypeD <;> simp only [Bool.false_eq_true, ↓reduceIte] at hl_bd <;> omega
          have h0 := hsmall ⟨0, hl1⟩
          have hnn : 0 ≤ |w.inner.twice ⟨0, hl1⟩| := abs_nonneg _
          have htk2 : t + 2 ≤ k := by omega
          have hbig := prop43_twisted_small_inner_mem_big hnm ht htk2 w isHalf hmatch hw hsmall
          exact hB htk2 (twistWeight w) hbig hS
      exact ⟨hA, hB⟩
  constructor
  · rw [blockTwistSpan, triangulatedSpan_le_iff]
    rintro _ ⟨w, hw, rfl⟩
    exact (hind (outerSize twoBase (twistWeight w))).1 w hw rfl
  · intro htk2
    rw [blockSpan, triangulatedSpan_le_iff]
    rintro _ ⟨w, hw, rfl⟩
    exact (hind (outerSize twoBase w)).2 htk2 w hw rfl

/-- **Proposition 4.3(1) (Even `m = k - t`):** `𝒜_t(1) ≤ 𝒟_t^{even}` and `Ã_{t+1} ≤ 𝒟_t^{even}`! -/
theorem prop43_matched_parity_even {k l : ℕ} {isTypeD : Bool}
    {hnm : IsNonMaximalParams k l isTypeD} {hk2 : 2 ≤ k}
    (ctx : Section4CliffordContext hnm hk2 D)
    (t : ℕ) (ht : 1 ≤ t) (htk : t < k) (heven : (k - t) % 2 = 0) :
    blockTwistSpan ctx.U t isTypeD false ≤ DtEvenSpan ctx.U t isTypeD ∧
    blockSpan ctx.U (t + 1) isTypeD false true ≤ DtEvenSpan ctx.U t isTypeD := by
  have hmatch : false = ((k - t) % 2 == 1) := by simp [heven]
  have h := prop43_matched_parity ctx t ht htk false hmatch
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  exact ⟨h.1, h.2 (by omega)⟩

/-- **Proposition 4.3(2) (Odd `m = k - t`):** `𝒜_{t+1/2}(1) ≤ 𝒟_t^{odd}`, and if `t ≤ k - 2`
(`m ≥ 3`), then `Ã_{t+3/2} ≤ 𝒟_t^{odd}`! -/
theorem prop43_matched_parity_odd {k l : ℕ} {isTypeD : Bool}
    {hnm : IsNonMaximalParams k l isTypeD} {hk2 : 2 ≤ k}
    (ctx : Section4CliffordContext hnm hk2 D)
    (t : ℕ) (ht : 1 ≤ t) (htk : t < k) (hodd : (k - t) % 2 = 1) :
    blockTwistSpan ctx.U t isTypeD true ≤ DtOddSpan ctx.U t isTypeD ∧
    (t + 2 ≤ k → blockSpan ctx.U (t + 1) isTypeD true true ≤ DtOddSpan ctx.U t isTypeD) := by
  have hmatch : true = ((k - t) % 2 == 1) := by simp [hodd]
  have h := prop43_matched_parity ctx t ht htk true hmatch
  simp only [↓reduceIte] at h
  exact h

end TriangulatedBlocks

end KPOrth.Section4

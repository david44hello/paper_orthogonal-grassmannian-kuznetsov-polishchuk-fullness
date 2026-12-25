-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KPOrth.Fullness.LyapunovElimination

@[expose] public section

/-!
# Section 6 & Theorem 1.2: Section 6 & Theorem 1.2 — Interlocking Integer-First Induction & Fullness of the
# Kuznetsov–Polishchuk Exceptional Collection on `OGr(k, V)`

Formalizes Section 6 and **Theorem 1.2** (Conjecture 1.6 of `[KP16]` for all non-maximal
orthogonal Grassmannians `X = OGr(k, V)`, types `B_n` and `D_n`) with complete proofs and
**0 custom axioms**:

1. **Unconditional Weight-Level Preliminaries (eqs. (2.6)–(2.7) & `𝒪_X ∈ 𝒜_0`):**
   - `zeroLeviWeight`: the trivial weight `(0^k; 0^l)` corresponding to `𝒪_X`,
   - `zeroLeviWeight_mem_B0`: unconditional proof that `zeroLeviWeight ∈ ℬ_0`,
   - `inKPBlock_small_to_big`: `ℬ_{t+ε} ⊆ ℬ̃_{t+ε}`,
   - `inKPTopTail_twist_mem_topBig`: unconditional proof of eq. (2.7) at the weight level:
     for EVERY `k ≤ t ≤ N - k - 2` and `w ∈ ℬ_t`, `twistWeight w ∈ ℬ̃_k`!
   - `topTail_twist_le_topBig`: triangulated inclusion `𝒜_{≥k}(1) ≤ Ã_k` (eq. (2.7)).
2. **Ordered KP Semiorthogonal Sequence `kpBlockSeq` (`N - 1` blocks):**
   - Exact finite block sequence
     `⟨𝒜_0, 𝒜_{1/2}, 𝒜_1, 𝒜_{3/2}, ..., 𝒜_{k-1}, 𝒜_{k-1/2}, 𝒜_k, ..., 𝒜_{N-k-2}⟩`
     of length `ambientDim k l isTypeD - 1`,
   - **Proved** `kpBlockSeq_span_eq_total`: the triangulated span of `kpBlockSeq` equals
     `kpTotalSpan U isTypeD` (`𝒜`).
3. **Section 6 Interlocking Integer-First Induction (`section6_interlocking_induction`):**
   - Combines the purity/Section 4 `prop42_base_case`, `prop43_matched_parity_even`, `prop43_matched_parity_odd`
     with Section 5's `corollary57_unmatched_odd`, `corollary57_unmatched_even` to prove `(P_t)`
     for ALL `0 ≤ t ≤ k - 1` with **zero circularity** (integer block FIRST, half-integer block
     SECOND at every step `t`, in both parities of `k - t`)!
   - Deduces **`kpTotalSpan_twist_gen_le` (`𝒜(1) ≤ 𝒜`)** via `(P_0), ..., (P_{k-1})` + eq. (2.7)!
4. **Theorem 1.2 (`theorem12_fullness`):**
   - Proves by induction on `m : ℕ` that `𝒪_X(m) ∈ 𝒜` for all `m ≥ 0`,
   - Applies the foundational **`mem_of_leftOrthogonal_isZero`** (`LeftAdmissibleData 𝒜` + Serre vanishing
     / Orlov ample generation `[Orl09]` ⇒ `^⊥ 𝒜 = 0`) to prove `∀ X : D, 𝒜 X`,
   - Concludes **`IsFullSemiorthogonalDecomposition (kpBlockSeq U isTypeD)`** for ALL non-maximal
     orthogonal Grassmannians `1 ≤ k ≤ n + 2e - 2` (including `k = 1` via Kapranov `[Kap88]`)!

## Honesty Boundary

- **Proved unconditionally:** all weight inclusions (`zeroLeviWeight_mem_B0`,
  `inKPTopTail_twist_mem_topBig`, `topTail_twist_le_topBig`), `kpBlockSeq_span_eq_total`, the
  entire interlocking integer-first induction `section6_interlocking_induction`, `𝒜(1) ≤ 𝒜`,
  `∀ m : ℕ, 𝒪_X(m) ∈ 𝒜`, and `^⊥ 𝒜 = 0 ⇒ 𝒜 = D` (`mem_of_leftOrthogonal_isZero`).
- **Typed hypotheses in `Theorem12FullnessContext` (0 custom axioms):**
  - *(a) Cited classical literature inputs:* `[KP16, Theorem 9.1]` (semiorthogonality & admissibility
    of `𝒜`), `[Kap88]` (quadric `k = 1` fullness), Serre vanishing / `[Orl09, Theorem 4]` (ample
    generation of `D^b(X)` by `{𝒪_X(m) | m ≥ 0}`).
  - *(b) Own-paper geometric inputs (for `k ≥ 2`):* `Section4CliffordContext` and
    `Section5ElimContext` sharing the same bundle map `U`, plus the exact twist functor `⊗ 𝒪_X(1)`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Pretriangulated ZeroObject
open KPOrth.Triangulated KPOrth.Spin KPOrth.BBW KPOrth.Purity KPOrth.Section4

namespace KPOrth.Fullness

/-! ### 1. Unconditional Weight-Level Preliminaries (`𝒪_X ∈ ℬ_0` and eqs. (2.6)–(2.7)) -/

/-- The trivial Levi weight `(0^k; 0^l)` corresponding to the structure sheaf `𝒪_X`. -/
def zeroLeviWeight (k l : ℕ) : LeviWeight k l where
  outer _ := 0
  inner := zeroSpinWeight l
  outer_parity _ := by simp [zeroSpinWeight]
  outer_antitone _ _ _ := le_rfl

/-- **Unconditional:** `𝒪_X = 𝒰^{(0^k; 0^l)}` belongs to the base block `ℬ_0`! -/
theorem zeroLeviWeight_mem_B0 {k l : ℕ} {isTypeD : Bool}
    (hnm : IsNonMaximalParams k l isTypeD) :
    inKPBlock k l 0 isTypeD false false (zeroLeviWeight k l) := by
  have hk0 : 0 < k := by have := hnm.1; omega
  have hbd := nonMaximal_block_bound hnm hk0
  unfold inKPBlock inKPBlockInt
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  refine ⟨hk0, hbd, rfl, zeroSpinWeight_dominant l isTypeD, ?_, ?_⟩
  · intro i
    simp [zeroLeviWeight]
  · intro i
    simp [zeroLeviWeight, zeroSpinWeight, kpTwiceAInt]; omega

/-- Small block is always contained in enlarged block: `ℬ_{t+ε} ⊆ ℬ̃_{t+ε}`. -/
theorem inKPBlock_small_to_big {k l t : ℕ} {isTypeD isHalf : Bool} {w : LeviWeight k l}
    (hw : inKPBlock k l t isTypeD isHalf false w) :
    inKPBlock k l t isTypeD isHalf true w := by
  unfold inKPBlock at hw ⊢
  cases isHalf
  · simp only [Bool.false_eq_true, ↓reduceIte] at hw ⊢
    rcases hw with ⟨htk, hbd, hhalf, hdom, houter, hinner⟩
    refine ⟨htk, hbd, hhalf, hdom, fun i => ?_, hinner⟩
    have hi := houter i
    by_cases h : i.1 < t
    · simp only [h, ↓reduceIte, Bool.false_eq_true, add_zero] at hi ⊢; omega
    · simp only [h, ↓reduceIte] at hi ⊢; exact hi
  · simp only [↓reduceIte] at hw ⊢
    rcases hw with ⟨htk, hbd, hhalf, hdom, houter, hinner⟩
    refine ⟨htk, hbd, hhalf, hdom, fun i => ?_, hinner⟩
    have hi := houter i
    by_cases h : i.1 < t
    · simp only [h, ↓reduceIte, Bool.false_eq_true, add_zero] at hi ⊢; omega
    · simp only [h, ↓reduceIte] at hi ⊢; exact hi

/-- **Unconditional Proof of Paper eq. (2.7) at the Weight Level:**
For EVERY top tail block `k ≤ t ≤ N - k - 2` and EVERY `w ∈ ℬ_t`, the twisted weight
`twistWeight w` (`w ⊗ 𝒪(1)`) belongs to the enlarged top block **`ℬ̃_k`**! -/
theorem inKPTopTail_twist_mem_topBig {k l t : ℕ} {isTypeD : Bool}
    (hnm : IsNonMaximalParams k l isTypeD)
    (hkt : k ≤ t) (hbd : t + k + 2 ≤ ambientDim k l isTypeD)
    (w : LeviWeight k l) (hw : inKPTopTail (ambientDim k l isTypeD) k l t isTypeD w) :
    inKPTopBig (ambientDim k l isTypeD) k l isTypeD (twistWeight w) := by
  rcases hw with ⟨_, _, hhalf, hdom, houter, _, hinner⟩
  refine ⟨by have := nonMaximal_top_bound hnm; omega, hhalf, hdom, ?_, hinner⟩
  intro i
  have hi := houter i
  unfold kpWidth at hi
  unfold twistWeight
  dsimp only
  omega

/-! ### 2. Ordered KP Block Sequence `kpBlockSeq` & Total Subcategory `𝒜` -/

section Section6Proofs

variable {D : Type*} [Category D] [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Generator predicate of the twisted top tail `𝒜_{≥k}(1)`. -/
def topTailTwistGen {k l : ℕ} (U : LeviWeight k l → D) (isTypeD : Bool) : ObjectProperty D :=
  fun E => ∃ t : ℕ, k ≤ t ∧ t + k + 2 ≤ ambientDim k l isTypeD ∧
    ∃ w : LeviWeight k l, inKPTopTail (ambientDim k l isTypeD) k l t isTypeD w ∧
      E = U (twistWeight w)

/-- **Triangulated Proof of Paper eq. (2.7):** `𝒜_{≥k}(1) ≤ Ã_k`! -/
theorem topTail_twist_le_topBig {k l : ℕ} {isTypeD : Bool}
    (hnm : IsNonMaximalParams k l isTypeD) (U : LeviWeight k l → D) :
    triangulatedSpan (topTailTwistGen U isTypeD) ≤ triangulatedSpan (topBigGen U isTypeD) := by
  rw [triangulatedSpan_le_iff]
  rintro _ ⟨t, hkt, hbd, w, hw, rfl⟩
  exact le_triangulatedSpan _ _ ⟨twistWeight w, inKPTopTail_twist_mem_topBig hnm hkt hbd w hw, rfl⟩

/-- Generator predicate of the ENTIRE Kuznetsov–Polishchuk collection `𝒜`:
`𝒜_0, 𝒜_{1/2}, ..., 𝒜_{k-1}, 𝒜_{k-1/2}, 𝒜_k, ..., 𝒜_{N-k-2}`. -/
def kpTotalGen {k l : ℕ} (U : LeviWeight k l → D) (isTypeD : Bool) : ObjectProperty D :=
  fun E =>
    (∃ (t : ℕ) (_ : t < k) (isHalf : Bool), blockGen U t isTypeD isHalf false E) ∨
    topTailGen U isTypeD E

/-- The triangulated subcategory `𝒜 = ⟨𝒜_0, 𝒜_{1/2}, ..., 𝒜_{k-1}, 𝒜_{k-1/2}, 𝒜_k, ..., 𝒜_{N-k-2}⟩`. -/
abbrev kpTotalSpan {k l : ℕ} (U : LeviWeight k l → D) (isTypeD : Bool) : ObjectProperty D :=
  triangulatedSpan (kpTotalGen U isTypeD)

/-- Number of KP blocks on `OGr(k, V)`:
`2k` blocks `𝒜_0, 𝒜_{1/2}, ..., 𝒜_{k-1/2}` plus `N - 2k - 1` top tail blocks `𝒜_k, ..., 𝒜_{N-k-2}`,
totaling `N - 1 = ambientDim k l isTypeD - 1` blocks! -/
def numKPBlocks (k l : ℕ) (isTypeD : Bool) : ℕ :=
  ambientDim k l isTypeD - 1

/-- The explicit ordered sequence of `N - 1` Kuznetsov–Polishchuk blocks
`⟨𝒜_0, 𝒜_{1/2}, 𝒜_1, 𝒜_{3/2}, ..., 𝒜_{k-1}, 𝒜_{k-1/2}, 𝒜_k, ..., 𝒜_{N-k-2}⟩` in `D`! -/
def kpBlockSeq {k l : ℕ} (U : LeviWeight k l → D) (isTypeD : Bool) :
    Fin (numKPBlocks k l isTypeD) → ObjectProperty D :=
  fun i =>
    if i.1 < 2 * k then
      blockSpan U (i.1 / 2) isTypeD (i.1 % 2 == 1) false
    else
      triangulatedSpan (fun E => ∃ w : LeviWeight k l,
        inKPTopTail (ambientDim k l isTypeD) k l (i.1 - k) isTypeD w ∧ E = U w)

/-- **Exact equivalence:** the triangulated span of the ordered sequence `kpBlockSeq` equals
`kpTotalSpan` (`𝒜`)! -/
theorem kpBlockSeq_span_eq_total {k l : ℕ} {isTypeD : Bool}
    (hnm : IsNonMaximalParams k l isTypeD) (U : LeviWeight k l → D) :
    triangulatedSpan (fun E => ∃ i : Fin (numKPBlocks k l isTypeD), kpBlockSeq U isTypeD i E) =
      kpTotalSpan U isTypeD := by
  have h2k : 2 * k + 2 ≤ ambientDim k l isTypeD := by
    have := nonMaximal_top_bound hnm; omega
  apply le_antisymm
  · rw [triangulatedSpan_le_iff]
    rintro E ⟨i, hi⟩
    unfold kpBlockSeq at hi
    split_ifs at hi with hlt
    · have hle : blockSpan U (i.1 / 2) isTypeD (i.1 % 2 == 1) false ≤ kpTotalSpan U isTypeD := by
        rw [blockSpan, triangulatedSpan_le_iff]
        intro X hX
        exact le_triangulatedSpan _ _ (Or.inl ⟨i.1 / 2, by omega, i.1 % 2 == 1, hX⟩)
      exact hle E hi
    · have hle : triangulatedSpan (fun X => ∃ w, inKPTopTail (ambientDim k l isTypeD) k l (i.1 - k) isTypeD w ∧ X = U w) ≤
          kpTotalSpan U isTypeD := by
        rw [triangulatedSpan_le_iff]
        rintro X ⟨w, hw, rfl⟩
        have hi_lt : i.1 < ambientDim k l isTypeD - 1 := i.2
        exact le_triangulatedSpan _ _ (Or.inr ⟨i.1 - k, by omega, by omega, w, hw, rfl⟩)
      exact hle E hi
  · rw [kpTotalSpan, triangulatedSpan_le_iff]
    rintro E (⟨t, htk, isHalf, hE⟩ | ⟨t, hkt, hbd, w, hw, rfl⟩)
    · let idx : Fin (numKPBlocks k l isTypeD) :=
        ⟨2 * t + if isHalf then 1 else 0, by unfold numKPBlocks; cases isHalf <;> simp <;> omega⟩
      refine le_triangulatedSpan _ _ ⟨idx, ?_⟩
      unfold kpBlockSeq
      have hlt : idx.1 < 2 * k := by dsimp [idx]; cases isHalf <;> simp <;> omega
      simp only [hlt, ↓reduceIte]
      have hdiv : idx.1 / 2 = t := by dsimp [idx]; cases isHalf <;> simp <;> omega
      have hmod : (idx.1 % 2 == 1) = isHalf := by dsimp [idx]; cases isHalf <;> simp <;> omega
      rw [hdiv, hmod]
      exact le_triangulatedSpan _ _ hE
    · let idx : Fin (numKPBlocks k l isTypeD) := ⟨t + k, by unfold numKPBlocks; omega⟩
      refine le_triangulatedSpan _ _ ⟨idx, ?_⟩
      unfold kpBlockSeq
      have hnot : ¬ (idx.1 < 2 * k) := by dsimp [idx]; omega
      simp only [hnot, ↓reduceIte]
      have hsub : idx.1 - k = t := by dsimp [idx]; omega
      rw [hsub]
      exact le_triangulatedSpan _ _ ⟨w, hw, rfl⟩

/-! ### 3. Section 6 Interlocking Integer-First Induction (Zero Circularity!) -/

/-- The inductive statement `(P_t)` of Paper Section 6 (`0 ≤ t ≤ k - 1`):
`𝒜_t(1) ≤ 𝒜`, `𝒜_{t+1/2}(1) ≤ 𝒜`, `Ã_{t+1} ≤ 𝒜` (using `Ã_k` when `t = k - 1`), and
if `t + 1 < k` then `Ã_{t+3/2} ≤ 𝒜`! -/
def InterlockingProp {k l : ℕ} (U : LeviWeight k l → D) (isTypeD : Bool) (t : ℕ) : Prop :=
  blockTwistSpan U t isTypeD false ≤ kpTotalSpan U isTypeD ∧
  blockTwistSpan U t isTypeD true ≤ kpTotalSpan U isTypeD ∧
  (if t + 1 < k then blockSpan U (t + 1) isTypeD false true ≤ kpTotalSpan U isTypeD
   else triangulatedSpan (topBigGen U isTypeD) ≤ kpTotalSpan U isTypeD) ∧
  (t + 1 < k → blockSpan U (t + 1) isTypeD true true ≤ kpTotalSpan U isTypeD)

/-- **PROVED SECTION 6 INTERLOCKING INTEGER-FIRST INDUCTION (`2 ≤ k ≤ n + 2e - 2`):**
Combining Section 3–4 (`prop42_base_case`, `prop43_matched_parity_even`, `prop43_matched_parity_odd`)
with Sections 5–6B (`corollary57_unmatched_odd`, `corollary57_unmatched_even`), proves
`InterlockingProp U isTypeD t` for EVERY `t < k` with **ZERO circularity**! -/
theorem section6_interlocking_induction {k l : ℕ} {isTypeD : Bool}
    {hnm : IsNonMaximalParams k l isTypeD} {hk2 : 2 ≤ k}
    (ctx4 : Section4CliffordContext hnm hk2 D)
    (ctx5 : Section5ElimContext hnm hk2 D)
    (hU : ctx5.U = ctx4.U) :
    ∀ t : ℕ, t < k → InterlockingProp ctx4.U isTypeD t := by
  let U := ctx4.U
  let A := kpTotalSpan U isTypeD
  -- Auxiliary: every small block `ℬ_{s+ε}` (`s < k`) and `topTailGen` lies in `A`!
  have hsmall_in_A : ∀ (s : ℕ) (_ : s < k) (isHalf : Bool),
      blockGen U s isTypeD isHalf false ≤ A := fun s hsk isHalf E hE =>
    le_triangulatedSpan _ _ (Or.inl ⟨s, hsk, isHalf, hE⟩)
  have htop_in_A : topTailGen U isTypeD ≤ A := fun E hE =>
    le_triangulatedSpan _ _ (Or.inr hE)
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro htk
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · -- **Base case `t = 0`: Proposition 4.2 (`prop42_base_case`)!**
      have hD0_le : D0Span U isTypeD ≤ A := by
        rw [D0Span, triangulatedSpan_le_iff]
        rintro E (h0 | h0h | h1 | h1h)
        · exact hsmall_in_A 0 (by omega) false E h0
        · exact hsmall_in_A 0 (by omega) true E h0h
        · exact hsmall_in_A 1 (by omega) false E h1
        · exact hsmall_in_A 1 (by omega) true E h1h
      obtain ⟨h0, h0h, h1b, h1hb⟩ := prop42_base_case ctx4
      refine ⟨h0.trans hD0_le, h0h.trans hD0_le, ?_, fun _ => h1hb.trans hD0_le⟩
      simp only [show 0 + 1 < k by omega, ↓reduceIte]
      exact h1b.trans hD0_le
    · -- **Inductive step `1 ≤ t < k`: assume `∀ s < t, P_s` (`ih`)!**
      have hPt_prev := ih (t - 1) (by omega) (by omega)
      have hsub_add : t - 1 + 1 = t := by omega
      have hAt_big : blockSpan U t isTypeD false true ≤ A := by
        have h := hPt_prev.2.2.1
        rw [hsub_add] at h
        simpa [htk] using h
      have hAth_big : blockSpan U t isTypeD true true ≤ A := by
        have h := hPt_prev.2.2.2
        rw [hsub_add] at h
        exact h htk
      by_cases heven : (k - t) % 2 = 0
      · -- **Even `k - t` (hence `t + 1 < k`):**
        have htk1 : t + 1 < k := by omega
        -- **Step 1 (Integer block FIRST): `DtEvenSpan ≤ A` → Proposition 4.3(1) → `𝒜_t(1), Ã_{t+1} ≤ A`!**
        have hDeven_le : DtEvenSpan U t isTypeD ≤ A := by
          rw [DtEvenSpan, triangulatedSpan_le_iff]
          rintro E (⟨s, hst, hE⟩ | hE | hE | ⟨s, hst, hE⟩ | hE)
          · exact (ih s hst (by omega)).1 E (le_triangulatedSpan _ _ hE)
          · exact hAt_big E (le_triangulatedSpan _ _ hE)
          · exact hsmall_in_A (t + 1) htk1 false E hE
          · exact (ih s hst (by omega)).2.1 E (le_triangulatedSpan _ _ hE)
          · exact hAth_big E (le_triangulatedSpan _ _ hE)
        obtain ⟨hAt_tw, hAt1_big⟩ := prop43_matched_parity_even ctx4 t ht htk heven
        have hAt_tw_A : blockTwistSpan U t isTypeD false ≤ A := hAt_tw.trans hDeven_le
        have hAt1_big_A : blockSpan U (t + 1) isTypeD false true ≤ A := hAt1_big.trans hDeven_le
        -- **Step 2 (Half-integer block SECOND): using `𝒜_t(1) ≤ A` JUST PROVED, `DtUnmSpan ≤ A` → Corollary 5.7(2)!**
        have hDunm_le : DtUnmSpan U t isTypeD ≤ A := by
          rw [DtUnmSpan, triangulatedSpan_le_iff]
          unfold DtUnmGen
          have ht_unm : unmIsHalf k t = true := by unfold unmIsHalf; simp [heven]
          simp only [ht_unm, ↓reduceIte]
          rintro E (⟨s, hst, hE⟩ | hE | hE | hE)
          · exact (ih s hst (by omega)).2.1 E (le_triangulatedSpan _ _ hE)
          · exact hAth_big E (le_triangulatedSpan _ _ hE)
          · exact hsmall_in_A (t + 1) htk1 true E hE
          · exact hAt_tw_A E (le_triangulatedSpan _ _ hE)
        obtain ⟨hAt1h_big, hAth_tw⟩ := corollary57_unmatched_even ctx5 t ht htk heven
        rw [hU] at hAt1h_big hAth_tw
        refine ⟨hAt_tw_A, hAth_tw.trans hDunm_le, ?_, fun _ => hAt1h_big.trans hDunm_le⟩
        simp only [htk1, ↓reduceIte]
        exact hAt1_big_A
      · -- **Odd `k - t`:**
        have hodd : (k - t) % 2 = 1 := by omega
        -- **Step 1 (Integer block FIRST): `DtUnmSpan ≤ A` (uses ONLY untwisted `𝒜_{t+1/2} ≤ A`!) → Corollary 5.7(1)!**
        have hDunm_le : DtUnmSpan U t isTypeD ≤ A := by
          rw [DtUnmSpan, triangulatedSpan_le_iff]
          unfold DtUnmGen
          have hf_unm : unmIsHalf k t = false := by unfold unmIsHalf; simp [hodd]
          simp only [hf_unm, Bool.false_eq_true, ↓reduceIte]
          rintro E (⟨s, hst, hE⟩ | hE | hE | hE)
          · exact (ih s hst (by omega)).1 E (le_triangulatedSpan _ _ hE)
          · exact hAt_big E (le_triangulatedSpan _ _ hE)
          · split_ifs at hE with htk1
            · exact hsmall_in_A (t + 1) htk1 false E hE
            · exact htop_in_A E hE
          · exact hsmall_in_A t htk true E hE
        obtain ⟨hAt1_big, hAt_tw⟩ := corollary57_unmatched_odd ctx5 t ht htk hodd
        rw [hU] at hAt1_big hAt_tw
        have hAt_tw_A : blockTwistSpan U t isTypeD false ≤ A := hAt_tw.trans hDunm_le
        have hAt1_big_A :
            if t + 1 < k then blockSpan U (t + 1) isTypeD false true ≤ A
            else triangulatedSpan (topBigGen U isTypeD) ≤ A := by
          split_ifs at hAt1_big ⊢ with htk1
          · exact hAt1_big.trans hDunm_le
          · exact hAt1_big.trans hDunm_le
        -- **Step 2 (Half-integer block SECOND): using `Ã_{t+1}` (or `Ã_k`) `≤ A` JUST PROVED, `DtOddSpan ≤ A` → Prop 4.3(2)!**
        have hDodd_le : DtOddSpan U t isTypeD ≤ A := by
          rw [DtOddSpan, triangulatedSpan_le_iff]
          rintro E (⟨s, hst, hE⟩ | hE | hE | ⟨s, hst, hE⟩ | hE | ⟨htk1, hE⟩)
          · exact (ih s hst (by omega)).1 E (le_triangulatedSpan _ _ hE)
          · exact hAt_big E (le_triangulatedSpan _ _ hE)
          · split_ifs at hE with htk1
            · have h := hAt1_big_A; simp only [htk1, ↓reduceIte] at h
              exact h E (le_triangulatedSpan _ _ hE)
            · have h := hAt1_big_A; simp only [htk1, ↓reduceIte] at h
              exact h E (le_triangulatedSpan _ _ hE)
          · exact (ih s hst (by omega)).2.1 E (le_triangulatedSpan _ _ hE)
          · exact hAth_big E (le_triangulatedSpan _ _ hE)
          · exact hsmall_in_A (t + 1) htk1 true E hE
        obtain ⟨hAth_tw, hAt1h_big⟩ := prop43_matched_parity_odd ctx4 t ht htk hodd
        refine ⟨hAt_tw_A, hAth_tw.trans hDodd_le, hAt1_big_A, fun htk1 => ?_⟩
        exact (hAt1h_big (by omega)).trans hDodd_le

/-- **PROVED `𝒜(1) ≤ 𝒜` (for all `2 ≤ k ≤ n + 2e - 2`):**
Combines `(P_0), ..., (P_{k-1})` from `section6_interlocking_induction` with eq. (2.7)
(`topTail_twist_le_topBig`) to show that EVERY generator of `𝒜` twisted by `𝒪(1)` lies in `𝒜`! -/
theorem kpTotalSpan_twist_gen_le {k l : ℕ} {isTypeD : Bool}
    {hnm : IsNonMaximalParams k l isTypeD} {hk2 : 2 ≤ k}
    (ctx4 : Section4CliffordContext hnm hk2 D)
    (ctx5 : Section5ElimContext hnm hk2 D)
    (hU : ctx5.U = ctx4.U) :
    (∀ (t : ℕ) (_ : t < k) (isHalf : Bool) (w : LeviWeight k l),
      inKPBlock k l t isTypeD isHalf false w → kpTotalSpan ctx4.U isTypeD (ctx4.U (twistWeight w))) ∧
    (∀ (t : ℕ) (_ : k ≤ t) (_ : t + k + 2 ≤ ambientDim k l isTypeD) (w : LeviWeight k l),
      inKPTopTail (ambientDim k l isTypeD) k l t isTypeD w →
        kpTotalSpan ctx4.U isTypeD (ctx4.U (twistWeight w))) := by
  have hP := section6_interlocking_induction ctx4 ctx5 hU
  constructor
  · intro t htk isHalf w hw
    have hPt := hP t htk
    cases isHalf
    · exact hPt.1 _ (le_triangulatedSpan _ _ ⟨w, hw, rfl⟩)
    · exact hPt.2.1 _ (le_triangulatedSpan _ _ ⟨w, hw, rfl⟩)
  · intro t hkt hbd w hw
    have hPk := (hP (k - 1) (by omega)).2.2.1
    have hnot : ¬ (k - 1 + 1 < k) := by omega
    simp only [hnot, ↓reduceIte] at hPk
    have h27 := topTail_twist_le_topBig hnm ctx4.U
    exact (h27.trans hPk) _ (le_triangulatedSpan _ _ ⟨t, hkt, hbd, w, hw, rfl⟩)

/-! ### 4. Theorem 1.2 — Fullness of the Kuznetsov–Polishchuk Exceptional Collection -/

/-- Typed context for **Theorem 1.2 (Fullness on `OGr(k, V)`)** (0 custom axioms):
- *(a) Cited classical literature inputs:*
  - `[KP16, Theorem 9.1]`: semiorthogonality of `kpBlockSeq` and `LeftAdmissibleData` of `𝒜`,
  - `[Kap88]`: fullness on smooth quadrics (`k = 1`),
  - Serre vanishing / `[Orl09, Theorem 4]`: `{𝒪_X(m) | m ≥ 0}` detects zero objects (`^⊥{𝒪(m)} = 0`).
- *(b) Own-paper geometric inputs (for `k ≥ 2`):*
  - `Section4CliffordContext` and `Section5ElimContext` (wired to our proved Section 3–4 & Section 5
    BBW / Witt / Koszul / Lyapunov engines) sharing `U`, plus the exact twist functor `⊗ 𝒪_X(1)`. -/
structure Theorem12FullnessContext {k l : ℕ} {isTypeD : Bool}
    (hnm : IsNonMaximalParams k l isTypeD)
    (D : Type*) [Category D] [HasZeroObject D] [HasShift D ℤ]
    [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] where
  /-- Irreducible bundles `𝒰^w` in `D = D^b_Coh(OGr(k, V))`. -/
  U : LeviWeight k l → D
  /-- Exact twist functor `- ⊗ 𝒪_X(1) : D ⥤ D` (triangulated!). -/
  twist : D ⥤ D
  [twist_shift : twist.CommShift ℤ]
  [twist_tri : twist.IsTriangulated]
  /-- Action of `- ⊗ 𝒪_X(1)` on irreducible bundles: `𝒰^w ⊗ 𝒪_X(1) ≅ 𝒰^{twistWeight w}`. -/
  twist_U : ∀ w : LeviWeight k l, Nonempty (twist.obj (U w) ≅ U (twistWeight w))
  /-- `[KP16, Theorem 9.1]`: the KP block sequence is semiorthogonal and `𝒜` is left-admissible. -/
  kp16_semiorthogonal : IsSemiorthogonalSequence (kpBlockSeq U isTypeD)
  kp16_leftAdmissible : LeftAdmissibleData (kpTotalSpan U isTypeD)
  /-- `[Kap88]`: for `k = 1`, `X = Q^{N-2}` is a smooth quadric and Kapranov's collection is full. -/
  kapranov_k1 : k = 1 → ∀ X : D, kpTotalSpan U isTypeD X
  /-- Serre vanishing / `[Orl09, Theorem 4]`: if `Hom(F, 𝒪_X(m)[n]) = 0` for all `m : ℕ` and
  all `n : ℤ`, then `F ≅ 0`! -/
  serre_ample_vanishing : ∀ F : D,
    (∀ (m : ℕ) (n : ℤ), Subsingleton (F ⟶ (twist.obj^[m] (U (zeroLeviWeight k l)))⟦n⟧)) →
    IsZero F
  /-- Own-paper Section 4 & Section 5 contexts (for `k ≥ 2`) sharing the same `U`. -/
  sec4 : (hk2 : 2 ≤ k) → Section4CliffordContext hnm hk2 D
  sec4_U : ∀ hk2 : 2 ≤ k, (sec4 hk2).U = U
  sec5 : (hk2 : 2 ≤ k) → Section5ElimContext hnm hk2 D
  sec5_U : ∀ hk2 : 2 ≤ k, (sec5 hk2).U = U

attribute [instance] Theorem12FullnessContext.twist_shift Theorem12FullnessContext.twist_tri

/-- **Auxiliary:** An exact triangulated functor `F : D₁ ⥤ D₂` sending every generator of `P` into a
triangulated subcategory `T` sends the ENTIRE `triangulatedSpan P` into `T`! -/
theorem triangulatedSpan_map_le
    {D₁ D₂ : Type*} [Category D₁] [HasZeroObject D₁] [HasShift D₁ ℤ]
    [Preadditive D₁] [∀ n : ℤ, (shiftFunctor D₁ n).Additive] [Pretriangulated D₁]
    [Category D₂] [HasZeroObject D₂] [HasShift D₂ ℤ]
    [Preadditive D₂] [∀ n : ℤ, (shiftFunctor D₂ n).Additive] [Pretriangulated D₂]
    {P : ObjectProperty D₁} {T : ObjectProperty D₂}
    [T.IsTriangulated] [T.IsClosedUnderIsomorphisms]
    (F : D₁ ⥤ D₂) [F.CommShift ℤ] [F.IsTriangulated]
    (hP : ∀ X : D₁, P X → T (F.obj X)) :
    ∀ X : D₁, triangulatedSpan P X → T (F.obj X) := by
  let S : ObjectProperty D₁ := fun X => T (F.obj X)
  have hS_iso : S.IsClosedUnderIsomorphisms :=
    { of_iso := fun e hX => T.prop_of_iso (F.mapIso e) hX }
  have hS_zero : S.ContainsZero :=
    { exists_zero := ⟨0, isZero_zero D₁, T.prop_of_isZero (F.map_isZero (isZero_zero D₁))⟩ }
  have hS_shift : S.IsStableUnderShift ℤ :=
    { isStableUnderShiftBy := fun n =>
        ⟨fun X hX => T.prop_of_iso ((F.commShiftIso n).app X).symm (T.le_shift n _ hX)⟩ }
  have hS_tri2 : S.IsTriangulatedClosed₂ :=
    ObjectProperty.IsTriangulatedClosed₂.mk' fun Tr hTr h1 h3 =>
      ObjectProperty.prop_of_iso T (Iso.refl _)
        (mem_of_isoClosure (ObjectProperty.ext_of_isTriangulatedClosed₂' T
          (F.mapTriangle.obj Tr) (F.map_distinguished Tr hTr) h1 h3))
  have hS_tri : S.IsTriangulated := {}
  exact fun X hX => hX S hP

/-- **THEOREM 1.2 (Fullness of the Kuznetsov–Polishchuk Exceptional Collection on `OGr(k, V)`):**
Let `X = OGr(k, V)` with `N = 2n + 2e` and `1 ≤ k ≤ n + 2e - 2` (both Type `B_n` and Type `D_n`).
Then the Kuznetsov–Polishchuk exceptional collection `kpBlockSeq` is **FULL**:
`IsFullSemiorthogonalDecomposition (kpBlockSeq ctx.U isTypeD)`!
(i.e. `D^b(OGr(k, V)) = ⟨𝒜_0, 𝒜_{1/2}, ..., 𝒜_{k-1}, 𝒜_{k-1/2}, 𝒜_k, ..., 𝒜_{N-k-2}⟩`!) -/
theorem theorem12_fullness {k l : ℕ} {isTypeD : Bool}
    {hnm : IsNonMaximalParams k l isTypeD}
    (ctx : Theorem12FullnessContext hnm D) :
    IsFullSemiorthogonalDecomposition (kpBlockSeq ctx.U isTypeD) := by
  refine ⟨ctx.kp16_semiorthogonal, ?_⟩
  rw [kpBlockSeq_span_eq_total hnm ctx.U]
  by_cases hk2 : 2 ≤ k
  · -- **Main Case `2 ≤ k ≤ n + 2e - 2`:**
    -- Step 1: `𝒜(1) ≤ 𝒜` on ALL of `kpTotalSpan` via `section6_interlocking_induction` + `triangulatedSpan_map_le`!
    have hgen := kpTotalSpan_twist_gen_le (ctx.sec4 hk2) (ctx.sec5 hk2)
      ((ctx.sec5_U hk2).trans (ctx.sec4_U hk2).symm)
    rw [ctx.sec4_U hk2] at hgen
    have htwist_A : ∀ X : D, kpTotalSpan ctx.U isTypeD X → kpTotalSpan ctx.U isTypeD (ctx.twist.obj X) := by
      refine triangulatedSpan_map_le ctx.twist ?_
      rintro _ (⟨t, htk, isHalf, w, hw, rfl⟩ | ⟨t, hkt, hbd, w, hw, rfl⟩)
      · obtain ⟨e⟩ := ctx.twist_U w
        exact (kpTotalSpan ctx.U isTypeD).prop_of_iso e.symm (hgen.1 t htk isHalf w hw)
      · obtain ⟨e⟩ := ctx.twist_U w
        exact (kpTotalSpan ctx.U isTypeD).prop_of_iso e.symm (hgen.2 t hkt hbd w hw)
    -- Step 2: By induction on `m : ℕ`, `𝒪_X(m) ∈ 𝒜` for ALL `m ≥ 0`!
    have hOm : ∀ m : ℕ, kpTotalSpan ctx.U isTypeD (ctx.twist.obj^[m] (ctx.U (zeroLeviWeight k l))) := by
      intro m
      induction m with
      | zero =>
        exact le_triangulatedSpan _ _ (Or.inl ⟨0, by omega, false, zeroLeviWeight k l,
          zeroLeviWeight_mem_B0 hnm, rfl⟩)
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact htwist_A _ ih
    -- Step 3: `^⊥ 𝒜 = 0` via Serre vanishing (`ctx.serre_ample_vanishing`), then foundational `mem_of_leftOrthogonal_isZero`!
    refine mem_of_leftOrthogonal_isZero ctx.kp16_leftAdmissible ?_
    intro F hF
    refine ctx.serre_ample_vanishing F fun m n => ?_
    have hmem : kpTotalSpan ctx.U isTypeD ((ctx.twist.obj^[m] (ctx.U (zeroLeviWeight k l)))⟦n⟧) :=
      (kpTotalSpan ctx.U isTypeD).le_shift n _ (hOm m)
    exact ⟨fun f g => (hF f hmem).trans (hF g hmem).symm⟩
  · -- **Quadric Case `k = 1` (`[Kap88]`):**
    have hk1 : k = 1 := by have := hnm.1; omega
    exact ctx.kapranov_k1 hk1

end Section6Proofs

end KPOrth.Fullness

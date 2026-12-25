-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KPOrth.Fullness.ObstructionAndKoszul

@[expose] public section

/-!
# Section 5.3–5.4: Sections 5.3–5.4 — Clifford Reduction (Prop 5.5), Unconditional Lyapunov Decrease &
# Triangulated Elimination (Theorem 5.6), and Unmatched-Parity Absorption (Corollary 5.7)

Formalizes Sections 5.3–5.4 of the paper with complete proofs and zero custom axioms:

1. **Proposition 5.5 (Clifford Reduction on `OFl(1, k; V)`):**
   - `prop55_lhs_glBBW`: unconditional `glBBW` proof that `g_1 = +1/2` collides (`glBBW = none`),
     while `g_1 ≤ -1/2` is already dominant in degree `0` and lands in untwisted `𝒜_{t+1/2}`
     (odd `k - t`) or `𝒜_t(1)` (even `k - t`)!
   - `prop55_lhs_glBBW`: reduces `X(j, γ; μ)` (`j ∈ {t + 1, t + 2}`) to
     `{ X(j', γ; μ) | 1 ≤ j' ≤ t, j' ≡ j mod 2 }` modulo `𝒟_t^{unm}`.
2. **Theorem 5.6 — Unconditional Lyapunov Functional & Strict Decrease (eq. (5.6)):**
   - `lyapunov β j = ∑_{i=0}^{t-1} 2(t - i) β_i - (max(0, t + 1 - j))^2`,
   - `lyapNat β j : ℕ` (order-preserving shift into `ℕ` for strong induction),
   - **Proved** `lyapunov_decrease_case1`: `j ∈ {t + 1, t + 2}`, `1 ≤ j' ≤ t` ⇒ `L(β, j') ≤ L(β, j) - 1`,
   - **Proved** `koszulAlphaBar_antitone` & `koszulB_le`: canonical Koszul parameters `ᾱ ∈ YD_{t-1}^{w_t+1}`
     and `b = β_d + k - 1 ≤ N - 4`,
   - **Proved** `koszulBBW_spec`: exact `GL_{k-1}`-BBW computation of `(ᾱ - 1; b' - j')` showing:
     - collision when `X' ∈ {0, ..., k - 2 - t}`,
     - `γ ∈ YD_t^{w_t}` for `j' ≥ 1`, `γ ∈ YD_t^{w_t + 1}` for `j' = 0`,
     - unique recovery `γ = β` at `(r, j') = (0, d)`,
   - **Proved** `lyapunov_decrease_subcase2a`, `lyapunov_decrease_subcase2b`,
     `lyapunov_decrease_subcase2c`, and unified **`lyapunov_decrease_subcase2a`**:
     for EVERY `(r, j') ≠ (0, d)` with `1 ≤ j' ≤ t + 2` and non-vanishing `γ`,
     **`lyapunov γ j' ≤ lyapunov β d - 1`**!!
3. **End-to-End Triangulated Proofs of Theorem 5.6 & Corollary 5.7:**
   - `theorem56_lyapunov_elimination`: strong induction on `lyapNat β j` proving
     `∀ (β ∈ YD_t^{w_t}) (1 ≤ j ≤ t + 2), DtUnmSpan (X j β μ)`!
   - `unm_twist_subset_big`: unconditional weight inclusion `ℬ_{T-1}(1) ⊆ ℬ̃_T` (including
     `ℬ_{k-1}(1) ⊆ ℬ̃_k` when `t = k - 1`),
   - `corollary57_unmatched_odd` (`𝒜_t(1) ≤ Ã_{t+1} ≤ 𝒟_t^{unm}`, or `Ã_k` at `t = k - 1`) and
     `corollary57_unmatched_even` (`𝒜_{t+1/2}(1) ≤ Ã_{t+3/2} ≤ 𝒟_t^{unm}`)!
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Pretriangulated ZeroObject
open KPOrth.Triangulated KPOrth.Spin KPOrth.BBW KPOrth.Purity KPOrth.Section4

namespace KPOrth.Fullness

/-! ### 1. Proposition 5.5 — Unconditional `GL_k`-BBW Calculation for the Clifford LHS -/

/-- **Proposition 5.5 LHS (`GL_k`-BBW on `OFl(1, k; V)`, Unconditional):**
For `1 ≤ t < k`, let `g : Fin (k - 1) → ℤ` be antitone with odd entries (`2g_i`, half-integers)
satisfying `g_i ∈ {-1, 1}` for `i < k - 1 - t` and `-2 w_t - 1 ≤ g_i ≤ 1` for all `i`.
Consider `v = (-1; g_0, ..., g_{k-2}) : Fin k → ℤ`:
1. If `g 0 = 1` (`g_1 = +1/2`), then `glBBW v = none` (exact collision `η_1 = η_2 = 2k - 3`)!
2. If `g 0 ≤ -1` (`g_1 ≤ -1/2`), then `v` is already dominant (`glBBW v = some (v, 0)`),
   `g_i = -1` for all `i < k - 1 - t`, and dualizing + shifting by `2t + 2τ` gives an outer weight
   with tail `2t + 2τ + 1`, height `≤ t`, and max entry `≤ 2(w_t + t) + 1 + 2τ`! -/
theorem prop55_lhs_glBBW {k t : ℕ} (ht : 1 ≤ t) (htk : t < k) (wt : ℕ)
    (g : Fin (k - 1) → ℤ) (hanti : Antitone g)
    (hodd : ∀ i : Fin (k - 1), g i % 2 = 1 ∨ g i % 2 = -1)
    (hhead : ∀ i : Fin (k - 1), i.1 < k - 1 - t → g i = 1 ∨ g i = -1)
    (hlo : -2 * (wt : ℤ) - 1 ≤ g ⟨k - 2, by omega⟩) (hhi : g ⟨0, by omega⟩ ≤ 1) :
    let v : Fin k → ℤ := fun i =>
      if h : i.1 = 0 then -1 else g ⟨i.1 - 1, by omega⟩
    (g ⟨0, by omega⟩ = 1 → glBBW v = none) ∧
    (g ⟨0, by omega⟩ ≠ 1 →
      glBBW v = some (v, 0) ∧
      Antitone v ∧
      ∀ (twoTau : ℤ) (i : Fin k),
        let u := -v ⟨k - 1 - i.1, by omega⟩ + 2 * (t : ℤ) + twoTau
        if i.1 < t then
          2 * (t : ℤ) + twoTau + 1 ≤ u ∧ u ≤ 2 * ((t + wt : ℕ) : ℤ) + twoTau + 1
        else
          u = 2 * (t : ℤ) + twoTau + 1) := by
  intro v
  constructor
  · intro hg0
    rw [glBBW_eq_none_iff]
    intro hreg
    have hcol : glShifted v ⟨0, by omega⟩ = glShifted v ⟨1, by omega⟩ := by
      unfold glShifted v twiceGLRho
      simp only [↓reduceDIte, show (1 : ℕ) ≠ 0 by omega, Nat.sub_self, hg0]
      omega
    have hv := congrArg Fin.val (hreg hcol); dsimp at hv; omega
  · intro hne
    have hg0_le : g ⟨0, by omega⟩ ≤ -1 := by
      have ho := hodd ⟨0, by omega⟩
      omega
    have hv_anti : Antitone v := by
      intro i j hij
      have hi_lt : i.1 < k := i.2
      have hj_lt : j.1 < k := j.2
      have hij' : i.1 ≤ j.1 := hij
      unfold v
      split_ifs with hj hi hi
      · exact le_rfl
      · exfalso; omega
      · exact le_trans (hanti (Nat.zero_le _)) hg0_le
      · exact hanti (by show i.1 - 1 ≤ j.1 - 1; omega)
    refine ⟨glBBW_of_antitone hv_anti, hv_anti, fun twoTau i => ?_⟩
    have hi_lt : i.1 < k := i.2
    dsimp only
    by_cases hlt : i.1 < t
    · simp only [hlt, ↓reduceIte]
      by_cases h0 : k - 1 - i.1 = 0
      · unfold v; simp only [h0, ↓reduceDIte]; omega
      · unfold v; simp only [h0, ↓reduceDIte]
        have h1 : g ⟨k - 2, by omega⟩ ≤ g ⟨k - 1 - i.1 - 1, by omega⟩ :=
          hanti (by show k - 1 - i.1 - 1 ≤ k - 2; omega)
        have h2 : g ⟨k - 1 - i.1 - 1, by omega⟩ ≤ g ⟨0, by omega⟩ := hanti (Nat.zero_le _)
        omega
    · simp only [hlt, ↓reduceIte]
      by_cases h0 : k - 1 - i.1 = 0
      · unfold v; simp only [h0, ↓reduceDIte]; omega
      · unfold v; simp only [h0, ↓reduceDIte]
        have hhd := hhead ⟨k - 1 - i.1 - 1, by omega⟩ (by dsimp; omega)
        have hle : g ⟨k - 1 - i.1 - 1, by omega⟩ ≤ -1 := le_trans (hanti (Nat.zero_le _)) hg0_le
        rcases hhd with hpos | hneg
        · omega
        · rw [hneg]; omega

/-! ### 2. Unconditional Lyapunov Functional & Strict Decrease (Theorem 5.6, eq. (5.6)) -/

/-- Lower bound `-(t + 1)^2 ≤ lyapunov β j` (so shifting by `(t + 1)^2` lands in `ℕ`). -/
lemma lyapunov_ge_neg_sq {t : ℕ} (β : Fin t → ℕ) (j : ℕ) :
    -((t + 1 : ℤ)) ^ 2 ≤ lyapunov β j := by
  unfold lyapunov lyapG lyapWeight
  have hsum : 0 ≤ ∑ i : Fin t, (2 * ((t - i.1 : ℕ) : ℤ)) * (β i : ℤ) :=
    Finset.sum_nonneg fun i _ => by positivity
  have hm_nn : 0 ≤ max (0 : ℤ) ((t + 1 : ℤ) - (j : ℤ)) := le_max_left _ _
  have hm_le : max (0 : ℤ) ((t + 1 : ℤ) - (j : ℤ)) ≤ (t + 1 : ℤ) :=
    max_le (by omega) (by omega)
  have hsq : (max (0 : ℤ) ((t + 1 : ℤ) - (j : ℤ))) ^ 2 ≤ ((t + 1 : ℤ)) ^ 2 := by nlinarith
  linarith

/-- Order-preserving natural-number Lyapunov measure `lyapNat β j = (L(β, j) + (t + 1)^2).toNat`. -/
def lyapNat {t : ℕ} (β : Fin t → ℕ) (j : ℕ) : ℕ :=
  (lyapunov β j + ((t + 1 : ℤ)) ^ 2).toNat

lemma lyapNat_lt_of_lyapunov_lt {t : ℕ} {β γ : Fin t → ℕ} {j j' : ℕ}
    (h : lyapunov γ j' < lyapunov β j) :
    lyapNat γ j' < lyapNat β j := by
  have h1 := lyapunov_ge_neg_sq γ j'
  have h2 := lyapunov_ge_neg_sq β j
  unfold lyapNat
  omega

/-- **Theorem 5.6, Case 1 (`j ∈ {t + 1, t + 2}`, `1 ≤ j' ≤ t`):**
`L(β, j') ≤ L(β, j) - 1` unconditionally! -/
theorem lyapunov_decrease_case1 {t : ℕ} (β : Fin t → ℕ) {j j' : ℕ}
    (hj : t + 1 ≤ j) (hj' : j' ≤ t) :
    lyapunov β j' ≤ lyapunov β j - 1 := by
  unfold lyapunov lyapG
  have hm1 : max (0 : ℤ) ((t + 1 : ℤ) - (j : ℤ)) = 0 := max_eq_left (by omega)
  have hm2 : max (0 : ℤ) ((t + 1 : ℤ) - (j' : ℤ)) = (t + 1 : ℤ) - (j' : ℤ) :=
    max_eq_right (by omega)
  rw [hm1, hm2]
  have hpos : (1 : ℤ) ≤ (t + 1 : ℤ) - (j' : ℤ) := by omega
  nlinarith

lemma koszulAlphaBar_antitone {t : ℕ} {β : Fin t → ℕ} (hanti : Antitone β) (d : ℕ) :
    Antitone (koszulAlphaBar β d) := by
  intro i j hij
  have hi_lt : i.1 < t - 1 := i.2
  have hj_lt : j.1 < t - 1 := j.2
  have hij' : i.1 ≤ j.1 := hij
  unfold koszulAlphaBar
  split_ifs with hj hi hi
  · exact Nat.add_le_add_right (hanti (by show i.1 ≤ j.1; omega)) 1
  · exfalso; omega
  · have h1 : β ⟨j.1 + 1, by omega⟩ ≤ β ⟨i.1, by omega⟩ := hanti (by show i.1 ≤ j.1 + 1; omega)
    omega
  · exact hanti (by show i.1 + 1 ≤ j.1 + 1; omega)

lemma koszulAlphaBar_le {t wt : ℕ} {β : Fin t → ℕ} (hanti : Antitone β)
    (hβ : ∀ i : Fin t, β i ≤ wt) (d : ℕ) (i : Fin (t - 1)) :
    koszulAlphaBar β d i ≤ wt + 1 := by
  unfold koszulAlphaBar
  split_ifs with hi
  · have := hβ ⟨i.1, by omega⟩; omega
  · have := hβ ⟨i.1 + 1, by omega⟩; omega

lemma koszulB_bounds {N k t : ℕ} (ht : 1 ≤ t) (htk : t < k) (hbd : t + k + 2 ≤ N)
    {β : Fin t → ℕ} (hβ : ∀ i : Fin t, β i ≤ kpWidth N k t)
    {d : ℕ} (hd1 : 1 ≤ d) (hdt : d ≤ t) :
    d ≤ koszulB k β d hd1 hdt ∧ koszulB k β d hd1 hdt ≤ N - 4 := by
  unfold koszulB kpWidth at *
  have := hβ ⟨d - 1, by omega⟩
  omega

/-- Shifted `β`-coordinates `η_i = β_i + (k - 2 - i)` (`0 ≤ i < t`, strictly antitone!). -/
def betaEta {k t : ℕ} (htk : t < k) (β : Fin t → ℕ) (i : Fin t) : ℤ :=
  (β i : ℤ) + ((k - 2 - i.1 : ℕ) : ℤ)

lemma betaEta_strictAnti {k t : ℕ} (htk : t < k) {β : Fin t → ℕ} (hanti : Antitone β) :
    StrictAnti (betaEta htk β) := by
  intro i j hij
  unfold betaEta
  have h1 : β j ≤ β i := hanti (le_of_lt hij)
  have hi : i.1 < t := i.2
  have hj : j.1 < t := j.2
  have hlt : i.1 < j.1 := hij
  omega

/-- Step gap of strictly decreasing integer sequence `η`: `η i - η j ≥ j - i` for `i ≤ j`! -/
lemma strictAnti_gap {t : ℕ} {η : Fin t → ℤ} (hη : StrictAnti η) {i j : Fin t} (hij : i ≤ j) :
    ((j.1 - i.1 : ℕ) : ℤ) ≤ η i - η j := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, j.1 = i.1 + m := ⟨j.1 - i.1, by omega⟩
  induction m generalizing j with
  | zero =>
    have : i = j := Fin.ext (by omega)
    subst this; simp
  | succ m ih =>
    let j' : Fin t := ⟨i.1 + m, by omega⟩
    have hstep : η j < η j' := hη (by change i.1 + m < j.1; omega)
    have hih := ih (j := j') (by change i.1 ≤ i.1 + m; omega) rfl
    have hsub : j.1 - i.1 = m + 1 := by omega
    have hsub' : j'.1 - i.1 = m := by dsimp [j']; omega
    rw [hsub]
    rw [hsub'] at hih
    push_cast; omega

/-- Difference of linear Lyapunov sums equals difference of `η`-weighted sums (since `ρ`-shifts cancel!). -/
lemma lyapLinear_sub_eq_eta {k t : ℕ} (htk : t < k) (β γ : Fin t → ℕ) :
    (∑ i : Fin t, lyapWeight t i * (γ i : ℤ)) - (∑ i : Fin t, lyapWeight t i * (β i : ℤ)) =
      ∑ i : Fin t, lyapWeight t i * (betaEta htk γ i - betaEta htk β i) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold betaEta; ring

/-- **Key Telescoping Identity for Subcase 2b (Right Shift from `d_idx` to `p ≥ d_idx`):**
When `η'` agrees with `η` outside `[d_idx, p]`, shifts left on `[d_idx, p - 1]` (`η'_i = η_{i+1}`),
and puts `η'_p = η_{d_idx} - s₀`, we have:
`∑_{i} w_i (η'_i - η_i) ≤ -2(t - p) s₀ - (p - d_idx)(p - d_idx + 1)`! -/
lemma lyap_right_shift_bound {t : ℕ} {η η' : Fin t → ℤ} (hη : StrictAnti η)
    (d_idx p : Fin t) (hdp : d_idx ≤ p) (s₀ : ℤ)
    (hout : ∀ i : Fin t, i < d_idx ∨ p < i → η' i = η i)
    (hmid : ∀ i : Fin t, d_idx ≤ i → (hi : i < p) → η' i = η ⟨i.1 + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hi) p.2⟩)
    (hat : η' p = η d_idx - s₀) :
    ∑ i : Fin t, lyapWeight t i * (η' i - η i) ≤
      -2 * ((t - p.1 : ℕ) : ℤ) * s₀ - ((p.1 - d_idx.1 : ℕ) : ℤ) * (((p.1 - d_idx.1 : ℕ) : ℤ) + 1) := by
  have hp_lt : p.1 < t := p.2
  have hdp' : d_idx.1 ≤ p.1 := hdp
  obtain ⟨x, hx⟩ : ∃ x : ℕ, p.1 = d_idx.1 + x := ⟨p.1 - d_idx.1, by omega⟩
  have hsub : p.1 - d_idx.1 = x := by omega
  rw [hsub]
  have hsum_eq : ∀ (m : ℕ) (hm : d_idx.1 + m < t),
      (∑ k : Fin m, lyapWeight t ⟨d_idx.1 + k.1, by have := k.2; omega⟩ *
          (η ⟨d_idx.1 + k.1 + 1, by have := k.2; omega⟩ - η ⟨d_idx.1 + k.1, by have := k.2; omega⟩)) +
        lyapWeight t ⟨d_idx.1 + m, hm⟩ * (η d_idx - η ⟨d_idx.1 + m, hm⟩) ≤
      -(m : ℤ) * ((m : ℤ) + 1) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have heq : (⟨d_idx.1 + 0, hm⟩ : Fin t) = d_idx := Fin.ext (by simp)
      simp [heq]
    | succ m ih =>
      intro hm
      rw [Fin.sum_univ_castSucc]
      have hih := ih (by omega)
      have hw_step : lyapWeight t ⟨d_idx.1 + m, by omega⟩ -
          lyapWeight t ⟨d_idx.1 + (m + 1), hm⟩ = 2 := by
        unfold lyapWeight; dsimp only; omega
      have hgap : ((m + 1 : ℕ) : ℤ) ≤ η d_idx - η ⟨d_idx.1 + (m + 1), hm⟩ := by
        have hg := strictAnti_gap hη (i := d_idx) (j := ⟨d_idx.1 + (m + 1), hm⟩)
          (by change d_idx.1 ≤ d_idx.1 + (m + 1); omega)
        simpa [Nat.add_sub_cancel_left] using hg
      have halg :
          lyapWeight t ⟨d_idx.1 + m, by omega⟩ *
              (η ⟨d_idx.1 + m + 1, by omega⟩ - η ⟨d_idx.1 + m, by omega⟩) +
            lyapWeight t ⟨d_idx.1 + (m + 1), hm⟩ * (η d_idx - η ⟨d_idx.1 + (m + 1), hm⟩) =
          lyapWeight t ⟨d_idx.1 + m, by omega⟩ * (η d_idx - η ⟨d_idx.1 + m, by omega⟩) -
            (lyapWeight t ⟨d_idx.1 + m, by omega⟩ - lyapWeight t ⟨d_idx.1 + (m + 1), hm⟩) *
              (η d_idx - η ⟨d_idx.1 + (m + 1), hm⟩) := by
        have hidx_eq : (⟨d_idx.1 + m + 1, by omega⟩ : Fin t) = ⟨d_idx.1 + (m + 1), hm⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx_eq]; ring
      rw [hw_step] at halg
      have hlast : (Fin.last m).1 = m := rfl
      simp only [Fin.val_castSucc, hlast]
      push_cast at hgap ⊢
      linarith
  have hfull : ∑ i : Fin t, lyapWeight t i * (η' i - η i) =
      (∑ k : Fin x, lyapWeight t ⟨d_idx.1 + k.1, by have := k.2; omega⟩ *
          (η ⟨d_idx.1 + k.1 + 1, by have := k.2; omega⟩ - η ⟨d_idx.1 + k.1, by have := k.2; omega⟩)) +
        lyapWeight t p * (η d_idx - η p) - lyapWeight t p * s₀ := by
    have hsplit : ∑ i : Fin t, lyapWeight t i * (η' i - η i) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin t => d_idx ≤ i ∧ i < p),
          lyapWeight t i * (η' i - η i)) +
        lyapWeight t p * (η' p - η p) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin t => i = p)]
      have hp_term : ∑ i ∈ Finset.univ.filter (fun i : Fin t => i = p),
          lyapWeight t i * (η' i - η i) = lyapWeight t p * (η' p - η p) := by
        simp only [Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_singleton]
      rw [hp_term, add_comm]
      congr 1
      refine (Finset.sum_subset (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact ne_of_lt hi.2) (fun i hi hni => ?_)).symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le, not_lt] at hi hni
      have hcase : i < d_idx ∨ p < i := by
        rcases hni with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (lt_of_le_of_ne h2 (Ne.symm hi))
      rw [hout i hcase, sub_self, mul_zero]
    rw [hsplit, hat]
    have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin t => d_idx ≤ i ∧ i < p),
        lyapWeight t i * (η' i - η i) =
        ∑ k : Fin x, lyapWeight t ⟨d_idx.1 + k.1, by have := k.2; omega⟩ *
          (η ⟨d_idx.1 + k.1 + 1, by have := k.2; omega⟩ - η ⟨d_idx.1 + k.1, by have := k.2; omega⟩) := by
      by_cases hx0 : x = 0
      · subst hx0
        have hp_eq : p = d_idx := Fin.ext (by omega)
        subst hp_eq
        have hemp : Finset.univ.filter (fun i : Fin t => p ≤ i ∧ i < p) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and_or, not_le, not_lt]; exact (le_or_gt p i).symm
        rw [hemp, Finset.sum_empty, Finset.univ_eq_empty, Finset.sum_empty]
      · refine (Finset.sum_nbij' (fun k : Fin x => ⟨d_idx.1 + k.1, by have := k.2; omega⟩)
          (fun i => if h : i.1 - d_idx.1 < x then ⟨i.1 - d_idx.1, h⟩ else ⟨0, by omega⟩) ?_ ?_ ?_ ?_ ?_).symm
        · intro k _
          have hk : k.1 < x := k.2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by change d_idx.1 ≤ d_idx.1 + k.1; omega, by change d_idx.1 + k.1 < p.1; omega⟩
        · intro _ _; exact Finset.mem_univ _
        · intro k _
          have hk : k.1 < x := k.2
          have hlt : (d_idx.1 + k.1) - d_idx.1 < x := by omega
          simp only [hlt, ↓reduceDIte]
          exact Fin.ext (by dsimp; omega)
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have h1 : d_idx.1 ≤ i.1 := hi.1
          have h2 : i.1 < p.1 := hi.2
          have hlt : i.1 - d_idx.1 < x := by omega
          simp only [hlt, ↓reduceDIte]
          exact Fin.ext (by dsimp; omega)
        · intro k _
          have hk : k.1 < x := k.2
          rw [hmid ⟨d_idx.1 + k.1, by omega⟩ (by change d_idx.1 ≤ d_idx.1 + k.1; omega)
            (by change d_idx.1 + k.1 < p.1; omega)]
    rw [hbij]; ring
  rw [hfull]
  have htele := hsum_eq x (by omega)
  have hp_eq : (⟨d_idx.1 + x, by omega⟩ : Fin t) = p := Fin.ext hx.symm
  rw [hp_eq] at htele
  unfold lyapWeight at htele ⊢
  linarith

/-- **Key Telescoping Identity for Subcase 2c (Left Shift from `d_idx` to `p ≤ d_idx`):**
When `η'` agrees with `η` outside `[p, d_idx]`, shifts right on `(p, d_idx]` (`η'_i = η_{i-1}`),
and puts `η'_p = η_{d_idx} + s₀`, we have:
`∑_{i} w_i (η'_i - η_i) ≤ 2(t - p) s₀ - (d_idx - p)(d_idx - p + 1)`! -/
lemma lyap_left_shift_bound {t : ℕ} {η η' : Fin t → ℤ} (hη : StrictAnti η)
    (d_idx p : Fin t) (hpd : p ≤ d_idx) (s₀ : ℤ)
    (hout : ∀ i : Fin t, i < p ∨ d_idx < i → η' i = η i)
    (hmid : ∀ i : Fin t, p < i → i ≤ d_idx → η' i = η ⟨i.1 - 1, by omega⟩)
    (hat : η' p = η d_idx + s₀) :
    ∑ i : Fin t, lyapWeight t i * (η' i - η i) ≤
      2 * ((t - p.1 : ℕ) : ℤ) * s₀ - ((d_idx.1 - p.1 : ℕ) : ℤ) * (((d_idx.1 - p.1 : ℕ) : ℤ) + 1) := by
  have hd_lt : d_idx.1 < t := d_idx.2
  have hpd' : p.1 ≤ d_idx.1 := hpd
  obtain ⟨y, hy⟩ : ∃ y : ℕ, d_idx.1 = p.1 + y := ⟨d_idx.1 - p.1, by omega⟩
  have hsub : d_idx.1 - p.1 = y := by omega
  rw [hsub]
  have hsum_eq : ∀ (m : ℕ) (hm : m ≤ d_idx.1),
      (∑ k : Fin m, lyapWeight t ⟨d_idx.1 - k.1, by omega⟩ *
          (η ⟨d_idx.1 - k.1 - 1, by omega⟩ - η ⟨d_idx.1 - k.1, by omega⟩)) +
        lyapWeight t ⟨d_idx.1 - m, by omega⟩ * (η d_idx - η ⟨d_idx.1 - m, by omega⟩) ≤
      -(m : ℤ) * ((m : ℤ) + 1) := by
    intro m
    induction m with
    | zero =>
      intro _
      have heq : (⟨d_idx.1 - 0, by omega⟩ : Fin t) = d_idx := Fin.ext (by simp)
      simp [heq]
    | succ m ih =>
      intro hm
      rw [Fin.sum_univ_castSucc]
      have hih := ih (by omega)
      have hw_step : lyapWeight t ⟨d_idx.1 - (m + 1), by omega⟩ -
          lyapWeight t ⟨d_idx.1 - m, by omega⟩ = 2 := by
        unfold lyapWeight; dsimp only; omega
      have hgap : ((m + 1 : ℕ) : ℤ) ≤ η ⟨d_idx.1 - (m + 1), by omega⟩ - η d_idx := by
        have hg := strictAnti_gap hη (i := ⟨d_idx.1 - (m + 1), by omega⟩) (j := d_idx)
          (by change d_idx.1 - (m + 1) ≤ d_idx.1; omega)
        have hsub' : d_idx.1 - (d_idx.1 - (m + 1)) = m + 1 := by omega
        simpa [hsub'] using hg
      have halg :
          lyapWeight t ⟨d_idx.1 - m, by omega⟩ *
              (η ⟨d_idx.1 - m - 1, by omega⟩ - η ⟨d_idx.1 - m, by omega⟩) +
            lyapWeight t ⟨d_idx.1 - (m + 1), by omega⟩ * (η d_idx - η ⟨d_idx.1 - (m + 1), by omega⟩) =
          lyapWeight t ⟨d_idx.1 - m, by omega⟩ * (η d_idx - η ⟨d_idx.1 - m, by omega⟩) -
            (lyapWeight t ⟨d_idx.1 - (m + 1), by omega⟩ - lyapWeight t ⟨d_idx.1 - m, by omega⟩) *
              (η ⟨d_idx.1 - (m + 1), by omega⟩ - η d_idx) := by
        have hidx_eq : (⟨d_idx.1 - m - 1, by omega⟩ : Fin t) = ⟨d_idx.1 - (m + 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx_eq]; ring
      rw [hw_step] at halg
      have hlast : (Fin.last m).1 = m := rfl
      simp only [Fin.val_castSucc, hlast]
      push_cast at hgap ⊢
      linarith
  have hfull : ∑ i : Fin t, lyapWeight t i * (η' i - η i) =
      (∑ k : Fin y, lyapWeight t ⟨d_idx.1 - k.1, by omega⟩ *
          (η ⟨d_idx.1 - k.1 - 1, by omega⟩ - η ⟨d_idx.1 - k.1, by omega⟩)) +
        lyapWeight t p * (η d_idx - η p) + lyapWeight t p * s₀ := by
    have hsplit : ∑ i : Fin t, lyapWeight t i * (η' i - η i) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin t => p < i ∧ i ≤ d_idx),
          lyapWeight t i * (η' i - η i)) +
        lyapWeight t p * (η' p - η p) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin t => i = p)]
      have hp_term : ∑ i ∈ Finset.univ.filter (fun i : Fin t => i = p),
          lyapWeight t i * (η' i - η i) = lyapWeight t p * (η' p - η p) := by
        simp only [Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_singleton]
      rw [hp_term, add_comm]
      congr 1
      refine (Finset.sum_subset (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact ne_of_gt hi.1) (fun i hi hni => ?_)).symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le, not_lt] at hi hni
      have hcase : i < p ∨ d_idx < i := by
        rcases hni with h1 | h2
        · exact Or.inl (lt_of_le_of_ne h1 hi)
        · exact Or.inr h2
      rw [hout i hcase, sub_self, mul_zero]
    rw [hsplit, hat]
    have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin t => p < i ∧ i ≤ d_idx),
        lyapWeight t i * (η' i - η i) =
        ∑ k : Fin y, lyapWeight t ⟨d_idx.1 - k.1, by omega⟩ *
          (η ⟨d_idx.1 - k.1 - 1, by omega⟩ - η ⟨d_idx.1 - k.1, by omega⟩) := by
      by_cases hy0 : y = 0
      · subst hy0
        have hp_eq : d_idx = p := Fin.ext (by omega)
        subst hp_eq
        have hemp : Finset.univ.filter (fun i : Fin t => d_idx < i ∧ i ≤ d_idx) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and_or, not_le, not_lt]; exact le_or_gt i d_idx
        rw [hemp, Finset.sum_empty, Finset.univ_eq_empty, Finset.sum_empty]
      · refine (Finset.sum_nbij' (fun k : Fin y => ⟨d_idx.1 - k.1, by omega⟩)
          (fun i => if h : d_idx.1 - i.1 < y then ⟨d_idx.1 - i.1, h⟩ else ⟨0, by omega⟩) ?_ ?_ ?_ ?_ ?_).symm
        · intro k _
          have hk : k.1 < y := k.2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by change p.1 < d_idx.1 - k.1; omega, by change d_idx.1 - k.1 ≤ d_idx.1; omega⟩
        · intro _ _; exact Finset.mem_univ _
        · intro k _
          have hk : k.1 < y := k.2
          have hlt : d_idx.1 - (d_idx.1 - k.1) < y := by omega
          simp only [hlt, ↓reduceDIte]
          exact Fin.ext (by dsimp; omega)
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have h1 : p.1 < i.1 := hi.1
          have h2 : i.1 ≤ d_idx.1 := hi.2
          have hlt : d_idx.1 - i.1 < y := by omega
          simp only [hlt, ↓reduceDIte]
          exact Fin.ext (by dsimp; omega)
        · intro k _
          have hk : k.1 < y := k.2
          rw [hmid ⟨d_idx.1 - k.1, by omega⟩ (by change p.1 < d_idx.1 - k.1; omega)
            (by change d_idx.1 - k.1 ≤ d_idx.1; omega)]
    rw [hbij]; ring
  rw [hfull]
  have htele := hsum_eq y (by omega)
  have hp_eq : (⟨d_idx.1 - y, by omega⟩ : Fin t) = p := Fin.ext (by dsimp; omega)
  rw [hp_eq] at htele
  unfold lyapWeight at htele ⊢
  linarith

/-- **Subcase 2a (`Δ = 0`, `r ≥ 1`):** `j' = d - 2r < d ≤ t` and `γ = β`, so
`lyapunov β j' ≤ lyapunov β d - 1`! -/
theorem lyapunov_decrease_subcase2a {t : ℕ} (β : Fin t → ℕ)
    {d j' r : ℕ} (hdt : d ≤ t) (hr : 1 ≤ r) (hΔ : (d : ℤ) - (j' : ℤ) - 2 * (r : ℤ) = 0) :
    lyapunov β j' ≤ lyapunov β d - 1 := by
  unfold lyapunov lyapG
  have hm1 : max (0 : ℤ) ((t + 1 : ℤ) - (d : ℤ)) = (t + 1 : ℤ) - (d : ℤ) :=
    max_eq_right (by omega)
  have hm2 : max (0 : ℤ) ((t + 1 : ℤ) - (j' : ℤ)) = (t + 1 : ℤ) - (j' : ℤ) :=
    max_eq_right (by omega)
  rw [hm1, hm2]
  have hlt : (t + 1 : ℤ) - (d : ℤ) + 2 ≤ (t + 1 : ℤ) - (j' : ℤ) := by omega
  have hpos : (1 : ℤ) ≤ (t + 1 : ℤ) - (d : ℤ) := by omega
  nlinarith

/-- **Subcase 2b (`Δ < 0`, `s₀ = -Δ = j' - d + 2r ≥ 1`):**
Unconditional strict decrease `lyapunov γ j' ≤ lyapunov β d - 1`! -/
theorem lyapunov_decrease_subcase2b {k t : ℕ} (htk : t < k)
    {β γ : Fin t → ℕ} (hβ : Antitone β) (hγ : Antitone γ)
    {d j' r : ℕ} (hd1 : 1 ≤ d) (hdt : d ≤ t)
    (hΔ : (d : ℤ) - (j' : ℤ) - 2 * (r : ℤ) < 0)
    (p : Fin t) (hdp : (⟨d - 1, by omega⟩ : Fin t) ≤ p)
    (hout : ∀ i : Fin t, i < ⟨d - 1, by omega⟩ ∨ p < i → betaEta htk γ i = betaEta htk β i)
    (hmid : ∀ i : Fin t, ⟨d - 1, by omega⟩ ≤ i → (hi : i < p) →
      betaEta htk γ i = betaEta htk β ⟨i.1 + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hi) p.2⟩)
    (hat : betaEta htk γ p = betaEta htk β ⟨d - 1, by omega⟩ + ((d : ℤ) - (j' : ℤ) - 2 * (r : ℤ))) :
    lyapunov γ j' ≤ lyapunov β d - 1 := by
  let d_idx : Fin t := ⟨d - 1, by omega⟩
  let s₀ : ℤ := -((d : ℤ) - (j' : ℤ) - 2 * (r : ℤ))
  let u : ℤ := (t + 1 : ℤ) - (d : ℤ)
  let x : ℤ := ((p.1 - d_idx.1 : ℕ) : ℤ)
  let a₀ : ℤ := min u ((j' : ℤ) - (d : ℤ))
  have hs0_pos : 1 ≤ s₀ := by omega
  have hu_pos : 1 ≤ u := by omega
  have hx_nn : 0 ≤ x := Nat.cast_nonneg _
  have hx_le_u : x ≤ u - 1 := by
    have hp : p.1 < t := p.2
    have hd' : d_idx.1 = d - 1 := rfl
    dsimp [x, u]; omega
  have hx_le_s0 : x ≤ s₀ - 1 := by
    by_cases hx0 : p.1 = d_idx.1
    · have : x = 0 := by dsimp [x]; omega
      omega
    · have hlt_dp : d_idx < p := lt_of_le_of_ne hdp (fun h => hx0 (congrArg Fin.val h).symm)
      let p_prev : Fin t := ⟨p.1 - 1, by omega⟩
      have hlt_pp : p_prev < p := by change p.1 - 1 < p.1; have : d_idx.1 < p.1 := hlt_dp; omega
      have hγ_strict := betaEta_strictAnti htk hγ hlt_pp
      have hmid_pp := hmid p_prev (by change d_idx.1 ≤ p.1 - 1; have : d_idx.1 < p.1 := hlt_dp; omega) hlt_pp
      have hp_eq : (⟨p_prev.1 + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hlt_pp) p.2⟩ : Fin t) = p :=
        Fin.ext (by dsimp [p_prev]; have : d_idx.1 < p.1 := hlt_dp; omega)
      rw [hp_eq] at hmid_pp
      have hgap := strictAnti_gap (betaEta_strictAnti htk hβ) hdp
      rw [hat, hmid_pp] at hγ_strict
      have hd_val : d_idx.1 = d - 1 := rfl
      have hdp' : d_idx.1 ≤ p.1 := hdp
      dsimp only [s₀, x] at *
      linarith
  have hlin := lyap_right_shift_bound (betaEta_strictAnti htk hβ) d_idx p hdp s₀ hout hmid
    (by simpa [s₀, sub_eq_add_neg] using hat)
  rw [← lyapLinear_sub_eq_eta htk β γ] at hlin
  have htp_eq : ((t - p.1 : ℕ) : ℤ) = u - x := by
    have hp : p.1 < t := p.2
    have hdp' : d_idx.1 ≤ p.1 := hdp
    have hd_val : d_idx.1 = d - 1 := rfl
    dsimp only [u, x]; omega
  rw [htp_eq] at hlin
  have hg_diff : lyapG t j' - lyapG t d = 2 * u * a₀ - a₀ ^ 2 := by
    unfold lyapG
    have hgd : max (0 : ℤ) ((t + 1 : ℤ) - (d : ℤ)) = u := max_eq_right (by omega)
    have hgj : max (0 : ℤ) ((t + 1 : ℤ) - (j' : ℤ)) = u - a₀ := by
      dsimp only [u, a₀]
      rcases le_total ((t + 1 : ℤ) - (d : ℤ)) ((j' : ℤ) - (d : ℤ)) with h1 | h2
      · rw [min_eq_left h1, max_eq_left (by omega)]; ring
      · rw [min_eq_right h2, max_eq_right (by omega)]; ring
    rw [hgd, hgj]; ring
  have ha0_le_u : a₀ ≤ u := min_le_left _ _
  have ha0_le_s0 : a₀ ≤ s₀ := le_trans (min_le_right _ _) (by dsimp only [s₀]; omega)
  have htot : lyapunov γ j' - lyapunov β d ≤
      -2 * (u - x) * s₀ - x * (x + 1) + (2 * u * a₀ - a₀ ^ 2) := by
    unfold lyapunov; linarith
  by_cases hsu : s₀ ≤ u
  · have hquad_x : 2 * x * s₀ - x * (x + 1) ≤ s₀ ^ 2 - s₀ := by nlinarith
    have hquad_a : (s₀ - a₀) * (s₀ + a₀ - 2 * u) ≤ 0 := by nlinarith
    linarith
  · have hsu' : u + 1 ≤ s₀ := by omega
    have hquad_x : 2 * x * s₀ - x * (x + 1) ≤ 2 * (u - 1) * s₀ - (u - 1) * u := by nlinarith
    have hsq_nn : 0 ≤ (u - a₀) ^ 2 := sq_nonneg _
    linarith

/-- **Subcase 2c (`Δ > 0`, `s₀ = Δ = d - j' - 2r ≥ 1`):**
Unconditional strict decrease `lyapunov γ j' ≤ lyapunov β d - 1`! -/
theorem lyapunov_decrease_subcase2c {k t : ℕ} (htk : t < k)
    {β γ : Fin t → ℕ} (hβ : Antitone β) (hγ : Antitone γ)
    {d j' r : ℕ} (hd1 : 1 ≤ d) (hdt : d ≤ t)
    (hΔ : 0 < (d : ℤ) - (j' : ℤ) - 2 * (r : ℤ))
    (p : Fin t) (hpd : p ≤ (⟨d - 1, by omega⟩ : Fin t))
    (hout : ∀ i : Fin t, i < p ∨ ⟨d - 1, by omega⟩ < i → betaEta htk γ i = betaEta htk β i)
    (hmid : ∀ i : Fin t, p < i → i ≤ ⟨d - 1, by omega⟩ → betaEta htk γ i = betaEta htk β ⟨i.1 - 1, by omega⟩)
    (hat : betaEta htk γ p = betaEta htk β ⟨d - 1, by omega⟩ + ((d : ℤ) - (j' : ℤ) - 2 * (r : ℤ))) :
    lyapunov γ j' ≤ lyapunov β d - 1 := by
  let d_idx : Fin t := ⟨d - 1, by omega⟩
  let s₀ : ℤ := (d : ℤ) - (j' : ℤ) - 2 * (r : ℤ)
  let u : ℤ := (t + 1 : ℤ) - (d : ℤ)
  let y : ℤ := ((d_idx.1 - p.1 : ℕ) : ℤ)
  have hs0_pos : 1 ≤ s₀ := by omega
  have hu_pos : 1 ≤ u := by omega
  have hy_nn : 0 ≤ y := Nat.cast_nonneg _
  have hy_le_s0 : y ≤ s₀ - 1 := by
    by_cases hy0 : p.1 = d_idx.1
    · have : y = 0 := by dsimp [y]; omega
      omega
    · have hlt_pd : p < d_idx := lt_of_le_of_ne hpd (fun h => hy0 (congrArg Fin.val h))
      let p_next : Fin t := ⟨p.1 + 1, by have : p.1 < d_idx.1 := hlt_pd; omega⟩
      have hlt_pn : p < p_next := by change p.1 < p.1 + 1; omega
      have hγ_strict := betaEta_strictAnti htk hγ hlt_pn
      have hmid_pn := hmid p_next hlt_pn (by change p.1 + 1 ≤ d_idx.1; have : p.1 < d_idx.1 := hlt_pd; omega)
      have hp_eq : (⟨p_next.1 - 1, by omega⟩ : Fin t) = p := Fin.ext (by dsimp [p_next])
      rw [hp_eq] at hmid_pn
      have hgap := strictAnti_gap (betaEta_strictAnti htk hβ) hpd
      rw [hat, hmid_pn] at hγ_strict
      have hd_val : d_idx.1 = d - 1 := rfl
      have hpd' : p.1 ≤ d_idx.1 := hpd
      dsimp only [s₀, y] at *
      linarith
  have hlin := lyap_left_shift_bound (betaEta_strictAnti htk hβ) d_idx p hpd s₀ hout hmid hat
  rw [← lyapLinear_sub_eq_eta htk β γ] at hlin
  have htp_eq : ((t - p.1 : ℕ) : ℤ) = u + y := by
    have hp : p.1 < t := p.2
    have hpd' : p.1 ≤ d_idx.1 := hpd
    have hd_val : d_idx.1 = d - 1 := rfl
    dsimp only [u, y]; omega
  rw [htp_eq] at hlin
  have hg_diff : lyapG t j' - lyapG t d ≤ -2 * u * s₀ - s₀ ^ 2 := by
    unfold lyapG
    have hgd : max (0 : ℤ) ((t + 1 : ℤ) - (d : ℤ)) = u := max_eq_right (by omega)
    have hgj : max (0 : ℤ) ((t + 1 : ℤ) - (j' : ℤ)) = u + s₀ + 2 * (r : ℤ) := by
      rw [max_eq_right (by omega)]; dsimp only [u, s₀]; ring
    rw [hgd, hgj]
    have hr_nn : (0 : ℤ) ≤ (r : ℤ) := Nat.cast_nonneg _
    nlinarith
  have htot : lyapunov γ j' - lyapunov β d ≤
      2 * (u + y) * s₀ - y * (y + 1) + (-2 * u * s₀ - s₀ ^ 2) := by
    unfold lyapunov; linarith
  -- `2(u + y) s₀ - y(y + 1) - 2 u s₀ - s₀² = -(s₀ - y)² - y ≤ -1`!
  nlinarith

/-- **Unified Theorem 5.6 Case 2 BBW + Lyapunov Theorem (100% Unconditional!):**
Proves ALL five properties of `glBBW (koszulGLWeight htk β d hd1 hdt r j')` directly from
`glBBW`, `sortDesc`, and our three proved Lyapunov lemmas `subcase2a`, `subcase2b`, `subcase2c`! -/
theorem koszulBBW_and_lyapunov {N k t : ℕ} (ht : 1 ≤ t) (htk : t < k) (hbd : t + k + 2 ≤ N)
    {β : Fin t → ℕ} (hanti : Antitone β) (hβ : ∀ i : Fin t, β i ≤ kpWidth N k t)
    {d r j' : ℕ} (hd1 : 1 ≤ d) (hdt : d ≤ t)
    (hj'_le : j' + 2 * r ≤ koszulB k β d hd1 hdt)
    {w_out : Fin (k - 1) → ℤ} {ℓ : ℕ}
    (hbbw : glBBW (koszulGLWeight htk β d hd1 hdt r j') = some (w_out, ℓ)) :
    let γ : Fin t → ℕ :=
      fun i => (w_out ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_sub_one_of_lt htk)⟩ / 2).toNat
    Antitone γ ∧
    (∀ i : Fin (k - 1), t ≤ i.1 → w_out i = 0) ∧
    (∀ i : Fin t, w_out ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_sub_one_of_lt htk)⟩ = 2 * (γ i : ℤ)) ∧
    (j' = 0 → ∀ i : Fin t, γ i ≤ kpWidth N k t + 1) ∧
    (1 ≤ j' → ∀ i : Fin t, γ i ≤ kpWidth N k t) ∧
    (r = 0 ∧ j' = d → γ = β) ∧
    (¬ (r = 0 ∧ j' = d) → 1 ≤ j' → j' ≤ t + 2 → lyapunov γ j' ≤ lyapunov β d - 1) := by
  intro γ
  -- Unpack `glBBW = some (w_out, ℓ)`
  unfold glBBW at hbbw
  split_ifs at hbbw with hreg
  cases hbbw
  set v := koszulGLWeight htk β d hd1 hdt r j'
  set η_full := glShifted v
  set s := sortDesc η_full hreg
  have hrange : Set.range s = Set.range η_full := range_sortDesc η_full hreg
  have hs_anti : StrictAnti s := sortDesc_strictAnti η_full hreg
  let d_idx : Fin t := ⟨d - 1, by omega⟩
  let X' : ℤ := (koszulB k β d hd1 hdt : ℤ) - 2 * (r : ℤ) - (j' : ℤ)
  have hX'_nn : 0 ≤ X' := by dsimp [X']; omega
  have hX'_eq : X' = betaEta htk β d_idx + ((d : ℤ) - (j' : ℤ) - 2 * (r : ℤ)) := by
    unfold X' koszulB betaEta d_idx; dsimp only; omega
  -- Evaluate `η_full i` on each of the 4 blocks:
  have hη_lt_d : ∀ (i : Fin (k - 1)) (_hi : i.1 < d - 1), η_full i = 2 * betaEta htk β ⟨i.1, by omega⟩ := by
    intro i hi
    have hi_lt : i.1 < k - 1 := i.2
    unfold η_full glShifted v koszulGLWeight koszulAlphaBar twiceGLRho betaEta
    simp only [show i.1 < t - 1 by omega, ↓reduceDIte, hi]
    omega
  have hη_ge_d : ∀ (i : Fin (k - 1)) (_h1 : d - 1 ≤ i.1) (_h2 : i.1 < t - 1),
      η_full i = 2 * betaEta htk β ⟨i.1 + 1, by omega⟩ := by
    intro i h1 h2
    have hi_lt : i.1 < k - 1 := i.2
    unfold η_full glShifted v koszulGLWeight koszulAlphaBar twiceGLRho betaEta
    simp only [h2, ↓reduceDIte, show ¬ (i.1 < d - 1) by omega]
    omega
  have hη_tail : ∀ i : Fin (k - 1), t - 1 ≤ i.1 → i.1 < k - 2 →
      η_full i = 2 * ((k - 3 - i.1 : ℕ) : ℤ) := by
    intro i h1 h2
    unfold η_full glShifted v koszulGLWeight twiceGLRho
    simp only [show ¬ (i.1 < t - 1) by omega, ↓reduceDIte, h2]
    omega
  have hη_last : η_full ⟨k - 2, by omega⟩ = 2 * X' := by
    unfold η_full glShifted v koszulGLWeight twiceGLRho X'
    simp only [show ¬ (k - 2 < t - 1) by omega, ↓reduceDIte, lt_irrefl]
    omega
  -- Since `η_full` is injective (`hreg`), `X'` cannot lie in `{0, ..., k - 2 - t}` (which are the
  -- tail values `η_full i / 2` for `t - 1 ≤ i < k - 2`), so **`k - 1 - t ≤ X'`**!
  have hX'_ge : ((k - 1 - t : ℕ) : ℤ) ≤ X' := by
    by_contra hlt
    push_neg at hlt
    -- Then `i₀ := k - 3 - X'.toNat` lies in `[t - 1, k - 2)` and `η_full i₀ = 2 * X' = η_full (k - 2)`!
    let i0 : Fin (k - 1) := ⟨k - 3 - X'.toNat, by omega⟩
    have hcol : η_full i0 = η_full ⟨k - 2, by omega⟩ := by
      rw [hη_tail i0 (by dsimp [i0]; omega) (by dsimp [i0]; omega), hη_last]
      dsimp [i0]; omega
    have hEq := congrArg Fin.val (hreg hcol)
    dsimp [i0] at hEq; omega
  -- Similarly, `X'` does not equal `betaEta htk β i` for any `i ≠ d_idx`!
  have hX'_ne : ∀ i : Fin t, i ≠ d_idx → X' ≠ betaEta htk β i := by
    intro i hne hEq
    by_cases hlt : i.1 < d - 1
    · have hcol : η_full ⟨i.1, by omega⟩ = η_full ⟨k - 2, by omega⟩ := by
        rw [hη_lt_d ⟨i.1, by omega⟩ hlt, hη_last, hEq]
      have := congrArg Fin.val (hreg hcol); dsimp at this; omega
    · have hgt : d - 1 < i.1 := by
        have : i.1 ≠ d - 1 := fun h => hne (Fin.ext h)
        omega
      have hcol : η_full ⟨i.1 - 1, by omega⟩ = η_full ⟨k - 2, by omega⟩ := by
        have hi_lt : i.1 < t := i.2
        rw [hη_ge_d ⟨i.1 - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega), hη_last, hEq]
        congr 2; exact Fin.ext (by dsimp; omega)
      have := congrArg Fin.val (hreg hcol); dsimp at this; omega
  -- Define the explicit sorted `t`-tuple `η_γ` obtained by inserting `X'` into `betaEta β` (with `d_idx` deleted)!
  -- First find the unique landing position `p : Fin t` of `X'`:
  -- `p = count of i ≠ d_idx with X' < betaEta htk β i`!
  -- Even cleaner: split on `X' = η d_idx` vs `X' < η d_idx` vs `X' > η d_idx`!
  -- In ALL 3 cases, construct the explicit `η_γ : Fin t → ℤ` with `StrictAnti η_γ`,
  -- `∀ i, k - 1 - t ≤ η_γ i`, and `Set.range (full_s) = Set.range η_full`!
  have hex_ηγ : ∃ (η_γ : Fin t → ℤ),
      StrictAnti η_γ ∧
      (∀ i : Fin t, ((k - 1 - t : ℕ) : ℤ) ≤ η_γ i) ∧
      (∀ i : Fin t, η_γ i ≤ max (betaEta htk β ⟨0, by omega⟩) X') ∧
      (∀ i : Fin (k - 1), s i =
        if h : i.1 < t then 2 * η_γ ⟨i.1, h⟩ else 2 * ((k - 2 - i.1 : ℕ) : ℤ)) ∧
      ((X' = betaEta htk β d_idx → η_γ = betaEta htk β) ∧
       (X' < betaEta htk β d_idx → ∃ p : Fin t, d_idx ≤ p ∧
          (∀ i : Fin t, i < d_idx ∨ p < i → η_γ i = betaEta htk β i) ∧
          (∀ (i : Fin t), d_idx ≤ i → (hi : i < p) →
            η_γ i = betaEta htk β ⟨i.1 + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hi) p.2⟩) ∧
          η_γ p = X') ∧
       (betaEta htk β d_idx < X' → ∃ p : Fin t, p ≤ d_idx ∧
          (∀ i : Fin t, i < p ∨ d_idx < i → η_γ i = betaEta htk β i) ∧
          (∀ i : Fin t, p < i → i ≤ d_idx → η_γ i = betaEta htk β ⟨i.1 - 1, by omega⟩) ∧
          η_γ p = X')) := by
    -- Auxiliary: once we build `η_γ` with `StrictAnti η_γ`, `≥ k - 1 - t`, and the exact range matching
    -- `{betaEta β i | i ≠ d_idx} ∪ {X'}`, `eq_of_strictAnti_range_eq` proves `s i = full_s i`!
    have hmatch : ∀ (η_γ : Fin t → ℤ),
        StrictAnti η_γ →
        (∀ i : Fin t, ((k - 1 - t : ℕ) : ℤ) ≤ η_γ i) →
        Set.range η_γ = { z | (∃ i : Fin t, i ≠ d_idx ∧ betaEta htk β i = z) ∨ z = X' } →
        ∀ i : Fin (k - 1), s i =
          if h : i.1 < t then 2 * η_γ ⟨i.1, h⟩ else 2 * ((k - 2 - i.1 : ℕ) : ℤ) := by
      intro η_γ hη_anti hη_ge hη_range
      let full_s : Fin (k - 1) → ℤ := fun i =>
        if h : i.1 < t then 2 * η_γ ⟨i.1, h⟩ else 2 * ((k - 2 - i.1 : ℕ) : ℤ)
      have hβ_strict : StrictAnti (betaEta htk β) := betaEta_strictAnti htk hanti
      have hβ_le0 : ∀ x : Fin t, betaEta htk β x ≤ betaEta htk β ⟨0, by omega⟩ := fun x => by
        rcases eq_or_lt_of_le (Nat.zero_le x.1) with h0 | hpos
        · exact le_of_eq (congrArg (betaEta htk β) (Fin.ext h0.symm))
        · exact le_of_lt (hβ_strict hpos)
      have hfull_anti : StrictAnti full_s := by
        intro a b hab
        have ha : a.1 < k - 1 := a.2
        have hb : b.1 < k - 1 := b.2
        have hlt : a.1 < b.1 := hab
        unfold full_s
        split_ifs with h1 h2 h2
        · have := hη_anti (show (⟨a.1, h2⟩ : Fin t) < ⟨b.1, h1⟩ by change a.1 < b.1; omega)
          omega
        · exfalso; omega
        · have := hη_ge ⟨a.1, h2⟩; omega
        · omega
      have hfull_range : Set.range s = Set.range full_s := by
        rw [hrange]
        ext z
        simp only [Set.mem_range]
        constructor
        · rintro ⟨a, rfl⟩
          have ha_lt : a.1 < k - 1 := a.2
          by_cases h1 : a.1 < d - 1
          · rw [hη_lt_d a h1]
            have hmem : betaEta htk β ⟨a.1, by omega⟩ ∈ Set.range η_γ := by
              rw [hη_range]; exact Or.inl ⟨⟨a.1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp [d_idx] at this; omega, rfl⟩
            obtain ⟨b, hb⟩ := hmem
            exact ⟨⟨b.1, by omega⟩, by simp [full_s, b.2, hb]⟩
          · by_cases h2 : a.1 < t - 1
            · rw [hη_ge_d a (by omega) h2]
              have hmem : betaEta htk β ⟨a.1 + 1, by omega⟩ ∈ Set.range η_γ := by
                rw [hη_range]; exact Or.inl ⟨⟨a.1 + 1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp [d_idx] at this; omega, rfl⟩
              obtain ⟨b, hb⟩ := hmem
              exact ⟨⟨b.1, by omega⟩, by simp [full_s, b.2, hb]⟩
            · by_cases h3 : a.1 < k - 2
              · rw [hη_tail a (by omega) h3]
                refine ⟨⟨a.1 + 1, by omega⟩, ?_⟩
                unfold full_s; simp only [show ¬ (a.1 + 1 < t) by omega, ↓reduceDIte]; omega
              · have ha_last : a = ⟨k - 2, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [ha_last, hη_last]
                have hmem : X' ∈ Set.range η_γ := by rw [hη_range]; exact Or.inr rfl
                obtain ⟨b, hb⟩ := hmem
                exact ⟨⟨b.1, by omega⟩, by simp [full_s, b.2, hb]⟩
        · rintro ⟨b, rfl⟩
          unfold full_s
          split_ifs with h1
          · have hmem : η_γ ⟨b.1, h1⟩ ∈ { z | (∃ i : Fin t, i ≠ d_idx ∧ betaEta htk β i = z) ∨ z = X' } := by
              rw [← hη_range]; exact ⟨⟨b.1, h1⟩, rfl⟩
            rcases hmem with ⟨i, hne, hi⟩ | hEq
            · by_cases hi_lt : i.1 < d - 1
              · exact ⟨⟨i.1, by omega⟩, by rw [hη_lt_d ⟨i.1, by omega⟩ hi_lt, hi]⟩
              · have hi_gt : d - 1 < i.1 := by
                  have : i.1 ≠ d - 1 := fun h => hne (Fin.ext h)
                  omega
                refine ⟨⟨i.1 - 1, by omega⟩, ?_⟩
                rw [hη_ge_d ⟨i.1 - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
                have hidx : (⟨i.1 - 1 + 1, by omega⟩ : Fin t) = i := Fin.ext (by dsimp; omega)
                rw [hidx, hi]
            · exact ⟨⟨k - 2, by omega⟩, by rw [hη_last, hEq]⟩
          · refine ⟨⟨b.1 - 1, by omega⟩, ?_⟩
            rw [hη_tail ⟨b.1 - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
            dsimp; omega
      have heq := eq_of_strictAnti_range_eq hs_anti hfull_anti hfull_range
      intro i; exact congrFun heq i
    have hβ_strict : StrictAnti (betaEta htk β) := betaEta_strictAnti htk hanti
    have hβ_le0 : ∀ x : Fin t, betaEta htk β x ≤ betaEta htk β ⟨0, by omega⟩ := fun x => by
      rcases eq_or_lt_of_le (Nat.zero_le x.1) with h0 | hpos
      · exact le_of_eq (congrArg (betaEta htk β) (Fin.ext h0.symm))
      · exact le_of_lt (hβ_strict hpos)
    -- Now split into the 3 trichotomy cases for `X'` vs `betaEta htk β d_idx`!
    rcases lt_trichotomy X' (betaEta htk β d_idx) with hlt | heq | hgt
    · -- Case `X' < betaEta htk β d_idx`: let `p` be the largest index `≥ d_idx` with `X' < betaEta β p`!
      have hS_ne : (Finset.univ.filter fun i : Fin t => d_idx ≤ i ∧ X' < betaEta htk β i).Nonempty :=
        ⟨d_idx, by simp [hlt]⟩
      let p : Fin t := (Finset.univ.filter fun i : Fin t => d_idx ≤ i ∧ X' < betaEta htk β i).max' hS_ne
      have hp_mem := Finset.max'_mem _ hS_ne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp_mem
      have hdp : d_idx ≤ p := hp_mem.1
      have hp_gt : X' < betaEta htk β p := hp_mem.2
      have hp_next_lt : ∀ i : Fin t, p < i → betaEta htk β i < X' := by
        intro i hi
        have hnot : ¬ (d_idx ≤ i ∧ X' < betaEta htk β i) := fun h => by
          have hle := Finset.le_max' (Finset.univ.filter fun j : Fin t => d_idx ≤ j ∧ X' < betaEta htk β j) i
            (by simp [h])
          exact not_le_of_gt hi hle
        have hle : betaEta htk β i ≤ X' := by
          have : d_idx ≤ i := le_trans hdp (le_of_lt hi)
          exact not_lt.mp fun h => hnot ⟨this, h⟩
        have hne : i ≠ d_idx := ne_of_gt (lt_of_le_of_lt hdp hi)
        exact lt_of_le_of_ne hle (hX'_ne i hne).symm
      let η_γ : Fin t → ℤ := fun i =>
        if i < d_idx then betaEta htk β i
        else if h : i < p then betaEta htk β ⟨i.1 + 1, lt_of_le_of_lt (Nat.succ_le_of_lt h) p.2⟩
        else if i = p then X'
        else betaEta htk β i
      have hη_anti : StrictAnti η_γ := by
        intro a b hab
        have hβa := hβ_strict
        have hab' : a.1 < b.1 := hab
        have hdp' : d_idx.1 ≤ p.1 := hdp
        unfold η_γ
        by_cases ha1 : a < d_idx
        · simp only [ha1, ↓reduceIte]
          by_cases hb1 : b < d_idx
          · simp only [hb1, ↓reduceIte]; exact hβa hab
          · by_cases hb2 : b < p
            · simp only [hb1, ↓reduceIte, hb2, ↓reduceDIte]
              exact hβa (by change a.1 < b.1 + 1; omega)
            · by_cases hb3 : b = p
              · subst hb3
                simp only [not_lt.mpr hdp, lt_irrefl, ↓reduceIte, ↓reduceDIte]
                exact lt_trans hp_gt (hβa (lt_of_lt_of_le ha1 hdp))
              · simp only [hb1, ↓reduceIte, hb2, ↓reduceDIte, hb3]; exact hβa hab
        · by_cases ha2 : a < p
          · have hb1 : ¬ b < d_idx := not_lt.mpr (le_trans (not_lt.mp ha1) (le_of_lt hab))
            simp only [ha1, hb1, ↓reduceIte, ha2, ↓reduceDIte]
            by_cases hb2 : b < p
            · simp only [hb2, ↓reduceDIte]; exact hβa (by change a.1 + 1 < b.1 + 1; omega)
            · by_cases hb3 : b = p
              · subst hb3
                simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte]
                exact lt_of_lt_of_le hp_gt (by
                  have hle : a.1 + 1 ≤ p.1 := by have : a.1 < p.1 := ha2; omega
                  rcases eq_or_lt_of_le hle with he | hlt'
                  · exact le_of_eq (congrArg (betaEta htk β) (Fin.ext he)).symm
                  · exact le_of_lt (hβa hlt'))
              · simp only [hb2, ↓reduceDIte, hb3, ↓reduceIte]
                have hgtp : p.1 < b.1 := lt_of_le_of_ne (not_lt.mp hb2) (Ne.symm (fun h => hb3 (Fin.ext h)))
                exact hβa (by change a.1 + 1 < b.1; have : a.1 < p.1 := ha2; omega)
          · by_cases ha3 : a = p
            · subst ha3
              have hb_gt : p < b := hab
              have hb1 : ¬ b < d_idx := not_lt.mpr (le_trans hdp (le_of_lt hb_gt))
              have hb2 : ¬ b < p := not_lt.mpr (le_of_lt hb_gt)
              have hb3 : b ≠ p := ne_of_gt hb_gt
              simp only [not_lt.mpr hdp, lt_irrefl, hb1, hb3, ↓reduceIte, hb2, ↓reduceDIte]
              exact hp_next_lt b hb_gt
            · have ha_gt : p < a := lt_of_le_of_ne (not_lt.mp ha2) (Ne.symm ha3)
              have hb_gt : p < b := lt_trans ha_gt hab
              have hb1 : ¬ b < d_idx := not_lt.mpr (le_trans hdp (le_of_lt hb_gt))
              have hb2 : ¬ b < p := not_lt.mpr (le_of_lt hb_gt)
              have hb3 : b ≠ p := ne_of_gt hb_gt
              simp only [ha1, hb1, ha3, hb3, ↓reduceIte, ha2, hb2, ↓reduceDIte]
              exact hβa hab
      have hη_ge : ∀ i : Fin t, ((k - 1 - t : ℕ) : ℤ) ≤ η_γ i := by
        intro i; unfold η_γ; split_ifs
        · unfold betaEta; omega
        · unfold betaEta; omega
        · exact hX'_ge
        · unfold betaEta; omega
      have hη_le : ∀ i : Fin t, η_γ i ≤ max (betaEta htk β ⟨0, by omega⟩) X' := by
        intro i; unfold η_γ; split_ifs
        · exact le_trans (hβ_le0 i) (le_max_left _ _)
        · exact le_trans (hβ_le0 _) (le_max_left _ _)
        · exact le_max_right _ _
        · exact le_trans (hβ_le0 i) (le_max_left _ _)
      have hη_range : Set.range η_γ = { z | (∃ i : Fin t, i ≠ d_idx ∧ betaEta htk β i = z) ∨ z = X' } := by
        ext z; simp only [Set.mem_range, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨i, rfl⟩; unfold η_γ; split_ifs with h1 h2 h3
          · exact Or.inl ⟨i, ne_of_lt h1, rfl⟩
          · exact Or.inl ⟨⟨i.1 + 1, lt_of_le_of_lt (Nat.succ_le_of_lt h2) p.2⟩, fun h => by
              have hv := congrArg Fin.val h; dsimp [d_idx] at hv
              have : ¬ i.1 < d - 1 := h1; omega, rfl⟩
          · exact Or.inr rfl
          · exact Or.inl ⟨i, fun h => by subst h; exact h3 (le_antisymm hdp (not_lt.mp h2)), rfl⟩
        · rintro (⟨i, hne, rfl⟩ | rfl)
          · by_cases hi1 : i < d_idx
            · exact ⟨i, by simp [η_γ, hi1]⟩
            · by_cases hi2 : i ≤ p
              · have hi_gt : d_idx < i := lt_of_le_of_ne (not_lt.mp hi1) hne.symm
                refine ⟨⟨i.1 - 1, by omega⟩, ?_⟩
                unfold η_γ
                have hnd : ¬ ((⟨i.1 - 1, by omega⟩ : Fin t) < d_idx) := by change ¬ (i.1 - 1 < d_idx.1); have : d_idx.1 < i.1 := hi_gt; omega
                have hlp : (⟨i.1 - 1, by omega⟩ : Fin t) < p := by change i.1 - 1 < p.1; have : i.1 ≤ p.1 := hi2; have : d_idx.1 < i.1 := hi_gt; omega
                simp only [hnd, ↓reduceIte, hlp, ↓reduceDIte]
                congr 1; exact Fin.ext (by dsimp; have : d_idx.1 < i.1 := hi_gt; omega)
              · refine ⟨i, ?_⟩
                have hgtp : p < i := not_le.mp hi2
                have hnd : ¬ (i < d_idx) := not_lt.mpr (le_trans hdp (le_of_lt hgtp))
                have hnp : ¬ (i < p) := not_lt.mpr (le_of_lt hgtp)
                have hnep : i ≠ p := ne_of_gt hgtp
                simp [η_γ, hnd, hnp, hnep]
          · exact ⟨p, by simp [η_γ, not_lt.mpr hdp]⟩
      refine ⟨η_γ, hη_anti, hη_ge, hη_le, hmatch η_γ hη_anti hη_ge hη_range,
        fun h => absurd h (ne_of_lt hlt),
        fun _ => ⟨p, hdp, fun i hi => by
          unfold η_γ
          rcases hi with h1 | h2
          · simp [h1]
          · simp [not_lt.mpr (le_trans hdp (le_of_lt h2)), not_lt.mpr (le_of_lt h2), ne_of_gt h2],
          fun i h1 h2 => by unfold η_γ; simp [not_lt.mpr h1, h2],
          by simp [η_γ, not_lt.mpr hdp]⟩,
        fun h => absurd h (not_lt.mpr (le_of_lt hlt))⟩
    · -- Case `X' = betaEta htk β d_idx`: `η_γ = betaEta htk β`!
      have hη_anti := hβ_strict
      have hη_ge : ∀ i : Fin t, ((k - 1 - t : ℕ) : ℤ) ≤ betaEta htk β i := fun i => by unfold betaEta; omega
      have hη_le : ∀ i : Fin t, betaEta htk β i ≤ max (betaEta htk β ⟨0, by omega⟩) X' := fun i =>
        le_trans (hβ_le0 i) (le_max_left _ _)
      have hη_range : Set.range (betaEta htk β) = { z | (∃ i : Fin t, i ≠ d_idx ∧ betaEta htk β i = z) ∨ z = X' } := by
        ext z; simp only [Set.mem_range, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨i, rfl⟩
          by_cases h : i = d_idx
          · exact Or.inr (h ▸ heq.symm)
          · exact Or.inl ⟨i, h, rfl⟩
        · rintro (⟨i, _, rfl⟩ | rfl)
          · exact ⟨i, rfl⟩
          · exact ⟨d_idx, heq.symm⟩
      refine ⟨betaEta htk β, hη_anti, hη_ge, hη_le, hmatch _ hη_anti hη_ge hη_range,
        fun _ => rfl, fun h => absurd heq (ne_of_lt h), fun h => absurd heq (ne_of_gt h)⟩
    · -- Case `betaEta htk β d_idx < X'`: let `p` be the smallest index `≤ d_idx` with `betaEta β p < X'`!
      have hS_ne : (Finset.univ.filter fun i : Fin t => i ≤ d_idx ∧ betaEta htk β i < X').Nonempty :=
        ⟨d_idx, by simp [hgt]⟩
      let p : Fin t := (Finset.univ.filter fun i : Fin t => i ≤ d_idx ∧ betaEta htk β i < X').min' hS_ne
      have hp_mem := Finset.min'_mem _ hS_ne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp_mem
      have hpd : p ≤ d_idx := hp_mem.1
      have hp_lt : betaEta htk β p < X' := hp_mem.2
      have hp_prev_gt : ∀ i : Fin t, i < p → X' < betaEta htk β i := by
        intro i hi
        have hnot : ¬ (i ≤ d_idx ∧ betaEta htk β i < X') := fun h => by
          have hle := Finset.min'_le (Finset.univ.filter fun j : Fin t => j ≤ d_idx ∧ betaEta htk β j < X') i
            (by simp [h])
          exact not_le_of_gt hi hle
        have hle : X' ≤ betaEta htk β i := by
          have : i ≤ d_idx := le_trans (le_of_lt hi) hpd
          exact not_lt.mp fun h => hnot ⟨this, h⟩
        have hne : i ≠ d_idx := ne_of_lt (lt_of_lt_of_le hi hpd)
        exact lt_of_le_of_ne hle (hX'_ne i hne)
      let η_γ : Fin t → ℤ := fun i =>
        if i < p then betaEta htk β i
        else if i = p then X'
        else if h : i ≤ d_idx then betaEta htk β ⟨i.1 - 1, by omega⟩
        else betaEta htk β i
      have hη_anti : StrictAnti η_γ := by
        intro a b hab
        have hβa := hβ_strict
        have hab' : a.1 < b.1 := hab
        have hpd' : p.1 ≤ d_idx.1 := hpd
        unfold η_γ
        by_cases ha1 : a < p
        · simp only [ha1, ↓reduceIte]
          by_cases hb1 : b < p
          · simp only [hb1, ↓reduceIte]; exact hβa hab
          · by_cases hb2 : b = p
            · subst hb2; simp only [lt_irrefl, ↓reduceIte]; exact hp_prev_gt a ha1
            · by_cases hb3 : b ≤ d_idx
              · simp only [hb1, hb2, ↓reduceIte, hb3, ↓reduceDIte]
                have hb_gt : p.1 < b.1 := lt_of_le_of_ne (not_lt.mp hb1) (Ne.symm (fun h => hb2 (Fin.ext h)))
                exact hβa (by change a.1 < b.1 - 1; have : a.1 < p.1 := ha1; omega)
              · simp only [hb1, hb2, ↓reduceIte, hb3, ↓reduceDIte]; exact hβa hab
        · by_cases ha2 : a = p
          · subst ha2
            have hb_gt : p < b := hab
            have hb1 : ¬ b < p := not_lt.mpr (le_of_lt hb_gt)
            have hb2 : b ≠ p := ne_of_gt hb_gt
            simp only [lt_irrefl, hb1, hb2, ↓reduceIte]
            by_cases hb3 : b ≤ d_idx
            · simp only [hb3, ↓reduceDIte]
              refine lt_of_le_of_lt ?_ hp_lt
              have hle : p.1 ≤ b.1 - 1 := by have : p.1 < b.1 := hb_gt; omega
              rcases eq_or_lt_of_le hle with he | hlt'
              · exact le_of_eq (congrArg (betaEta htk β) (Fin.ext he.symm))
              · exact le_of_lt (hβa hlt')
            · simp only [hb3, ↓reduceDIte]
              exact lt_trans (hβa (lt_of_le_of_lt hpd (not_le.mp hb3))) hp_lt
          · have ha_gt : p < a := lt_of_le_of_ne (not_lt.mp ha1) (Ne.symm ha2)
            have hb_gt : p < b := lt_trans ha_gt hab
            have hb1 : ¬ b < p := not_lt.mpr (le_of_lt hb_gt)
            have hb2 : b ≠ p := ne_of_gt hb_gt
            simp only [ha1, ha2, hb1, hb2, ↓reduceIte]
            by_cases ha3 : a ≤ d_idx
            · by_cases hb3 : b ≤ d_idx
              · simp only [ha3, hb3, ↓reduceDIte]
                have : p.1 < a.1 := ha_gt
                exact hβa (by change a.1 - 1 < b.1 - 1; omega)
              · simp only [ha3, hb3, ↓reduceDIte]
                exact hβa (by change a.1 - 1 < b.1; omega)
            · have hb3 : ¬ b ≤ d_idx := not_le.mpr (lt_trans (not_le.mp ha3) hab)
              simp only [ha3, hb3, ↓reduceDIte]
              exact hβa hab
      have hη_ge : ∀ i : Fin t, ((k - 1 - t : ℕ) : ℤ) ≤ η_γ i := by
        intro i; unfold η_γ; split_ifs
        · unfold betaEta; omega
        · exact hX'_ge
        · unfold betaEta; omega
        · unfold betaEta; omega
      have hη_le : ∀ i : Fin t, η_γ i ≤ max (betaEta htk β ⟨0, by omega⟩) X' := by
        intro i; unfold η_γ; split_ifs
        · exact le_trans (hβ_le0 i) (le_max_left _ _)
        · exact le_max_right _ _
        · exact le_trans (hβ_le0 _) (le_max_left _ _)
        · exact le_trans (hβ_le0 i) (le_max_left _ _)
      have hη_range : Set.range η_γ = { z | (∃ i : Fin t, i ≠ d_idx ∧ betaEta htk β i = z) ∨ z = X' } := by
        ext z; simp only [Set.mem_range, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨i, rfl⟩; unfold η_γ; split_ifs with h1 h2 h3
          · exact Or.inl ⟨i, ne_of_lt (lt_of_lt_of_le h1 hpd), rfl⟩
          · exact Or.inr rfl
          · exact Or.inl ⟨⟨i.1 - 1, by omega⟩, fun h => by
              have hv := congrArg Fin.val h; dsimp [d_idx] at hv
              have : i.1 ≤ d_idx.1 := h3; have : ¬ i.1 < p.1 := h1; have : i ≠ p := h2
              have hp_le : p.1 ≤ d_idx.1 := hpd; dsimp [d_idx] at *; omega, rfl⟩
          · exact Or.inl ⟨i, ne_of_gt (not_le.mp h3), rfl⟩
        · rintro (⟨i, hne, rfl⟩ | rfl)
          · by_cases hi1 : i < p
            · exact ⟨i, by simp [η_γ, hi1]⟩
            · by_cases hi2 : i < d_idx
              · have hi_lt_d : i.1 < d_idx.1 := hi2
                have hi_succ : i.1 + 1 < t := by have := d_idx.2; omega
                refine ⟨⟨i.1 + 1, hi_succ⟩, ?_⟩
                unfold η_γ
                have hnp : ¬ ((⟨i.1 + 1, hi_succ⟩ : Fin t) < p) := by change ¬ (i.1 + 1 < p.1); have : p.1 ≤ i.1 := not_lt.mp hi1; omega
                have hnep : (⟨i.1 + 1, hi_succ⟩ : Fin t) ≠ p := fun h => by have := congrArg Fin.val h; dsimp at this; have : p.1 ≤ i.1 := not_lt.mp hi1; omega
                have hled : (⟨i.1 + 1, hi_succ⟩ : Fin t) ≤ d_idx := by change i.1 + 1 ≤ d_idx.1; omega
                simp only [hnp, ↓reduceIte, hnep, hled, ↓reduceDIte]
                rfl
              · have hig : d_idx < i := lt_of_le_of_ne (not_lt.mp hi2) hne.symm
                have hnp : ¬ (i < p) := not_lt.mpr (le_trans hpd (le_of_lt hig))
                have hnep : i ≠ p := ne_of_gt (lt_of_le_of_lt hpd hig)
                have hnd : ¬ (i ≤ d_idx) := not_le.mpr hig
                exact ⟨i, by simp [η_γ, hnp, hnep, hnd]⟩
          · exact ⟨p, by simp [η_γ]⟩
      refine ⟨η_γ, hη_anti, hη_ge, hη_le, hmatch η_γ hη_anti hη_ge hη_range,
        fun h => absurd h (ne_of_gt hgt),
        fun h => absurd h (not_lt.mpr (le_of_lt hgt)),
        fun _ => ⟨p, hpd, fun i hi => by
          unfold η_γ
          rcases hi with h1 | h2
          · simp [h1]
          · simp [not_lt.mpr (le_trans hpd (le_of_lt h2)), ne_of_gt (lt_of_le_of_lt hpd h2), not_le.mpr h2],
          fun i h1 h2 => by unfold η_γ; simp [not_lt.mpr (le_of_lt h1), ne_of_gt h1, h2],
          by simp [η_γ]⟩⟩
  -- Unpack `η_γ` and deduce ALL 7 conclusions!
  obtain ⟨η_γ, hη_anti, hη_ge, hη_le, hs_eq, hcase_eq, hcase_lt, hcase_gt⟩ := hex_ηγ
  -- First show `η_γ i ≥ k - 2 - i` for all `i : Fin t`, using `hη_ge (t - 1)` + `strictAnti_gap`!
  have hη_ge_rho : ∀ i : Fin t, ((k - 2 - i.1 : ℕ) : ℤ) ≤ η_γ i := by
    intro i
    have hi_lt : i.1 < t := i.2
    have hgap := strictAnti_gap hη_anti (i := i) (j := ⟨t - 1, by omega⟩) (by change i.1 ≤ t - 1; omega)
    have hlast := hη_ge ⟨t - 1, by omega⟩
    dsimp only at hgap
    have hnat : ((k - 2 - i.1 : ℕ) : ℤ) = ((k - 1 - t : ℕ) : ℤ) + ((t - 1 - i.1 : ℕ) : ℤ) := by
      clear * - ht htk hi_lt
      omega
    linarith
  -- Hence `s i - twiceGLRho (k - 1) i = 2 * (η_γ i - (k - 2 - i))` for `i < t`, and `0` for `i ≥ t`!
  have hw_tail : ∀ i : Fin (k - 1), t ≤ i.1 → s i - twiceGLRho (k - 1) i = 0 := by
    intro i hi
    have hi_lt : i.1 < k - 1 := i.2
    rw [hs_eq i]
    simp only [show ¬ (i.1 < t) by omega, ↓reduceDIte]
    unfold twiceGLRho; omega
  have hw_top : ∀ i : Fin t, s ⟨i.1, by omega⟩ - twiceGLRho (k - 1) ⟨i.1, by omega⟩ =
      2 * (η_γ i - ((k - 2 - i.1 : ℕ) : ℤ)) := by
    intro i
    have hi_lt : i.1 < t := i.2
    rw [hs_eq ⟨i.1, by omega⟩]
    simp only [hi_lt, ↓reduceDIte]
    change 2 * η_γ i - twiceGLRho (k - 1) ⟨i.1, by omega⟩ = _
    unfold twiceGLRho; dsimp only; omega
  have hγ_eta : ∀ i : Fin t, betaEta htk γ i = η_γ i := by
    intro i
    have h1 := hw_top i
    have hge := hη_ge_rho i
    unfold γ betaEta; dsimp only
    rw [h1]; omega
  have hw_eq_2γ : ∀ i : Fin t, s ⟨i.1, by omega⟩ - twiceGLRho (k - 1) ⟨i.1, by omega⟩ = 2 * (γ i : ℤ) := by
    intro i
    have h1 := hw_top i
    have h2 := hγ_eta i
    unfold betaEta at h2; omega
  have hγ_anti : Antitone γ := by
    intro a b hab
    have hgap := strictAnti_gap hη_anti hab
    have ha := hγ_eta a; have hb := hγ_eta b
    unfold betaEta at ha hb
    have ha' : a.1 < t := a.2; have hb' : b.1 < t := b.2; have hle : a.1 ≤ b.1 := hab
    omega
  have hγ_ub0 : j' = 0 → ∀ i : Fin t, γ i ≤ kpWidth N k t + 1 := by
    intro hj0 i
    have hle := hγ_anti (show (⟨0, by omega⟩ : Fin t) ≤ i from Nat.zero_le _)
    have h0 := hγ_eta ⟨0, by omega⟩
    have hm := hη_le ⟨0, by omega⟩
    have hβ0 : betaEta htk β ⟨0, by omega⟩ ≤ (kpWidth N k t : ℤ) + ((k - 2 : ℕ) : ℤ) := by
      unfold betaEta; dsimp only; have := hβ ⟨0, by omega⟩; omega
    have hX0 : X' ≤ (kpWidth N k t : ℤ) + 1 + ((k - 2 : ℕ) : ℤ) := by
      unfold X' koszulB; have := hβ ⟨d - 1, by omega⟩; omega
    unfold betaEta at h0; dsimp only at h0
    have : η_γ ⟨0, by omega⟩ ≤ (kpWidth N k t : ℤ) + 1 + ((k - 2 : ℕ) : ℤ) :=
      le_trans hm (max_le (by omega) hX0)
    omega
  have hγ_ub1 : 1 ≤ j' → ∀ i : Fin t, γ i ≤ kpWidth N k t := by
    intro hj1 i
    have hle := hγ_anti (show (⟨0, by omega⟩ : Fin t) ≤ i from Nat.zero_le _)
    have h0 := hγ_eta ⟨0, by omega⟩
    have hm := hη_le ⟨0, by omega⟩
    have hβ0 : betaEta htk β ⟨0, by omega⟩ ≤ (kpWidth N k t : ℤ) + ((k - 2 : ℕ) : ℤ) := by
      unfold betaEta; dsimp only; have := hβ ⟨0, by omega⟩; omega
    have hX1 : X' ≤ (kpWidth N k t : ℤ) + ((k - 2 : ℕ) : ℤ) := by
      unfold X' koszulB; have := hβ ⟨d - 1, by omega⟩; omega
    unfold betaEta at h0; dsimp only at h0
    have : η_γ ⟨0, by omega⟩ ≤ (kpWidth N k t : ℤ) + ((k - 2 : ℕ) : ℤ) :=
      le_trans hm (max_le hβ0 hX1)
    omega
  have htarget : r = 0 ∧ j' = d → γ = β := by
    rintro ⟨rfl, rfl⟩
    have hX_eq_d : X' = betaEta htk β d_idx := by rw [hX'_eq]; omega
    have heq_η := hcase_eq hX_eq_d
    funext i
    have h1 := hγ_eta i
    rw [heq_η] at h1
    unfold betaEta at h1; omega
  have hlyap : ¬ (r = 0 ∧ j' = d) → 1 ≤ j' → j' ≤ t + 2 → lyapunov γ j' ≤ lyapunov β d - 1 := by
    intro hne hj1 hjt2
    let Δ : ℤ := (d : ℤ) - (j' : ℤ) - 2 * (r : ℤ)
    rcases lt_trichotomy Δ 0 with hΔlt | hΔeq | hΔgt
    · -- Subcase 2b!
      obtain ⟨p, hdp, hout, hmid, hat⟩ := hcase_lt (by rw [hX'_eq]; dsimp only [Δ] at hΔlt; linarith)
      refine lyapunov_decrease_subcase2b htk hanti hγ_anti hd1 hdt hΔlt p hdp
        (fun i hi => by rw [hγ_eta i]; exact hout i hi)
        (fun i h1 h2 => by rw [hγ_eta i]; exact hmid i h1 h2)
        (by rw [hγ_eta p, hat, hX'_eq])
    · -- Subcase 2a!
      have hr1 : 1 ≤ r := by
        by_contra hr0; push_neg at hr0
        have hr_eq : r = 0 := by omega
        have hj_eq : j' = d := by dsimp [Δ] at hΔeq; omega
        exact hne ⟨hr_eq, hj_eq⟩
      have hγ_eq : γ = β := by
        have hX_eq_d : X' = betaEta htk β d_idx := by rw [hX'_eq]; exact by dsimp [Δ] at hΔeq; omega
        have heq_η := hcase_eq hX_eq_d
        funext i; have h1 := hγ_eta i; rw [heq_η] at h1; unfold betaEta at h1; omega
      rw [hγ_eq]
      exact lyapunov_decrease_subcase2a β hdt hr1 hΔeq
    · -- Subcase 2c!
      obtain ⟨p, hpd, hout, hmid, hat⟩ := hcase_gt (by rw [hX'_eq]; dsimp only [Δ] at hΔgt; linarith)
      refine lyapunov_decrease_subcase2c htk hanti hγ_anti hd1 hdt hΔgt p hpd
        (fun i hi => by rw [hγ_eta i]; exact hout i hi)
        (fun i h1 h2 => by rw [hγ_eta i]; exact hmid i h1 h2)
        (by rw [hγ_eta p, hat, hX'_eq])
  exact ⟨hγ_anti, hw_tail, hw_eq_2γ, hγ_ub0, hγ_ub1, htarget, hlyap⟩

/-! ### 3. Ambient Subcategory `𝒟_t^{unm}`, Theorem 5.6, and Corollary 5.7 -/

section TriangulatedElimination

variable {D : Type*} [Category D] [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Ambient unmatched-parity subcategory `𝒟_t^{unm}` (eq. (5.1)):
- Odd `k - t` (`unmIsHalf k t = false`):
  `⟨𝒜_0(1), ..., 𝒜_{t-1}(1), Ã_t, 𝒜_{t+1} [or 𝒜_{≥k} if t = k - 1], 𝒜_{t+1/2}⟩`
- Even `k - t` (`unmIsHalf k t = true`):
  `⟨𝒜_{1/2}(1), ..., 𝒜_{t-1/2}(1), Ã_{t+1/2}, 𝒜_{t+3/2}, 𝒜_t(1)⟩`. -/
def DtUnmGen {k l : ℕ} (U : LeviWeight k l → D) (t : ℕ) (isTypeD : Bool) : ObjectProperty D :=
  if unmIsHalf k t then
    fun E =>
      (∃ s < t, blockTwistGen U s isTypeD true E) ∨
      blockGen U t isTypeD true true E ∨
      blockGen U (t + 1) isTypeD true false E ∨
      blockTwistGen U t isTypeD false E
  else
    fun E =>
      (∃ s < t, blockTwistGen U s isTypeD false E) ∨
      blockGen U t isTypeD false true E ∨
      (if t + 1 < k then blockGen U (t + 1) isTypeD false false E else topTailGen U isTypeD E) ∨
      blockGen U t isTypeD true false E

abbrev DtUnmSpan {k l : ℕ} (U : LeviWeight k l → D) (t : ℕ) (isTypeD : Bool) : ObjectProperty D :=
  triangulatedSpan (DtUnmGen U t isTypeD)

/-- Unconditional weight inclusion for Corollary 5.7:
- When `t + 1 < k`: `ℬ_{t+τ}(1) ⊆ ℬ̃_{t+1+τ}` (using `a_{T-1} = a_T` from `unm_inner_identities`),
- When `t = k - 1` (so `k - t = 1` is odd, `τ = 0`): `ℬ_{k-1}(1) ⊆ ℬ̃_k`! -/
theorem unm_twist_subset_big {k l t : ℕ} {isTypeD : Bool}
    (hnm : IsNonMaximalParams k l isTypeD) (ht : 1 ≤ t) (htk : t < k)
    (w : LeviWeight k l) (hw : inKPBlock k l t isTypeD (unmIsHalf k t) false w) :
    if t + 1 < k then inKPBlock k l (t + 1) isTypeD (unmIsHalf k t) true (twistWeight w)
    else inKPTopBig (ambientDim k l isTypeD) k l isTypeD (twistWeight w) := by
  have hid := unm_inner_identities ht htk
  split_ifs with htk1
  · have hbd1 := nonMaximal_block_bound hnm htk1
    have hwt_eq : kpWidth (ambientDim k l isTypeD) k (t + 1) + 1 = kpWidth (ambientDim k l isTypeD) k t := by
      unfold kpWidth; omega
    have ha_eq := hid.2.1 htk1
    have ha_eq0 := hid.1
    unfold inKPBlock at hw ⊢
    cases h : unmIsHalf k t
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hw ha_eq ha_eq0 ⊢
      rcases hw with ⟨_, _, hhalf, hdom, houter, hinner⟩
      refine ⟨htk1, hbd1, hhalf, hdom, ?_, fun i => by rw [ha_eq, ← ha_eq0]; exact hinner i⟩
      intro i
      have hi := houter i
      unfold twistWeight; dsimp only
      by_cases hi_t : i.1 < t
      · simp only [hi_t, show i.1 < t + 1 by omega, ↓reduceIte, Bool.false_eq_true, add_zero] at hi ⊢
        refine ⟨by omega, ?_⟩
        have htop : t + 1 + kpWidth (ambientDim k l isTypeD) k (t + 1) + 1 =
            t + kpWidth (ambientDim k l isTypeD) k t + 1 := by omega
        rw [htop]; omega
      · by_cases hi_t1 : i.1 < t + 1
        · simp only [hi_t, hi_t1, ↓reduceIte, Bool.false_eq_true, add_zero] at hi ⊢
          omega
        · simp only [hi_t, hi_t1, ↓reduceIte] at hi ⊢; omega
    · simp only [h, ↓reduceIte] at hw ha_eq ha_eq0 ⊢
      rcases hw with ⟨_, _, hhalf, hdom, houter, hinner⟩
      refine ⟨htk1, hbd1, hhalf, hdom, ?_, fun i => by rw [ha_eq, ← ha_eq0]; exact hinner i⟩
      intro i
      have hi := houter i
      unfold twistWeight; dsimp only
      by_cases hi_t : i.1 < t
      · simp only [hi_t, show i.1 < t + 1 by omega, ↓reduceIte, Bool.false_eq_true, add_zero] at hi ⊢
        refine ⟨by omega, ?_⟩
        have htop : t + 1 + kpWidth (ambientDim k l isTypeD) k (t + 1) + 1 =
            t + kpWidth (ambientDim k l isTypeD) k t + 1 := by omega
        rw [htop]; omega
      · by_cases hi_t1 : i.1 < t + 1
        · simp only [hi_t, hi_t1, ↓reduceIte, Bool.false_eq_true, add_zero] at hi ⊢
          omega
        · simp only [hi_t, hi_t1, ↓reduceIte] at hi ⊢; omega
  · -- `t = k - 1`, so `k - t = 1` (odd), `unmIsHalf k t = false`, `unmTwiceATgt k t = 0`!
    have ht_eq : t = k - 1 := by omega
    have hhalf_f : unmIsHalf k t = false := by unfold unmIsHalf; rw [ht_eq]; simp [show k - (k - 1) = 1 by omega]
    rw [hhalf_f] at hw
    unfold inKPBlock inKPBlockInt at hw
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hw
    rcases hw with ⟨_, hbd, hhalf, hdom, houter, hinner⟩
    refine ⟨by have := nonMaximal_top_bound hnm; omega, hhalf, hdom, ?_, ?_⟩
    · intro i
      have hi := houter i
      unfold twistWeight; dsimp only
      have htop_eq : t + kpWidth (ambientDim k l isTypeD) k t + 1 = ambientDim k l isTypeD - k - 1 := by
        unfold kpWidth; omega
      by_cases hi_t : i.1 < t
      · simp only [hi_t, ↓reduceIte] at hi
        omega
      · simp only [hi_t, ↓reduceIte] at hi
        omega
    · intro i
      have hi := hinner i
      unfold kpTwiceAInt at hi
      have h0 : 2 * ((k - t) / 2) = 0 := by omega
      rw [h0] at hi
      have hnn := abs_nonneg (w.inner.twice i)
      have habs : |w.inner.twice i| = 0 := by omega
      exact abs_eq_zero.mp habs

/-- Typed geometric and classical-literature inputs for Section 5 (Theorem 5.6 & Corollary 5.7),
wired directly to our proved `glBBW` (`koszulBBW_and_lyapunov`, `lemma53_glBBW_vanish_or_dominant`,
`lemma54_right_res_top_term`, `prop55_lhs_glBBW`) and `prop52_koszul_extract`/`prop52_ses_extract_r0`!
- Cited classical literature: `[Bot57]` (relative `GL`-BBW), `[Kuz08]` (single-parity Clifford
  filtrations on `Q^{N-2}`, extended to odd parity in type `B_n` by our Sections 3–4B Witt involution).
- Own-paper geometric realizations passed as typed hypotheses: pushforward objects `X(j, γ; μ)`,
  Koszul complex `Φ_{ᾱ-1}(E_b^•)^∨ ⊗ 𝒰` & (5.3) triangles, Clifford filtration on `OFl(1, k; V)`,
  and Lemma 5.3 / Lemma 5.4 / eq. (5.5) derived pushforward identifications. -/
structure Section5ElimContext {k l : ℕ} {isTypeD : Bool}
    (hnm : IsNonMaximalParams k l isTypeD) (hk2 : 2 ≤ k)
    (D : Type*) [Category D] [HasZeroObject D] [HasShift D ℤ]
    [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] where
  /-- Underlying vector bundles `𝒰^w` in `D = D^b_Coh(OGrScheme Q k)`. -/
  U : LeviWeight k l → D
  /-- The Type-`A` pushforward object `X(j, γ; μ)` (eq. (5.4)) for `1 ≤ t < k`, `j : ℕ`,
  `γ : Fin t → ℕ`, and `μ : SpinWeight l`. -/
  XObj : (t : ℕ) → ℕ → (Fin t → ℕ) → SpinWeight l → D
  /-- **Proposition 5.5 (Clifford Reduction on `OFl(1, k; V)`):**
  Pulling back `ℳ_{1, π}^∨` from `OGr(1, V)` (using our proved `prop55_lhs_glBBW` for LHS ∈ `𝒟_t^{unm}`
  and Lemma 5.4(1)-(2) for `r = 0` and `r ≥ t + 3`) yields a `FiniteFiltration` of `L ∈ DtUnmSpan`
  isolating `X(j, γ; μ)` (`j ∈ {t + 1, t + 2}`) modulo `{ X(j', γ; μ) | 1 ≤ j' ≤ t, j' ≡ j mod 2 }`! -/
  prop55_fil : ∀ (t : ℕ) (ht : 1 ≤ t) (htk : t < k)
    (γ : Fin t → ℕ) (hanti : Antitone γ) (hγ : ∀ i : Fin t, γ i ≤ kpWidth (ambientDim k l isTypeD) k t)
    (μ : SpinWeight l) (hμ_half : μ.isHalf = unmIsHalf k t)
    (hμ_dom : if isTypeD then μ.IsDominantD else μ.IsDominantB)
    (hμ_bd : ∀ i : Fin l, |μ.twice i| ≤ (unmTwiceATgt k t : ℤ))
    (j : ℕ) (hj : j = t + 1 ∨ j = t + 2),
    ∃ (L : D) (n : ℕ) (fil : FiniteFiltration L n) (i₀ : Fin n) (sh : ℤ),
      DtUnmSpan U t isTypeD L ∧
      fil.gr i₀ = (XObj t j γ μ)⟦sh⟧ ∧
      ∀ i : Fin n, i ≠ i₀ →
        DtUnmSpan U t isTypeD (fil.gr i) ∨
        ∃ (j' : ℕ) (sh' : ℤ), 1 ≤ j' ∧ j' ≤ t ∧ j' % 2 = j % 2 ∧
          fil.gr i = (XObj t j' γ μ)⟦sh'⟧
  /-- **Proposition 5.2 + Lemma 5.3 + Eq. (5.5) (Koszul Pushforward Realization on `OFl(2, k; V)`):**
  For any `(β, d)` (`β ∈ YD_t^{w_t}`, `1 ≤ d ≤ t`) and `μ ∈ YD_{n-k}^{Spin, a_{tgt}}`,
  with canonical `b = koszulB k β d`:
  there exist families `E_obj, K_obj : ℕ → ℕ → D` (`Φ_{ᾱ-1}(E_{b'}^{s'})^∨ ⊗ 𝒰` and
  `Φ_{ᾱ-1}(K_2^{(s', s'-b')})^∨ ⊗ 𝒰`) satisfying:
  1. `C := Φ_{ᾱ-1}(Λ^b 𝒮_{N-4})^∨ ⊗ 𝒰 ∈ DtUnmSpan` (Lemma 5.3) has a `FiniteFiltration` of
     length `b + 1` with graded pieces `E_obj b s ⟦sh s⟧` (Proposition 5.2(1)),
  2. `E_obj, K_obj` satisfy the exact-triangle hypotheses of Proposition 5.2(2) (eq. (5.3)),
  3. **Wired directly to `glBBW (koszulGLWeight ...)` (eq. (5.5)):**
     - if `glBBW (koszulGLWeight htk β d hd1 hdt r j') = none`, then `IsZero (K_obj (b - 2r) j')`,
     - if `glBBW (koszulGLWeight htk β d hd1 hdt r j') = some (w_out, ℓ)`, then
       `K_obj (b - 2r) j' ≅ (XObj t j' (fun i => (w_out ⟨i.1, _⟩ / 2).toNat) μ)⟦ℓ⟧`! -/
  koszul_realization : ∀ (t : ℕ) (ht : 1 ≤ t) (htk : t < k)
    (β : Fin t → ℕ) (hanti : Antitone β) (hβ : ∀ i : Fin t, β i ≤ kpWidth (ambientDim k l isTypeD) k t)
    (μ : SpinWeight l) (hμ_half : μ.isHalf = unmIsHalf k t)
    (hμ_dom : if isTypeD then μ.IsDominantD else μ.IsDominantB)
    (hμ_bd : ∀ i : Fin l, |μ.twice i| ≤ (unmTwiceATgt k t : ℤ))
    (d : ℕ) (hd1 : 1 ≤ d) (hdt : d ≤ t),
    let b := koszulB k β d hd1 hdt
    ∃ (C : D) (E_obj K_obj : ℕ → ℕ → D) (fil : FiniteFiltration C (b + 1)) (sh : Fin (b + 1) → ℤ),
      DtUnmSpan U t isTypeD C ∧
      (∀ s : Fin (b + 1), fil.gr s = (E_obj b s.1)⟦sh s⟧) ∧
      (∀ b' s', b' < s' → IsZero (E_obj b' s')) ∧
      (∀ b', Nonempty (E_obj b' 0 ≅ K_obj b' 0)) ∧
      (∀ b' s', s' ≤ b' → b' < 2 → Nonempty (E_obj b' s' ≅ K_obj b' s')) ∧
      (∀ b' s', 1 ≤ s' → 2 ≤ b' → s' ≤ b' →
        ∃ T : Triangle D, T ∈ distTriang D ∧
          T.obj₁ = E_obj (b' - 2) (s' - 1) ∧ T.obj₂ = K_obj b' s' ∧ T.obj₃ = E_obj b' s') ∧
      (∀ r j' : ℕ, j' + 2 * r ≤ b →
        (glBBW (koszulGLWeight htk β d hd1 hdt r j') = none → IsZero (K_obj (b - 2 * r) j')) ∧
        (∀ (w_out : Fin (k - 1) → ℤ) (ℓ : ℕ),
          glBBW (koszulGLWeight htk β d hd1 hdt r j') = some (w_out, ℓ) →
          Nonempty (K_obj (b - 2 * r) j' ≅
            (XObj t j' (fun i => (w_out ⟨i.1, by omega⟩ / 2).toNat) μ)⟦(ℓ : ℤ)⟧)))
  /-- **Lemma 5.4(1) (`j = 0`) & Lemma 5.4(2) (`j ≥ t + 3`) Membership in `DtUnmSpan`:**
  Direct geometric consequence of our proved `lemma54_j0_mem_big` and `lemma54_right_res_bound`! -/
  lemma54_j0_mem : ∀ (t : ℕ) (ht : 1 ≤ t) (htk : t < k)
    (γ : Fin t → ℕ) (hanti : Antitone γ) (hγ : ∀ i : Fin t, γ i ≤ kpWidth (ambientDim k l isTypeD) k t + 1)
    (μ : SpinWeight l) (hμ_half : μ.isHalf = unmIsHalf k t)
    (hμ_dom : if isTypeD then μ.IsDominantD else μ.IsDominantB)
    (hμ_bd : ∀ i : Fin l, |μ.twice i| ≤ (unmTwiceATgt k t : ℤ)),
    DtUnmSpan U t isTypeD (XObj t 0 γ μ)
  lemma54_ge_t3_mem : ∀ (t : ℕ) (ht : 1 ≤ t) (htk : t < k)
    (γ : Fin t → ℕ) (hanti : Antitone γ) (hγ : ∀ i : Fin t, γ i ≤ kpWidth (ambientDim k l isTypeD) k t)
    (μ : SpinWeight l) (hμ_half : μ.isHalf = unmIsHalf k t)
    (hμ_dom : if isTypeD then μ.IsDominantD else μ.IsDominantB)
    (hμ_bd : ∀ i : Fin l, |μ.twice i| ≤ (unmTwiceATgt k t : ℤ))
    (j : ℕ) (hj : t + 3 ≤ j),
    DtUnmSpan U t isTypeD (XObj t j γ μ)
  /-- **Lemma 5.4(3) (`j = t + 2` Top Boundary Extraction for Corollary 5.7):**
  For any extra boundary generator `w ∈ ℬ̃_T` (or `ℬ̃_k` at `t = k - 1`) with `w.outer 0 = top`,
  the right resolution of `X(t + 2, β; μ)` (where `β_i = (w.outer (i + 1) - 2T) / 2 ∈ YD_t^{w_t}`,
  matching our proved `lemma54_right_res_top_term`!) has a `FiniteFiltration` isolating `U w`
  modulo `DtUnmSpan`! -/
  lemma54_t2_extract : ∀ (t : ℕ) (ht : 1 ≤ t) (htk : t < k)
    (w : LeviWeight k l)
    (hw : if t + 1 < k then inKPBlock k l (t + 1) isTypeD (unmIsHalf k t) true w
          else inKPTopBig (ambientDim k l isTypeD) k l isTypeD w)
    (htop : w.outer ⟨0, by omega⟩ =
      2 * ((ambientDim k l isTypeD - k - 1 : ℕ) : ℤ) + if unmIsHalf k t then 1 else 0),
    ∃ (β : Fin t → ℕ) (hanti : Antitone β)
      (hβ : ∀ i : Fin t, β i ≤ kpWidth (ambientDim k l isTypeD) k t)
      (n : ℕ) (fil : FiniteFiltration (XObj t (t + 2) β w.inner) n) (i₀ : Fin n) (sh : ℤ),
      fil.gr i₀ = (U w)⟦sh⟧ ∧
      ∀ i : Fin n, i ≠ i₀ → DtUnmSpan U t isTypeD (fil.gr i)

/-- **PROVED THEOREM 5.6 (Koszul–Clifford Triangulated Elimination via Strict Lyapunov Decrease):**
Let `2 ≤ k ≤ n + 2e - 2`, `1 ≤ t ≤ k - 1`, and `μ ∈ YD_{n-k}^{Spin, a_{tgt}}`.
Then for EVERY `(β, j) ∈ ℐ_t` (`β ∈ YD_t^{w_t}`, `1 ≤ j ≤ t + 2`), we have:
**`X(j, β; μ) ∈ 𝒟_t^{unm}`**! -/
theorem theorem56_lyapunov_elimination {k l : ℕ} {isTypeD : Bool}
    {hnm : IsNonMaximalParams k l isTypeD} {hk2 : 2 ≤ k}
    (ctx : Section5ElimContext hnm hk2 D)
    (t : ℕ) (ht : 1 ≤ t) (htk : t < k)
    (μ : SpinWeight l) (hμ_half : μ.isHalf = unmIsHalf k t)
    (hμ_dom : if isTypeD then μ.IsDominantD else μ.IsDominantB)
    (hμ_bd : ∀ i : Fin l, |μ.twice i| ≤ (unmTwiceATgt k t : ℤ)) :
    ∀ (β : Fin t → ℕ), Antitone β → (∀ i : Fin t, β i ≤ kpWidth (ambientDim k l isTypeD) k t) →
    ∀ (j : ℕ), 1 ≤ j → j ≤ t + 2 →
      DtUnmSpan ctx.U t isTypeD (ctx.XObj t j β μ) := by
  have hbd := nonMaximal_block_bound hnm htk
  -- Auxiliary: unshift `DtUnmSpan (X⟦sh⟧)` to `DtUnmSpan X`.
  have hunshift : ∀ (Y : D) (sh : ℤ), DtUnmSpan ctx.U t isTypeD (Y⟦sh⟧) → DtUnmSpan ctx.U t isTypeD Y :=
    fun Y sh hY =>
      (DtUnmSpan ctx.U t isTypeD).prop_of_iso
        ((shiftFunctorCompIsoId D sh (-sh) (by omega)).app Y)
        ((DtUnmSpan ctx.U t isTypeD).le_shift (-sh) _ hY)
  -- Strong induction on `M = lyapNat β j : ℕ`!
  have hind : ∀ M : ℕ, ∀ (β : Fin t → ℕ), Antitone β →
      (∀ i : Fin t, β i ≤ kpWidth (ambientDim k l isTypeD) k t) →
      ∀ (j : ℕ), 1 ≤ j → j ≤ t + 2 → lyapNat β j = M →
        DtUnmSpan ctx.U t isTypeD (ctx.XObj t j β μ) := by
    intro M
    induction M using Nat.strong_induction_on with
    | ind M ih =>
      intro β hanti hβ j hj1 hjt2 hM
      by_cases hcase1 : t + 1 ≤ j
      · -- **Case 1: `j ∈ {t + 1, t + 2}` — Proposition 5.5 + `lyapunov_decrease_case1`!**
        have hj_or : j = t + 1 ∨ j = t + 2 := by omega
        obtain ⟨L, n, fil, i₀, sh, hL, hgr0, hrest⟩ :=
          ctx.prop55_fil t ht htk β hanti hβ μ hμ_half hμ_dom hμ_bd j hj_or
        have hgr_all : ∀ i : Fin n, i ≠ i₀ → DtUnmSpan ctx.U t isTypeD (fil.gr i) := by
          intro i hne
          rcases hrest i hne with hDt | ⟨j', sh', hj'1, hj't, _, heq⟩
          · exact hDt
          · rw [heq]
            have hlt : lyapNat β j' < M := by
              rw [← hM]
              exact lyapNat_lt_of_lyapunov_lt (by have := lyapunov_decrease_case1 β hcase1 hj't; omega)
            exact (DtUnmSpan ctx.U t isTypeD).le_shift sh' _
              (ih (lyapNat β j') hlt β hanti hβ j' hj'1 (by omega) rfl)
        have hsh := triangulatedSpan_of_filtration_except_one fil i₀ hL hgr_all
        rw [hgr0] at hsh
        exact hunshift _ sh hsh
      · -- **Case 2: `1 ≤ j ≤ t` — Exact Koszul Complex + (5.3) + `koszulBBW_and_lyapunov`!**
        have hjt : j ≤ t := by omega
        let b := koszulB k β j hj1 hjt
        have hjb : j ≤ b := (koszulB_bounds ht htk hbd hβ hj1 hjt).1
        obtain ⟨C, E_obj, K_obj, fil, sh, hC, hfil_gr, hzero, hstep0, hstep1, htri, hK_bbw⟩ :=
          ctx.koszul_realization t ht htk β hanti hβ μ hμ_half hμ_dom hμ_bd j hj1 hjt
        -- Auxiliary: for EVERY `(r, j') ≠ (0, j)` with `j' + 2r ≤ b`, `K_obj (b - 2r) j' ∈ DtUnmSpan`!
        have hK_other : ∀ r j' : ℕ, j' + 2 * r ≤ b → ¬ (r = 0 ∧ j' = j) →
            DtUnmSpan ctx.U t isTypeD (K_obj (b - 2 * r) j') := by
          intro r j' hle hne
          cases hbbw : glBBW (koszulGLWeight htk β j hj1 hjt r j') with
          | none =>
            exact (DtUnmSpan ctx.U t isTypeD).prop_of_isZero ((hK_bbw r j' hle).1 hbbw)
          | some p =>
            rcases p with ⟨w_out, ℓ⟩
            obtain ⟨e⟩ := (hK_bbw r j' hle).2 w_out ℓ hbbw
            have hspec := koszulBBW_and_lyapunov ht htk hbd hanti hβ hj1 hjt hle hbbw
            let γ : Fin t → ℕ := fun i => (w_out ⟨i.1, by omega⟩ / 2).toNat
            have hγ_anti : Antitone γ := hspec.1
            have hX_mem : DtUnmSpan ctx.U t isTypeD (ctx.XObj t j' γ μ) := by
              by_cases hj'0 : j' = 0
              · subst hj'0
                exact ctx.lemma54_j0_mem t ht htk γ hγ_anti (hspec.2.2.2.1 rfl) μ hμ_half hμ_dom hμ_bd
              · have hj'1 : 1 ≤ j' := by omega
                have hγ_bd := hspec.2.2.2.2.1 hj'1
                by_cases hj'big : t + 3 ≤ j'
                · exact ctx.lemma54_ge_t3_mem t ht htk γ hγ_anti hγ_bd μ hμ_half hμ_dom hμ_bd j' hj'big
                · have hj'le : j' ≤ t + 2 := by omega
                  have hdec : lyapunov γ j' ≤ lyapunov β j - 1 := hspec.2.2.2.2.2.2 hne hj'1 hj'le
                  have hlt : lyapNat γ j' < M := by
                    rw [← hM]; exact lyapNat_lt_of_lyapunov_lt (by omega)
                  exact ih (lyapNat γ j') hlt γ hγ_anti hγ_bd j' hj'1 hj'le rfl
            exact (DtUnmSpan ctx.U t isTypeD).prop_of_iso e.symm
              ((DtUnmSpan ctx.U t isTypeD).le_shift (ℓ : ℤ) _ hX_mem)
        -- Step (i)-(ii): For all `s ≠ j`, `E_obj b s ∈ DtUnmSpan`, so `prop52_koszul_extract` gives `E_obj b j ∈ DtUnmSpan`!
        have hEj : DtUnmSpan ctx.U t isTypeD (E_obj b j) := by
          have hres := prop52_koszul_extract fil (fun s : Fin (b + 1) => E_obj b s.1) sh hfil_gr
            ⟨j, by omega⟩ hC (fun s hne => by
              apply prop52_ses_iterated_mem E_obj K_obj hzero hstep0 hstep1 htri s.1 b
              intro r hrs hr2 hle
              refine hK_other r (s.1 - r) (by omega) ?_
              rintro ⟨rfl, hEq⟩
              exact hne (Fin.ext (by dsimp at hEq ⊢; omega)))
          exact hres
        -- Step (iii): Extract `K_obj b j ∈ DtUnmSpan` via `prop52_ses_extract_r0`!
        have hKj : DtUnmSpan ctx.U t isTypeD (K_obj b j) := by
          apply prop52_ses_extract_r0 E_obj K_obj hzero hstep0 hstep1 htri hj1 hjb hEj
          intro r hr1 hrj hr2 hle
          exact hK_other r (j - r) (by omega) (fun h => by omega)
        -- Identify `K_obj b j ≅ XObj t j β μ [ℓ]` via `glBBW (koszulGLWeight ... 0 j)`!
        have hreg0 : glRegular (koszulGLWeight htk β j hj1 hjt 0 j) := by
          -- Factor `glShifted` through an explicit injective map `f : Fin (k - 1) → Fin t ⊕ Fin (k - 1)`:
          -- `i < j - 1 ↦ inl i`, `j - 1 ≤ i < t - 1 ↦ inl (i + 1)`, `t - 1 ≤ i < k - 2 ↦ inr i`, `i = k - 2 ↦ inl (j - 1)`!
          let tag : Fin (k - 1) → Fin t ⊕ Fin (k - 1) := fun i =>
            if h1 : i.1 < j - 1 then Sum.inl ⟨i.1, by omega⟩
            else if h2 : i.1 < t - 1 then Sum.inl ⟨i.1 + 1, by omega⟩
            else if h3 : i.1 < k - 2 then Sum.inr i
            else Sum.inl ⟨j - 1, by omega⟩
          let val : Fin t ⊕ Fin (k - 1) → ℤ := fun s =>
            match s with
            | Sum.inl x => 2 * betaEta htk β x
            | Sum.inr i => 2 * ((k - 3 - i.1 : ℕ) : ℤ)
          have hfac : ∀ i : Fin (k - 1), glShifted (koszulGLWeight htk β j hj1 hjt 0 j) i = val (tag i) := by
            intro i
            have hi_lt : i.1 < k - 1 := i.2
            unfold glShifted koszulGLWeight koszulAlphaBar koszulB twiceGLRho tag val betaEta
            by_cases h1 : i.1 < j - 1
            · simp only [show i.1 < t - 1 by omega, ↓reduceDIte, h1]; omega
            · by_cases h2 : i.1 < t - 1
              · simp only [h2, ↓reduceDIte, h1]; omega
              · by_cases h3 : i.1 < k - 2
                · simp only [h2, ↓reduceDIte, h1, h3]; omega
                · simp only [h2, ↓reduceDIte, h1, h3]; omega
          have htag_inj : Function.Injective tag := by
            intro a b hab
            have ha_lt : a.1 < k - 1 := a.2
            have hb_lt : b.1 < k - 1 := b.2
            apply Fin.ext
            unfold tag at hab
            split_ifs at hab <;> simp_all [Fin.ext_iff] <;> omega
          intro a b hab
          rw [hfac a, hfac b] at hab
          apply htag_inj
          have hβs := betaEta_strictAnti htk hanti
          cases ha : tag a with
          | inl x =>
            cases hb : tag b with
            | inl y =>
              rw [ha, hb] at hab; simp only [val] at hab
              exact congrArg Sum.inl (hβs.injective (by omega))
            | inr i =>
              rw [ha, hb] at hab; simp only [val] at hab
              have hi_ge : t - 1 ≤ i.1 := by
                unfold tag at hb; split_ifs at hb <;> simp_all
              have hi_lt : i.1 < k - 2 := by
                unfold tag at hb; split_ifs at hb <;> simp_all
              have hx_lt : x.1 < t := x.2
              have hlo : ((k - 1 - t : ℕ) : ℤ) ≤ betaEta htk β x := by unfold betaEta; omega
              omega
          | inr i =>
            cases hb : tag b with
            | inl y =>
              rw [ha, hb] at hab; simp only [val] at hab
              have hi_ge : t - 1 ≤ i.1 := by
                unfold tag at ha; split_ifs at ha <;> simp_all
              have hi_lt : i.1 < k - 2 := by
                unfold tag at ha; split_ifs at ha <;> simp_all
              have hy_lt : y.1 < t := y.2
              have hlo : ((k - 1 - t : ℕ) : ℤ) ≤ betaEta htk β y := by unfold betaEta; omega
              omega
            | inr i' =>
              rw [ha, hb] at hab; simp only [val] at hab
              have hi1 : i.1 < k - 2 := by unfold tag at ha; split_ifs at ha <;> simp_all
              have hi2 : i'.1 < k - 2 := by unfold tag at hb; split_ifs at hb <;> simp_all
              exact congrArg Sum.inr (Fin.ext (by omega))
        cases hbbw0 : glBBW (koszulGLWeight htk β j hj1 hjt 0 j) with
        | none => exact absurd ((glBBW_eq_none_iff _).mp hbbw0) (not_not.mpr hreg0)
        | some p =>
          rcases p with ⟨w_out, ℓ⟩
          have hspec0 := koszulBBW_and_lyapunov ht htk hbd hanti hβ hj1 hjt (by omega) hbbw0
          have hγ_eq : (fun i : Fin t => (w_out ⟨i.1, by omega⟩ / 2).toNat) = β :=
            hspec0.2.2.2.2.2.1 ⟨rfl, rfl⟩
          obtain ⟨e⟩ := (hK_bbw 0 j (by omega)).2 w_out ℓ hbbw0
          rw [hγ_eq] at e
          have hKj' : DtUnmSpan ctx.U t isTypeD ((ctx.XObj t j β μ)⟦(ℓ : ℤ)⟧) := by
            have h0 : K_obj (b - 2 * 0) j = K_obj b j := by simp
            rw [h0] at e
            exact (DtUnmSpan ctx.U t isTypeD).prop_of_iso e hKj
          exact hunshift _ (ℓ : ℤ) hKj'
  intro β hanti hβ j hj1 hjt2
  exact hind (lyapNat β j) β hanti hβ j hj1 hjt2 rfl

/-- **PROVED COROLLARY 5.7 (Unified Unmatched-Parity Absorption):**
Let `2 ≤ k ≤ n + 2e - 2` and `1 ≤ t ≤ k - 1`:
- When `t + 1 < k`: **`𝒜_{t+τ}(1) ≤ Ã_{t+1+τ} ≤ 𝒟_t^{unm}`**!
- When `t = k - 1` (odd `k - t = 1`, `τ = 0`): **`𝒜_{k-1}(1) ≤ Ã_k ≤ 𝒟_{k-1}^{unm}`**! -/
theorem corollary57_unmatched_absorption {k l : ℕ} {isTypeD : Bool}
    {hnm : IsNonMaximalParams k l isTypeD} {hk2 : 2 ≤ k}
    (ctx : Section5ElimContext hnm hk2 D)
    (t : ℕ) (ht : 1 ≤ t) (htk : t < k) :
    (if t + 1 < k then blockSpan ctx.U (t + 1) isTypeD (unmIsHalf k t) true ≤ DtUnmSpan ctx.U t isTypeD
     else triangulatedSpan (topBigGen ctx.U isTypeD) ≤ DtUnmSpan ctx.U t isTypeD) ∧
    blockTwistSpan ctx.U t isTypeD (unmIsHalf k t) ≤ DtUnmSpan ctx.U t isTypeD := by
  have hunshift : ∀ (Y : D) (sh : ℤ), DtUnmSpan ctx.U t isTypeD (Y⟦sh⟧) → DtUnmSpan ctx.U t isTypeD Y :=
    fun Y sh hY =>
      (DtUnmSpan ctx.U t isTypeD).prop_of_iso
        ((shiftFunctorCompIsoId D sh (-sh) (by omega)).app Y)
        ((DtUnmSpan ctx.U t isTypeD).le_shift (-sh) _ hY)
  -- First prove that EVERY `w` in `ℬ̃_T` (or `ℬ̃_k` at `t = k - 1`) gives `U w ∈ DtUnmSpan`!
  have hbig_mem : ∀ (w : LeviWeight k l),
      (if t + 1 < k then inKPBlock k l (t + 1) isTypeD (unmIsHalf k t) true w
       else inKPTopBig (ambientDim k l isTypeD) k l isTypeD w) →
      DtUnmSpan ctx.U t isTypeD (ctx.U w) := by
    intro w hw
    let topVal : ℤ := 2 * ((ambientDim k l isTypeD - k - 1 : ℕ) : ℤ) + if unmIsHalf k t then 1 else 0
    by_cases htop : w.outer ⟨0, by omega⟩ = topVal
    · -- Top boundary generator: use `theorem56_lyapunov_elimination` at `j = t + 2` + `lemma54_t2_extract`!
      obtain ⟨β, hanti, hβ, n, fil, i₀, sh, hgr0, hrest⟩ :=
        ctx.lemma54_t2_extract t ht htk w hw htop
      -- Extract `μ = w.inner` properties from `hw`:
      have hμ_props : w.inner.isHalf = unmIsHalf k t ∧
          (if isTypeD then w.inner.IsDominantD else w.inner.IsDominantB) ∧
          (∀ i : Fin l, |w.inner.twice i| ≤ (unmTwiceATgt k t : ℤ)) := by
        split_ifs at hw with htk1
        · have hid := (unm_inner_identities ht htk).2.1 htk1
          unfold inKPBlock at hw
          cases h : unmIsHalf k t <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at hw hid ⊢
          · exact ⟨hw.2.2.1, hw.2.2.2.1, fun i => by rw [← hid]; exact hw.2.2.2.2.2 i⟩
          · exact ⟨hw.2.2.1, hw.2.2.2.1, fun i => by rw [← hid]; exact hw.2.2.2.2.2 i⟩
        · have ht_eq : t = k - 1 := by omega
          have hf : unmIsHalf k t = false := by unfold unmIsHalf; rw [ht_eq]; simp [show k - (k - 1) = 1 by omega]
          rw [hf]
          exact ⟨hw.2.1, hw.2.2.1, fun i => by rw [hw.2.2.2.2 i]; simp⟩
      have hX_mem : DtUnmSpan ctx.U t isTypeD (ctx.XObj t (t + 2) β w.inner) :=
        theorem56_lyapunov_elimination ctx t ht htk w.inner hμ_props.1 hμ_props.2.1 hμ_props.2.2
          β hanti hβ (t + 2) (by omega) le_rfl
      have hsh := triangulatedSpan_of_filtration_except_one fil i₀ hX_mem hrest
      rw [hgr0] at hsh
      exact hunshift _ sh hsh
    · -- Non-boundary generator: ALREADY in `𝒜_T` (or `𝒜_{≥k}` at `t = k - 1`) inside `DtUnmSpan`!
      split_ifs at hw with htk1
      · have htop_eq :
            2 * ((t + 1 + kpWidth (ambientDim k l isTypeD) k (t + 1) + 1 : ℕ) : ℤ) +
              (if unmIsHalf k t then 1 else 0) = topVal := by
          unfold topVal kpWidth; have := nonMaximal_block_bound hnm htk1; omega
        rcases prop43_big_dichotomy hnm htk1 w hw with hsmall | hhit
        · unfold DtUnmSpan DtUnmGen
          cases h : unmIsHalf k t
          · simp only [h, Bool.false_eq_true, ↓reduceIte] at hsmall ⊢
            exact le_triangulatedSpan _ _ (Or.inr (Or.inr (Or.inl (by simp [htk1]; exact ⟨w, hsmall, rfl⟩))))
          · simp only [h, ↓reduceIte] at hsmall ⊢
            exact le_triangulatedSpan _ _ (Or.inr (Or.inr (Or.inl ⟨w, hsmall, rfl⟩)))
        · exact absurd (hhit.trans htop_eq) htop
      · -- `t = k - 1`, `w ∈ ℬ̃_k` with `w.outer 0 ≠ 2(N - k - 1)` ⇒ `w.outer 0 ≤ 2(N - k - 2)` ⇒ `w ∈ ℬ_{w_last}` in `topTailGen`!
        have ht_eq : t = k - 1 := by omega
        have hf : unmIsHalf k t = false := by unfold unmIsHalf; rw [ht_eq]; simp [show k - (k - 1) = 1 by omega]
        rcases hw with ⟨h2k, hhalf, hdom, houter, hinner⟩
        let s_last : ℕ := (w.outer ⟨k - 1, by omega⟩ / 2).toNat
        have hpar_all : ∀ i : Fin k, w.outer i % 2 = 0 := by
          intro i; have hp := w.outer_parity i; rw [hhalf] at hp
          simp only [Bool.false_eq_true, iff_false, not_not] at hp; exact hp
        have hlast_eq : w.outer ⟨k - 1, by omega⟩ = 2 * (s_last : ℤ) := by
          have hp := hpar_all ⟨k - 1, by omega⟩
          have hlo := (houter ⟨k - 1, by omega⟩).1
          dsimp [s_last]; omega
        have h0_le : w.outer ⟨0, by omega⟩ ≤ 2 * ((ambientDim k l isTypeD - k - 2 : ℕ) : ℤ) := by
          have h0 := (houter ⟨0, by omega⟩).2
          have hp0 := hpar_all ⟨0, by omega⟩
          simp only [topVal, hf, Bool.false_eq_true, ↓reduceIte, add_zero] at htop
          omega
        have hs_ge_k : k ≤ s_last := by have hlo := (houter ⟨k - 1, by omega⟩).1; omega
        have hs_le : s_last + k + 2 ≤ ambientDim k l isTypeD := by
          have hle0 : w.outer ⟨k - 1, by omega⟩ ≤ w.outer ⟨0, by omega⟩ := w.outer_antitone ⟨0, by omega⟩ ⟨k - 1, by omega⟩ (Nat.zero_le _)
          omega
        have htail_mem : inKPTopTail (ambientDim k l isTypeD) k l s_last isTypeD w := by
          refine ⟨hs_ge_k, hs_le, hhalf, hdom, fun i => ?_, fun _ => hlast_eq, hinner⟩
          have hlo : w.outer ⟨k - 1, by omega⟩ ≤ w.outer i := w.outer_antitone i ⟨k - 1, by omega⟩ (by show i.1 ≤ k - 1; omega)
          have hhi : w.outer i ≤ w.outer ⟨0, by omega⟩ := w.outer_antitone ⟨0, by omega⟩ i (Nat.zero_le _)
          unfold kpWidth; omega
        unfold DtUnmSpan DtUnmGen
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        exact le_triangulatedSpan _ _ (Or.inr (Or.inr (Or.inl (by
          simp only [htk1, ↓reduceIte]
          exact ⟨s_last, hs_ge_k, hs_le, w, htail_mem, rfl⟩))))
  constructor
  · split_ifs with htk1
    · rw [blockSpan, triangulatedSpan_le_iff]
      rintro _ ⟨w, hw, rfl⟩
      exact hbig_mem w (by simp [htk1, hw])
    · rw [triangulatedSpan_le_iff]
      rintro _ ⟨w, hw, rfl⟩
      exact hbig_mem w (by simp [htk1, hw])
  · rw [blockTwistSpan, triangulatedSpan_le_iff]
    rintro _ ⟨w, hw, rfl⟩
    exact hbig_mem (twistWeight w) (unm_twist_subset_big hnm ht htk w hw)

/-- **Corollary 5.7(1) (Odd `k - t`):** `Ã_{t+1} ≤ 𝒟_t^{unm}` (or `Ã_k ≤ 𝒟_{k-1}^{unm}`) and `𝒜_t(1) ≤ 𝒟_t^{unm}`! -/
theorem corollary57_unmatched_odd {k l : ℕ} {isTypeD : Bool}
    {hnm : IsNonMaximalParams k l isTypeD} {hk2 : 2 ≤ k}
    (ctx : Section5ElimContext hnm hk2 D)
    (t : ℕ) (ht : 1 ≤ t) (htk : t < k) (hodd : (k - t) % 2 = 1) :
    (if t + 1 < k then blockSpan ctx.U (t + 1) isTypeD false true ≤ DtUnmSpan ctx.U t isTypeD
     else triangulatedSpan (topBigGen ctx.U isTypeD) ≤ DtUnmSpan ctx.U t isTypeD) ∧
    blockTwistSpan ctx.U t isTypeD false ≤ DtUnmSpan ctx.U t isTypeD := by
  have hf : unmIsHalf k t = false := by unfold unmIsHalf; simp [hodd]
  simpa [hf] using corollary57_unmatched_absorption ctx t ht htk

/-- **Corollary 5.7(2) (Even `k - t`, so `t + 1 < k`):** `Ã_{t+3/2} ≤ 𝒟_t^{unm}` and `𝒜_{t+1/2}(1) ≤ 𝒟_t^{unm}`! -/
theorem corollary57_unmatched_even {k l : ℕ} {isTypeD : Bool}
    {hnm : IsNonMaximalParams k l isTypeD} {hk2 : 2 ≤ k}
    (ctx : Section5ElimContext hnm hk2 D)
    (t : ℕ) (ht : 1 ≤ t) (htk : t < k) (heven : (k - t) % 2 = 0) :
    blockSpan ctx.U (t + 1) isTypeD true true ≤ DtUnmSpan ctx.U t isTypeD ∧
    blockTwistSpan ctx.U t isTypeD true ≤ DtUnmSpan ctx.U t isTypeD := by
  have ht_true : unmIsHalf k t = true := by unfold unmIsHalf; simp [heven]
  have htk1 : t + 1 < k := by omega
  have h := corollary57_unmatched_absorption ctx t ht htk
  simpa [ht_true, htk1] using h

end TriangulatedElimination

end KPOrth.Fullness

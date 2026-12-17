-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KPOrth.Defs.Young
public import KPOrth.Defs.Weights
public import KPOrth.Defs.Lyapunov
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Algebra.Order.Group.Abs

/-!
# Elementary arithmetic rows

Proofs of the sign identities, block-parameter identities, purity margins and weight bounds of
`KPOrth.Paper.Statements` that reduce to integer and rational arithmetic.
-/

@[expose] public section

namespace KPOrth

open Finset

/-! ## Signs -/

theorem lemma_2_3_chirality_proof (n k t : ℕ) (hk : k ≤ n) :
    (-1 : ℤ) ^ t * (-1) ^ (n - k + t) = (-1) ^ (n - k) := by
  rw [pow_add, mul_left_comm, ← pow_add, ← two_mul, pow_mul]
  norm_num

theorem sec_2_3_relative_chirality_proof (n m : ℕ) (hm : m ≤ n) :
    (-1 : ℤ) ^ n * (-1) ^ (n - m) = (-1) ^ m := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_sub_cancel_left, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-! ## Block parameters -/

theorem sec_2_4_two_a_bounds_proof (k t : ℕ) (ht : t < k) :
    (2 * aInt k t ≤ ((k - t : ℕ) : ℚ) ∧ (2 * aInt k t = ((k - t : ℕ) : ℚ) ↔ Even (k - t))) ∧
    (2 * aHalf k t ≤ ((k - t : ℕ) : ℚ) ∧ (2 * aHalf k t = ((k - t : ℕ) : ℚ) ↔ Odd (k - t))) := by
  unfold aInt aHalf
  obtain ⟨m, hm⟩ : ∃ m, k - t = m := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  rw [hm, Nat.even_iff, Nat.odd_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact_mod_cast (show 2 * (m / 2) ≤ m by omega)
  · rw [show (2 : ℚ) * ((m / 2 : ℕ) : ℚ) = ((2 * (m / 2) : ℕ) : ℚ) by push_cast; ring,
      Nat.cast_inj]
    omega
  · have h : 2 * ((m - 1) / 2) + 1 ≤ m := by omega
    have h' : ((2 * ((m - 1) / 2) + 1 : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast h
    push_cast at h'
    linarith
  · rw [show (2 : ℚ) * ((((m - 1) / 2 : ℕ) : ℚ) + 1 / 2) = ((2 * ((m - 1) / 2) + 1 : ℕ) : ℚ) by
      push_cast; ring, Nat.cast_inj]
    omega

/-- Cast a natural-number equation `x + y = z` (with a floor term) to `ℚ`. -/
theorem h1_cast_eq {x y : ℕ} (h : x = y) : (x : ℚ) = (y : ℚ) := by
  exact_mod_cast h

theorem block_param_identities_proof (k t : ℕ) (hk : 2 ≤ k) (ht : t < k) :
    aInt k 1 + 1 / 2 = aHalf k 0 ∧ aHalf k 1 + 1 / 2 = aInt k 0 ∧
    (Odd k → aInt k 0 = aInt k 1) ∧ (Even k → aHalf k 0 = aHalf k 1) ∧
    (Odd (k - t) →
      aInt k (t + 1) = aInt k t ∧ aInt k t = ((k : ℚ) - t - 1) / 2 ∧
      (1 ≤ t → aInt k (t - 1) = aInt k t + 1)) ∧
    (Even (k - t) →
      aHalf k (t + 1) = aHalf k t ∧ aHalf k t = ((k : ℚ) - t - 1) / 2 ∧
      (1 ≤ t → aHalf k (t - 1) = aHalf k t + 1)) := by
  unfold aInt aHalf
  simp only [Nat.even_iff, Nat.odd_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (k - 0 - 1) / 2 = (k - 1) / 2 by omega]
  · have h := h1_cast_eq (show (k - 1 - 1) / 2 + 1 = (k - 0) / 2 by omega)
    push_cast at h
    linarith
  · intro hodd
    rw [show (k - 0) / 2 = (k - 1) / 2 by omega]
  · intro hev
    rw [show (k - 0 - 1) / 2 = (k - 1 - 1) / 2 by omega]
  · intro hodd
    refine ⟨?_, ?_, ?_⟩
    · rw [show (k - (t + 1)) / 2 = (k - t) / 2 by omega]
    · have h := h1_cast_eq (show 2 * ((k - t) / 2) + t + 1 = k by omega)
      push_cast at h
      linarith
    · intro ht1
      have h := h1_cast_eq (show (k - (t - 1)) / 2 = (k - t) / 2 + 1 by omega)
      push_cast at h
      linarith
  · intro hev
    refine ⟨?_, ?_, ?_⟩
    · rw [show (k - (t + 1) - 1) / 2 = (k - t - 1) / 2 by omega]
    · have h := h1_cast_eq (show 2 * ((k - t - 1) / 2) + t + 2 = k by omega)
      push_cast at h
      linarith
    · intro ht1
      have h := h1_cast_eq (show (k - (t - 1) - 1) / 2 = (k - t - 1) / 2 + 1 by omega)
      push_cast at h
      linarith

theorem sec_4_3_wt_bounds_proof (n N k t : ℕ) (e : ℚ) (he : e = 0 ∨ e = 1 / 2)
    (hN : (N : ℚ) = 2 * n + 2 * e) (hk : (k : ℚ) ≤ n + 2 * e - 2) (ht : t < k) :
    (N : ℤ) - 2 * k - 1 ≤ wt N k t ∧ 2 ≤ wt N k t ∧
    (1 ≤ t → wt N k t + k - 1 = (N : ℤ) - 3 - t ∧ (N : ℤ) - 3 - t ≤ (N : ℤ) - 4) := by
  unfold wt
  rcases he with rfl | rfl
  · have h1 : N = 2 * n := by
      have h : (N : ℚ) = ((2 * n : ℕ) : ℚ) := by push_cast; linarith
      exact_mod_cast h
    have h2 : k + 2 ≤ n := by
      have h : ((k + 2 : ℕ) : ℚ) ≤ (n : ℚ) := by push_cast; linarith
      exact_mod_cast h
    omega
  · have h1 : N = 2 * n + 1 := by
      have h : (N : ℚ) = ((2 * n + 1 : ℕ) : ℚ) := by push_cast; linarith
      exact_mod_cast h
    have h2 : k + 1 ≤ n := by
      have h : ((k + 1 : ℕ) : ℚ) ≤ (n : ℚ) := by push_cast; linarith
      exact_mod_cast h
    omega

/-! ## Section 3: purity -/

theorem eq_3_4_purity_margin_proof (N k t : ℕ) (ht : t < k) :
    1 ≤ 2 * aInt k t + N - 2 * k - (wt N k t : ℚ) ∧
    1 ≤ 2 * aHalf k t + N - 2 * k - (wt N k t : ℚ) ∧
    (Even (k - t) → 2 * aInt k t + N - 2 * k - ((wt N k t : ℚ) + 1) = 1) ∧
    (Odd (k - t) → 2 * aHalf k t + N - 2 * k - ((wt N k t : ℚ) + 1) = 1) := by
  unfold aInt aHalf wt
  simp only [Nat.even_iff, Nat.odd_iff]
  push_cast
  have g1 : (k : ℚ) ≤ 2 * (((k - t) / 2 : ℕ) : ℚ) + 1 + t := by
    exact_mod_cast (show k ≤ 2 * ((k - t) / 2) + 1 + t by omega)
  have g2 : (k : ℚ) ≤ 2 * (((k - t - 1) / 2 : ℕ) : ℚ) + 2 + t := by
    exact_mod_cast (show k ≤ 2 * ((k - t - 1) / 2) + 2 + t by omega)
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · intro hev
    have g3 : (k : ℚ) = 2 * (((k - t) / 2 : ℕ) : ℚ) + t := by
      exact_mod_cast (show k = 2 * ((k - t) / 2) + t by omega)
    linarith
  · intro hodd
    have g3 : (k : ℚ) = 2 * (((k - t - 1) / 2 : ℕ) : ℚ) + 1 + t := by
      exact_mod_cast (show k = 2 * ((k - t - 1) / 2) + 1 + t by omega)
    linarith

theorem thm_1_1_top_tail_margin_proof (N k t : ℕ) (hkt : k ≤ t) :
    ((N : ℤ) - 2 * k) - ((N : ℤ) - k - 2 - t) = (t : ℤ) - k + 2 ∧ 2 ≤ (t : ℤ) - k + 2 := by
  omega

theorem lemma_3_1_collision_proof (t m : ℕ) (ε γt : ℚ) (hε : ε = 0 ∨ ε = 1 / 2)
    (hint : ∃ z : ℤ, γt = z + ε) (hlow : ε - m ≤ γt) :
    (γt < ε → ∃ i : ℕ, i < m ∧ (t : ℚ) - 1 - γt = t - ε + i) ∧
    (ε ≤ γt → (t : ℚ) - 1 - γt < t - ε) := by
  obtain ⟨z, hz⟩ := hint
  refine ⟨fun hlt => ?_, fun hge => by linarith⟩
  have hzneg : z < 0 := by
    have h : (z : ℚ) < 0 := by linarith
    exact_mod_cast h
  have hzlow : -(m : ℤ) ≤ z := by
    have h : (-(m : ℤ) : ℚ) ≤ (z : ℚ) := by push_cast; linarith
    exact_mod_cast h
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = -1 - z := ⟨(-1 - z).toNat, by omega⟩
  refine ⟨i, by omega, ?_⟩
  have hiq : (i : ℚ) = -1 - z := by exact_mod_cast hi
  rw [hiq, hz]
  ring

/-! ## Section 4: the orthogonal Clifford-staircase filtration -/

theorem thm_4_1_2_endpoints_proof (N m l : ℕ) (e a : ℚ) (he : e = 0 ∨ e = 1 / 2)
    (hN : (N : ℚ) = 2 * (l + m) + 2 * e) (ha : (m : ℚ) = 2 * a) :
    (a - 1 - (((N : ℚ) - m - 1) - 2)) + (l - 1 + e) = -(a + (l - 1 + e)) ∧
    ((N : ℚ) - 2 * m - 2 = 2 * l - 2 + 2 * e) ∧
    ((((N : ℚ) - m - 1) - 2) - ((N : ℚ) - 2 * m - 2) = (m : ℚ) - 1) ∧
    ∀ j : ℕ, (j : ℚ) + 3 ≤ (N : ℚ) - m - 1 →
      |a - 1 - j + (l - 1 + e)| ≤ (l - 1 + e) + a - 1 := by
  refine ⟨by linarith, by linarith, by ring, fun j hj => ?_⟩
  have hj0 : (0 : ℚ) ≤ j := by positivity
  rw [abs_le]
  constructor <;> linarith

theorem thm_4_1_3_collision_proof (N k t l : ℕ) (e a : ℚ) (hkt : t ≤ k) :
    (∀ j : ℕ, (a - 1 - j) + ((l : ℚ) - 1 + e) = a + ((l : ℚ) - (j + 2) + e)) ∧
    ((((N : ℚ) - (k - t) - 1) - 2) - t = (N : ℚ) - k - 3) ∧
    ((((N : ℚ) - (k - t) - 1) - 2) - (t - 1) = (N : ℚ) - k - 2) := by
  refine ⟨fun j => by ring, by ring, by ring⟩

/-! ## Section 5: Koszul–Clifford elimination -/

theorem lemma_5_4_weight_bounds_proof (N k t j : ℕ) (τ : ℚ) (aa : ℕ) :
    ((t + 3 ≤ j → aa + j ≤ N → (aa : ℚ) - k + t + 1 + τ ≤ (N : ℚ) - k - 2 + τ) ∧
     (aa + t + 2 ≤ N → (aa : ℚ) - k + t + 1 + τ ≤ (N : ℚ) - k - 1 + τ ∧
       ((aa : ℚ) - k + t + 1 + τ = (N : ℚ) - k - 1 + τ ↔ aa + t + 2 = N)) ∧
     (aa + t + 2 = N → -(aa : ℤ) + k - 1 = -(wt N k t + 1))) := by
  refine ⟨fun htj haj => ?_, fun hle => ⟨?_, ?_⟩, fun heq => ?_⟩
  · have h : ((aa + t + 3 : ℕ) : ℚ) ≤ (N : ℚ) := by exact_mod_cast (by omega : aa + t + 3 ≤ N)
    push_cast at h
    linarith
  · have h : ((aa + t + 2 : ℕ) : ℚ) ≤ (N : ℚ) := by exact_mod_cast hle
    push_cast at h
    linarith
  · constructor
    · intro h
      have h' : ((aa + t + 2 : ℕ) : ℚ) = (N : ℚ) := by push_cast; linarith
      exact_mod_cast h'
    · intro h
      have h' : ((aa + t + 2 : ℕ) : ℚ) = (N : ℚ) := by exact_mod_cast h
      push_cast at h'
      linarith
  · unfold wt
    omega

theorem thm_5_6_case1_proof (t : ℕ) (β : Fin t → ℤ) (j j' : ℤ) (hj : j = t + 1 ∨ j = t + 2)
    (hj'1 : 1 ≤ j') (hj't : j' ≤ t) :
    lyap t β j' + 1 ≤ lyap t β j := by
  unfold lyap
  have h1 : max 0 ((t : ℤ) + 1 - j) = 0 := max_eq_left (by omega)
  have h2 : max 0 ((t : ℤ) + 1 - j') = (t : ℤ) + 1 - j' := max_eq_right (by omega)
  rw [h1, h2]
  have hx : 1 ≤ (t : ℤ) + 1 - j' := by omega
  have h3 : 1 ≤ ((t : ℤ) + 1 - j') ^ 2 := by nlinarith
  linarith

/-- `w ≥ 0` whenever `YD_t^w` is inhabited with `t ≥ 1`. -/
theorem h1_w_nonneg {t : ℕ} {w : ℤ} {β : Fin t → ℤ} (hβ : InYD w β) (d : Fin t) : 0 ≤ w :=
  le_trans (hβ.2.1 d) (hβ.2.2 d)

theorem h1_koszulAlpha_nonneg (t : ℕ) (w : ℤ) (β : Fin t → ℤ) (hβ : InYD w β) (d : Fin t)
    (i : Fin t) : 0 ≤ koszulAlpha t β d i := by
  unfold koszulAlpha
  split_ifs with h1 h2
  · linarith [hβ.2.1 i]
  · exact hβ.2.1 _
  · exact le_refl 0

theorem h1_koszulAlpha_le (t : ℕ) (w : ℤ) (β : Fin t → ℤ) (hβ : InYD w β) (d : Fin t)
    (i : Fin t) : koszulAlpha t β d i ≤ w + 1 := by
  unfold koszulAlpha
  split_ifs with h1 h2
  · linarith [hβ.2.2 i]
  · linarith [hβ.2.2 ⟨i.val + 1, h2⟩]
  · linarith [h1_w_nonneg hβ d]

theorem h1_koszulAlpha_antitone (t : ℕ) (w : ℤ) (β : Fin t → ℤ) (hβ : InYD w β) (d : Fin t) :
    Antitone (koszulAlpha t β d) := by
  intro a b hab
  have hmono := hβ.1
  have hnn := hβ.2.1
  rw [Fin.le_def] at hab
  unfold koszulAlpha
  by_cases hb : b < d
  · have ha : a < d := lt_of_le_of_lt (Fin.le_def.mpr hab) hb
    rw [ite_eq_left hb, ite_eq_left ha]
    linarith [hmono (Fin.le_def.mpr hab)]
  · rw [ite_eq_right hb]
    by_cases ha : a < d
    · rw [ite_eq_left ha]
      split_ifs with hb1
      · have hle : a ≤ (⟨b.val + 1, hb1⟩ : Fin t) := by
          rw [Fin.le_def]; simp only; omega
        linarith [hmono hle]
      · linarith [hnn a]
    · rw [ite_eq_right ha]
      split_ifs with hb1 ha1 ha1
      · have hle : (⟨a.val + 1, ha1⟩ : Fin t) ≤ ⟨b.val + 1, hb1⟩ := by
          rw [Fin.le_def]; simp only; omega
        exact hmono hle
      · omega
      · exact hnn _
      · exact le_refl 0

theorem thm_5_6_koszul_params_proof (k t : ℕ) (w : ℤ) (β : Fin t → ℤ) (hβ : InYD w β)
    (d : Fin t) :
    InYD (w + 1) (koszulAlpha t β d) ∧
    (∀ i : Fin t, i.val + 1 = t → koszulAlpha t β d i = 0) ∧
    (∀ i i' : Fin t, i.val + 1 < t → (i'.val = if i.val < d.val then i.val else i.val + 1) →
      koszulAlpha t β d i - 1 + ((k : ℤ) - 2 - i) = etaGL k β i') ∧
    (∀ r j' : ℤ, β d + k - 1 - 2 * r - j' = etaGL k β d + (((d : ℤ) + 1) - j' - 2 * r)) := by
  refine ⟨⟨h1_koszulAlpha_antitone t w β hβ d, h1_koszulAlpha_nonneg t w β hβ d,
    h1_koszulAlpha_le t w β hβ d⟩, ?_, ?_, ?_⟩
  · intro i hi
    unfold koszulAlpha
    have hd := d.isLt
    have hid : ¬ i < d := by rw [Fin.lt_def]; omega
    rw [ite_eq_right hid, dite_eq_right (by omega)]
  · intro i i' hi hi'
    unfold koszulAlpha etaGL
    by_cases hid : i < d
    · have hv : i.val < d.val := Fin.lt_def.mp hid
      rw [ite_eq_left hv] at hi'
      have hii : i' = i := Fin.ext hi'
      rw [ite_eq_left hid, hii]
      ring
    · have hv : ¬ i.val < d.val := fun h => hid (Fin.lt_def.mpr h)
      rw [ite_eq_right hv] at hi'
      have hii : i' = ⟨i.val + 1, hi⟩ := Fin.ext hi'
      rw [ite_eq_right hid, dite_eq_left hi, hii]
      push_cast
      ring
  · intro r j'
    unfold etaGL
    ring

end KPOrth

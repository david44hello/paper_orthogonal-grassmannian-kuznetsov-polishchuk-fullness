-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KPOrth.Defs.Lyapunov
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Theorem 5.6, Case 2: the Lyapunov functional strictly decreases (Section 5.4)

Write `S = {η_i}` and `S' = {η'_i}` for the images of `η = etaGL k β` and `η' = etaGL k γ`, both
strictly decreasing. The weighted sum `∑_i 2(t - i) η_i` is the symmetric function
`Φ(S) = ∑_{x, y ∈ S} max x y + ∑_{x ∈ S} x` of the set `S` (`h3_wsum_image`). Since
`S = R ∪ {η_d}` and `S' = R ∪ {X'}` with `R = S \ {η_d}`, the difference of the weighted sums is
`2 ∑_{i ≠ d} (max X' η_i - max η_d η_i) + 2 (X' - η_d)` (`h3_key`), with no need to locate `X'`
inside `S'`. Each term is bounded using the gaps `η_i - η_d ≥ d - i` (`i < d`) and
`η_d - η_i ≥ i - d` (`i > d`), and the resulting index sums are evaluated in closed form.
-/

@[expose] public section

namespace KPOrth

open Finset

/-! ## The weighted sum as a symmetric function of the image -/

/-- `η = etaGL k β` is strictly decreasing when `β` is weakly decreasing. -/
theorem h3_etaGL_strictAnti (k : ℕ) {t : ℕ} {β : Fin t → ℤ} (hβ : Antitone β) :
    StrictAnti (etaGL k β) := by
  intro i j hij
  have h1 : β j ≤ β i := hβ hij.le
  have h2 : ((i : ℕ) : ℤ) < ((j : ℕ) : ℤ) := by exact_mod_cast hij
  simp only [etaGL]
  linarith

/-- The gap `η_j + (j - i) ≤ η_i` for `i ≤ j`. -/
theorem h3_eta_gap (k : ℕ) {t : ℕ} {β : Fin t → ℤ} (hβ : Antitone β) {i j : Fin t}
    (hij : i ≤ j) : etaGL k β j + ((j : ℤ) - i) ≤ etaGL k β i := by
  have h1 : β j ≤ β i := hβ hij
  simp only [etaGL]
  linarith

/-- For antitone `f`: `∑_i 2(n - i) f_i = ∑_{i,j} max f_i f_j + ∑_i f_i`. -/
theorem h3_wsum : ∀ (n : ℕ) (f : Fin n → ℤ), Antitone f →
    ∑ i, 2 * ((n : ℤ) - i) * f i = ∑ i, ∑ j, max (f i) (f j) + ∑ i, f i
  | 0, f, _ => by simp
  | n + 1, f, hf => by
    have ih := h3_wsum n (fun i => f i.castSucc)
      (fun a b hab => hf (Fin.castSucc_le_castSucc_iff.mpr hab))
    have h1 : ∀ i : Fin n, max (f i.castSucc) (f (Fin.last n)) = f i.castSucc :=
      fun i => max_eq_left (hf (Fin.le_last _))
    have h2 : ∀ i : Fin n, max (f (Fin.last n)) (f i.castSucc) = f i.castSucc :=
      fun i => max_eq_right (hf (Fin.le_last _))
    have h3 : ∑ i : Fin n, 2 * (((n + 1 : ℕ) : ℤ) - ((i.castSucc : Fin (n + 1)) : ℕ)) *
        f i.castSucc = ∑ i : Fin n, 2 * ((n : ℤ) - i) * f i.castSucc +
          2 * ∑ i : Fin n, f i.castSucc := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Fin.val_castSucc]
      push_cast
      ring
    rw [Fin.sum_univ_castSucc, h3, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.sum_univ_castSucc, h1, h2, max_self, Finset.sum_add_distrib, Fin.val_last]
    push_cast
    linarith

/-- The weighted sum of a strictly decreasing `f` is `Φ(image f)`. -/
theorem h3_wsum_image {n : ℕ} (f : Fin n → ℤ) (hf : StrictAnti f) :
    ∑ i, 2 * ((n : ℤ) - i) * f i =
      ∑ x ∈ univ.image f, ∑ y ∈ univ.image f, max x y + ∑ x ∈ univ.image f, x := by
  have hinj : Set.InjOn f ↑(univ : Finset (Fin n)) := hf.injective.injOn
  rw [h3_wsum n f hf.antitone]
  simp only [sum_image hinj]

/-- `Φ(R ∪ {X}) = Φ(R) + 2 ∑_{y ∈ R} max X y + 2X` for `X ∉ R`. -/
theorem h3_phi_insert (X : ℤ) (R : Finset ℤ) (hX : X ∉ R) :
    ∑ x ∈ insert X R, ∑ y ∈ insert X R, max x y + ∑ x ∈ insert X R, x =
      (∑ x ∈ R, ∑ y ∈ R, max x y + ∑ x ∈ R, x) + 2 * ∑ y ∈ R, max X y + 2 * X := by
  simp only [sum_insert hX, max_self, sum_add_distrib]
  have h : ∑ x ∈ R, max x X = ∑ y ∈ R, max X y := sum_congr rfl fun x _ => max_comm x X
  rw [h]
  ring

/-- The change of the weighted sum when `f d` is replaced by `X` in the image. -/
theorem h3_key {t : ℕ} (f g : Fin t → ℤ) (hf : StrictAnti f) (hg : StrictAnti g) (d : Fin t)
    (X : ℤ) (himg : univ.image g = insert X ((univ.image f).erase (f d))) :
    ∑ i, 2 * ((t : ℤ) - i) * g i = ∑ i, 2 * ((t : ℤ) - i) * f i
      + 2 * ∑ i ∈ univ.erase d, (max X (f i) - max (f d) (f i)) + 2 * (X - f d) := by
  have hfd : f d ∈ univ.image f := mem_image_of_mem f (mem_univ d)
  have hS : univ.image f = insert (f d) ((univ.image f).erase (f d)) := (insert_erase hfd).symm
  have hfdR : f d ∉ (univ.image f).erase (f d) := notMem_erase _ _
  have hXR : X ∉ (univ.image f).erase (f d) := by
    intro hX
    have h1 : (univ.image g).card = t := by
      rw [card_image_of_injective _ hg.injective, card_univ, Fintype.card_fin]
    have h2 : ((univ.image f).erase (f d)).card = t - 1 := by
      rw [card_erase_of_mem hfd, card_image_of_injective _ hf.injective, card_univ,
        Fintype.card_fin]
    rw [himg, insert_eq_of_mem hX, h2] at h1
    have := d.pos
    omega
  have hInj : Set.InjOn f ↑(univ.erase d) := hf.injective.injOn
  have hsum : ∀ c : ℤ, ∑ y ∈ (univ.image f).erase (f d), max c y =
      ∑ i ∈ univ.erase d, max c (f i) := fun c => by
    rw [← image_erase hf.injective, sum_image hInj]
  rw [h3_wsum_image g hg, h3_wsum_image f hf, himg]
  conv_rhs => rw [hS]
  rw [h3_phi_insert X _ hXR, h3_phi_insert (f d) _ hfdR, sum_sub_distrib, hsum X, hsum (f d)]
  ring

/-! ## Closed forms for the index sums -/

/-- `2 ∑_{i < d} max(Δ - (d - i), 0) ≤ Δ⁺ (Δ⁺ - 1)`. -/
theorem h3_tri : ∀ (d : ℕ) (Δ : ℤ),
    2 * ∑ i ∈ range d, max (Δ - ((d : ℤ) - i)) 0 ≤ max Δ 0 * (max Δ 0 - 1)
  | 0, Δ => by
    rcases le_or_gt Δ 0 with h | h
    · rw [max_eq_right h]; simp
    · rw [max_eq_left h.le]; simp only [range_zero, sum_empty, mul_zero]; nlinarith
  | d + 1, Δ => by
    have ih := h3_tri d (Δ - 1)
    have hc : ∑ i ∈ range d, max (Δ - (((d + 1 : ℕ) : ℤ) - i)) 0 =
        ∑ i ∈ range d, max (Δ - 1 - ((d : ℤ) - i)) 0 :=
      sum_congr rfl fun i _ => by push_cast; ring_nf
    have hl : max (Δ - (((d + 1 : ℕ) : ℤ) - ((d : ℕ) : ℤ))) 0 = max (Δ - 1) 0 := by
      push_cast; ring_nf
    rw [sum_range_succ, hc, hl]
    rcases le_or_gt Δ 0 with h | h
    · rw [max_eq_right h, max_eq_right (by linarith : Δ - 1 ≤ 0)]
      rw [max_eq_right (by linarith : Δ - 1 ≤ 0)] at ih
      linarith
    · rw [max_eq_left h.le, max_eq_left (by linarith : (0 : ℤ) ≤ Δ - 1)]
      rw [max_eq_left (by linarith : (0 : ℤ) ≤ Δ - 1)] at ih
      nlinarith

/-- `2 ∑_{x < m} min(D, x) = m² - max(m - D, 0)² - min(m, D)` for `D ≥ 0`. -/
theorem h3_minsum : ∀ (m : ℕ) (D : ℤ), 0 ≤ D →
    2 * ∑ x ∈ range m, min D (x : ℤ) = (m : ℤ) ^ 2 - (max ((m : ℤ) - D) 0) ^ 2 - min (m : ℤ) D
  | 0, D, hD => by
    rw [max_eq_right (by push_cast; linarith), min_eq_left (by push_cast; linarith)]
    simp
  | m + 1, D, hD => by
    have ih := h3_minsum m D hD
    rw [sum_range_succ]
    push_cast
    rcases le_or_gt D (m : ℤ) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith), min_eq_right (by linarith)]
      rw [max_eq_left (by linarith), min_eq_right h] at ih
      nlinarith
    · rw [min_eq_right h.le, max_eq_right (by linarith), min_eq_left (by linarith)]
      rw [max_eq_right (by linarith), min_eq_left h.le] at ih
      nlinarith

/-- The index sum of the case `Δ ≥ 0`. -/
theorem h3_sum_pos (n dn : ℕ) (hd : dn < n) (Δ : ℤ) (hΔ : 0 ≤ Δ) :
    2 * ∑ i ∈ range n, (if i < dn then max (Δ - ((dn : ℤ) - i)) 0 else Δ) ≤
      Δ * (Δ - 1) + 2 * ((n : ℤ) - dn) * Δ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = dn + m := ⟨n - dn, by omega⟩
  rw [sum_range_add]
  have h1 : ∑ i ∈ range dn, (if i < dn then max (Δ - ((dn : ℤ) - i)) 0 else Δ) =
      ∑ i ∈ range dn, max (Δ - ((dn : ℤ) - i)) 0 :=
    sum_congr rfl fun i hi => ite_eq_left (mem_range.mp hi)
  have h2 : ∑ x ∈ range m, (if dn + x < dn then max (Δ - ((dn : ℤ) - ((dn + x : ℕ) : ℤ))) 0
      else Δ) = ∑ x ∈ range m, Δ :=
    sum_congr rfl fun x _ => ite_eq_right (by omega)
  have h3 := h3_tri dn Δ
  rw [max_eq_left hΔ] at h3
  rw [h1, h2, sum_const, card_range, nsmul_eq_mul]
  push_cast
  nlinarith

/-- The index sum of the case `Δ < 0` (`D = -Δ`). -/
theorem h3_sum_neg (n dn : ℕ) (hd : dn < n) (D : ℤ) (hD : 0 ≤ D) :
    2 * ∑ i ∈ range n, (if i < dn then (0 : ℤ) else -(min D ((i : ℤ) - dn))) =
      -(((n : ℤ) - dn) ^ 2 - (max ((n : ℤ) - dn - D) 0) ^ 2 - min ((n : ℤ) - dn) D) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = dn + m := ⟨n - dn, by omega⟩
  rw [sum_range_add]
  have h1 : ∑ i ∈ range dn, (if i < dn then (0 : ℤ) else -(min D ((i : ℤ) - dn))) = 0 :=
    sum_eq_zero fun i hi => ite_eq_left (mem_range.mp hi)
  have h2 : ∑ x ∈ range m, (if dn + x < dn then (0 : ℤ)
      else -(min D (((dn + x : ℕ) : ℤ) - dn))) = -∑ x ∈ range m, min D (x : ℤ) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [ite_eq_right (by omega)]
    push_cast
    ring_nf
  have h3 := h3_minsum m D hD
  rw [h1, h2]
  have hm : ((dn + m : ℕ) : ℤ) - dn = m := by push_cast; ring
  rw [hm]
  linarith

/-- Rewrite a sum over `i ≠ d` as a sum over `range t`. -/
theorem h3_erase_to_range {t : ℕ} (d : Fin t) (φ : ℕ → ℤ) :
    ∑ i ∈ univ.erase d, φ i = ∑ n ∈ range t, φ n - φ d := by
  rw [sum_erase_eq_sub (mem_univ d), Fin.sum_univ_eq_sum_range φ t]

/-! ## The final polynomial inequalities -/

theorem h3_poly_pos (a r Δ : ℤ) (ha : 1 ≤ a) (hr : 0 ≤ r) (hΔ : 0 ≤ Δ)
    (h1 : 1 ≤ Δ ∨ 1 ≤ r) :
    Δ * (Δ - 1) + 2 * a * Δ + 1 + (max 0 a) ^ 2 ≤ (max 0 (a + 2 * r + Δ)) ^ 2 := by
  rw [max_eq_right (by linarith), max_eq_right (by linarith)]
  rcases h1 with h | h
  · nlinarith [mul_nonneg hr (by linarith : (0 : ℤ) ≤ a + Δ)]
  · nlinarith [mul_nonneg hr (by linarith : (0 : ℤ) ≤ a + Δ)]

theorem h3_poly_neg (a r D : ℤ) (ha : 1 ≤ a) (hr : 0 ≤ r) (hD : 1 ≤ D) :
    -(a ^ 2 - (max (a - D) 0) ^ 2 - min a D) - 2 * D + 1 + (max 0 a) ^ 2 ≤
      (max 0 (a + 2 * r - D)) ^ 2 := by
  rw [max_eq_right (by linarith : (0 : ℤ) ≤ a)]
  have h1 : 0 ≤ max (a - D) 0 := le_max_right _ _
  have h2 : max (a - D) 0 ≤ max 0 (a + 2 * r - D) :=
    max_le (le_max_of_le_right (by linarith)) (le_max_left _ _)
  have h3 : min a D ≤ D := min_le_right _ _
  nlinarith [mul_le_mul h2 h2 h1 (h1.trans h2)]

/-! ## Theorem 5.6, Case 2 -/

/-- The weighted sum of `η = etaGL k β` differs from that of `β` by a constant. -/
theorem h3_wsum_eta (k : ℕ) {t : ℕ} (β : Fin t → ℤ) :
    ∑ i, 2 * ((t : ℤ) - i) * etaGL k β i =
      ∑ i, 2 * ((t : ℤ) - i) * β i + ∑ i : Fin t, 2 * ((t : ℤ) - i) * ((k : ℤ) - 2 - i) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [etaGL]
  ring

/-- Per-term bound, case `Δ ≥ 0`. -/
theorem h3_term_pos (k : ℕ) {t : ℕ} {β : Fin t → ℤ} (hβ : Antitone β) (d : Fin t) (Δ : ℤ)
    (hΔ : 0 ≤ Δ) (i : Fin t) (hi : i ≠ d) :
    max (etaGL k β d + Δ) (etaGL k β i) - max (etaGL k β d) (etaGL k β i) ≤
      (fun n : ℕ => if n < (d : ℕ) then max (Δ - ((d : ℤ) - n)) 0 else Δ) i := by
  rcases lt_or_gt_of_ne hi with h | h
  · have hg := h3_eta_gap k hβ h.le
    have hlt : (i : ℕ) < d := h
    have hlt' : ((i : ℕ) : ℤ) < ((d : ℕ) : ℤ) := by exact_mod_cast hlt
    simp only [ite_eq_left hlt]
    omega
  · have hg := h3_eta_gap k hβ h.le
    have hlt : (d : ℕ) < i := h
    have hlt' : ((d : ℕ) : ℤ) < ((i : ℕ) : ℤ) := by exact_mod_cast hlt
    simp only [ite_eq_right (by omega : ¬ (i : ℕ) < d)]
    omega

/-- Per-term bound, case `Δ < 0`. -/
theorem h3_term_neg (k : ℕ) {t : ℕ} {β : Fin t → ℤ} (hβ : Antitone β) (d : Fin t) (Δ : ℤ)
    (hΔ : Δ < 0) (i : Fin t) (hi : i ≠ d) :
    max (etaGL k β d + Δ) (etaGL k β i) - max (etaGL k β d) (etaGL k β i) ≤
      (fun n : ℕ => if n < (d : ℕ) then (0 : ℤ) else -(min (-Δ) ((n : ℤ) - d))) i := by
  rcases lt_or_gt_of_ne hi with h | h
  · have hg := h3_eta_gap k hβ h.le
    have hlt : (i : ℕ) < d := h
    have hlt' : ((i : ℕ) : ℤ) < ((d : ℕ) : ℤ) := by exact_mod_cast hlt
    simp only [ite_eq_left hlt]
    omega
  · have hg := h3_eta_gap k hβ h.le
    have hlt : (d : ℕ) < i := h
    have hlt' : ((d : ℕ) : ℤ) < ((i : ℕ) : ℤ) := by exact_mod_cast hlt
    simp only [ite_eq_right (by omega : ¬ (i : ℕ) < d)]
    omega

theorem thm_5_6_lyapunov_proof (k t : ℕ) (β γ : Fin t → ℤ) (hβ : Antitone β) (hγ : Antitone γ)
    (d : Fin t) (r j' : ℤ) (hr : 0 ≤ r) (hj'1 : 1 ≤ j') (hj'2 : j' ≤ t + 2)
    (hne : ¬ (r = 0 ∧ j' = (d : ℤ) + 1))
    (himg : univ.image (etaGL k γ) =
      insert (etaGL k β d + (((d : ℤ) + 1) - j' - 2 * r))
        ((univ.image (etaGL k β)).erase (etaGL k β d))) :
    lyap t γ j' + 1 ≤ lyap t β ((d : ℤ) + 1) := by
  have hkey := h3_key (etaGL k β) (etaGL k γ) (h3_etaGL_strictAnti k hβ)
    (h3_etaGL_strictAnti k hγ) d _ himg
  rw [h3_wsum_eta, h3_wsum_eta] at hkey
  have hdt : (d : ℕ) < t := d.isLt
  have hdt' : ((d : ℕ) : ℤ) + 1 ≤ (t : ℤ) := by exact_mod_cast hdt
  set Δ : ℤ := ((d : ℤ) + 1) - j' - 2 * r with hΔ
  have hA : (t : ℤ) + 1 - j' = ((t : ℤ) - d) + 2 * r + Δ := by rw [hΔ]; ring
  have ha : (t : ℤ) + 1 - ((d : ℤ) + 1) = (t : ℤ) - d := by ring
  simp only [lyap]
  rw [hA, ha]
  rcases le_or_gt 0 Δ with h0 | h0
  · -- Subcases 2a (`Δ = 0`) and 2c (`Δ > 0`)
    have hle := sum_le_sum (s := univ.erase d) fun i hi =>
      h3_term_pos k hβ d Δ h0 i (ne_of_mem_erase hi)
    have hconv := h3_erase_to_range d
      (fun n : ℕ => if n < (d : ℕ) then max (Δ - ((d : ℤ) - n)) 0 else Δ)
    simp only [lt_irrefl, ↓reduceIte] at hconv
    simp only at hle
    have hrange := h3_sum_pos t d hdt Δ h0
    have h1 : 1 ≤ Δ ∨ 1 ≤ r := by
      by_contra hc
      exact hne ⟨by omega, by omega⟩
    have hpoly := h3_poly_pos ((t : ℤ) - d) r Δ (by linarith) hr h0 h1
    linarith
  · -- Subcase 2b (`Δ < 0`)
    have hle := sum_le_sum (s := univ.erase d) fun i hi =>
      h3_term_neg k hβ d Δ h0 i (ne_of_mem_erase hi)
    have hconv := h3_erase_to_range d
      (fun n : ℕ => if n < (d : ℕ) then (0 : ℤ) else -(min (-Δ) ((n : ℤ) - d)))
    simp only [lt_irrefl, ↓reduceIte, sub_self] at hconv
    simp only at hle
    have hmin : min (-Δ) 0 = 0 := min_eq_right (by linarith)
    have hrange := h3_sum_neg t d hdt (-Δ) (by linarith)
    have hpoly := h3_poly_neg ((t : ℤ) - d) r (-Δ) (by linarith) hr (by linarith)
    have hsub : (t : ℤ) - d + 2 * r + Δ = (t : ℤ) - d + 2 * r - -Δ := by ring
    rw [hsub]
    linarith

end KPOrth

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KPOrth.Defs.Young
public import KPOrth.Defs.Weights
public import KPOrth.Defs.Lyapunov
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Hom
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Order.WellFounded
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.SplitIfs

/-!
# Borel–Weil–Bott weight rows and the invariant-theory step of Proposition 5.1

* `lemma_3_4_bbw_core_proof`: the weight core of Lemma 3.4;
* `thm_4_1_3_boundary_sort_proof`: the boundary sorting of Theorem 4.1(3);
* `prop_5_1_no_invariant_two_form_proof`: no nonzero `SO(d)`-invariant alternating form.
-/

@[expose] public section

namespace KPOrth

open Finset

/-! ## `Fin.append` at an arbitrary index -/

theorem h4_append_lt {t l' : ℕ} (f : Fin t → ℚ) (g : Fin l' → ℚ) (x : Fin (t + l'))
    (hx : (x : ℕ) < t) : Fin.append f g x = f ⟨x, hx⟩ :=
  Fin.append_left f g ⟨x, hx⟩

theorem h4_append_ge {t l' : ℕ} (f : Fin t → ℚ) (g : Fin l' → ℚ) (x : Fin (t + l'))
    (hx : t ≤ (x : ℕ)) :
    Fin.append f g x = g ⟨x - t, by have := x.isLt; omega⟩ := by
  have hx' : x = Fin.natAdd t ⟨x - t, by have := x.isLt; omega⟩ :=
    Fin.ext (by simp only [Fin.val_natAdd]; omega)
  conv_lhs => rw [hx']
  exact Fin.append_right f g _

theorem h4_rho_apply (n : ℕ) (e : ℚ) (x : Fin n) :
    rhoSpin n e x = (n : ℚ) - 1 - ((x : ℕ) : ℚ) + e := rfl

/-! ## Proposition 5.1 -/

theorem h4_exists_third {d : ℕ} (hd : 3 ≤ d) (i j : Fin d) : ∃ l : Fin d, l ≠ i ∧ l ≠ j := by
  by_contra h
  push Not at h
  have h0 := h ⟨0, by omega⟩
  have h1 := h ⟨1, by omega⟩
  have h2 := h ⟨2, by omega⟩
  simp only [ne_eq, Fin.ext_iff] at h0 h1 h2
  omega

theorem h4_off_diag (K : Type*) [Field K] [CharZero K] {d : ℕ}
    (ω : LinearMap.BilinForm K (Fin d → K))
    (hinv : ∀ g : Matrix (Fin d) (Fin d) K, g.transpose * g = 1 → g.det = 1 →
      ∀ v w, ω (g.mulVec v) (g.mulVec w) = ω v w)
    (i j l : Fin d) (hij : i ≠ j) (hli : l ≠ i) (hlj : l ≠ j) :
    ω (Pi.single i 1) (Pi.single j 1) = 0 := by
  let s : Fin d → K := fun m => (if m = i then -1 else 1) * (if m = l then -1 else 1)
  have hT : (Matrix.diagonal s).transpose * Matrix.diagonal s = 1 := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext m
    simp only [s]
    split_ifs <;> norm_num
  have hdet : (Matrix.diagonal s).det = 1 := by
    rw [Matrix.det_diagonal]
    simp only [s]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
    simp
  have hvi : (Matrix.diagonal s).mulVec (Pi.single i 1) = -Pi.single i 1 := by
    funext m
    rw [Matrix.mulVec_diagonal]
    by_cases hm : m = i
    · subst hm
      simp [s, hli.symm]
    · simp [hm]
  have hvj : (Matrix.diagonal s).mulVec (Pi.single j 1) = Pi.single j 1 := by
    funext m
    rw [Matrix.mulVec_diagonal]
    by_cases hm : m = j
    · subst hm
      simp [s, hij.symm, hlj.symm]
    · simp [hm]
  have h := hinv _ hT hdet (Pi.single i 1) (Pi.single j 1)
  rw [hvi, hvj, LinearMap.map_neg₂] at h
  have h2 : (2 : K) * ω (Pi.single i 1) (Pi.single j 1) = 0 := by linear_combination -h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 two_ne_zero
  · exact h3

theorem prop_5_1_no_invariant_two_form_proof (K : Type*) [Field K] [CharZero K] (d : ℕ)
    (hd : 3 ≤ d)
    (ω : LinearMap.BilinForm K (Fin d → K)) (halt : ∀ v, ω v v = 0)
    (hinv : ∀ g : Matrix (Fin d) (Fin d) K, g.transpose * g = 1 → g.det = 1 →
      ∀ v w, ω (g.mulVec v) (g.mulVec w) = ω v w) :
    ω = 0 := by
  refine LinearMap.BilinForm.ext_basis (Pi.basisFun K (Fin d)) fun i j => ?_
  simp only [Pi.basisFun_apply, LinearMap.zero_apply]
  by_cases hij : i = j
  · subst hij
    exact halt _
  · obtain ⟨l, hli, hlj⟩ := h4_exists_third hd i j
    exact h4_off_diag K ω hinv i j l hij hli hlj

/-! ## Theorem 4.1(3), the boundary piece -/

/-- Closed form of `Fin.append f g + ρ` on the first `t` coordinates. -/
theorem h4_val_lt {t l' : ℕ} (f : Fin t → ℚ) (g : Fin l' → ℚ) (e : ℚ) (x : Fin (t + l'))
    (hx : (x : ℕ) < t) :
    (Fin.append f g + rhoSpin (t + l') e) x =
      f ⟨x, hx⟩ + ((t : ℚ) + l' - 1 - ((x : ℕ) : ℚ) + e) := by
  rw [Pi.add_apply, h4_append_lt f g x hx, h4_rho_apply]
  push_cast
  ring

/-- Closed form of `Fin.append f g + ρ` on the last `l'` coordinates. -/
theorem h4_val_ge {t l' : ℕ} (f : Fin t → ℚ) (g : Fin l' → ℚ) (e : ℚ) (x : Fin (t + l'))
    (hx : t ≤ (x : ℕ)) :
    (Fin.append f g + rhoSpin (t + l') e) x =
      g ⟨x - t, by have := x.isLt; omega⟩ + ((t : ℚ) + l' - 1 - ((x : ℕ) : ℚ) + e) := by
  rw [Pi.add_apply, h4_append_ge f g x hx, h4_rho_apply]
  push_cast
  ring

/-- Two tail indices `t ≤ x ≤ y` give `μ (x - t) ≥ μ (y - t)`. -/
theorem h4_tail_anti {t l' : ℕ} {μ : Fin l' → ℚ} (hμ : Antitone μ) (x y : Fin (t + l'))
    (hxt : t ≤ (x : ℕ)) (hxy : (x : ℕ) ≤ y) :
    μ ⟨y - t, by have := y.isLt; omega⟩ ≤ μ ⟨x - t, by have := x.isLt; omega⟩ :=
  hμ (Fin.mk_le_mk.mpr (by omega))

theorem h4_boundary_u_strictAnti (t l' : ℕ) (e a : ℚ)
    (μ : Fin l' → ℚ) (hμ : Antitone μ) (hμa : ∀ j, μ j ≤ a - 1) :
    StrictAnti (Fin.append (fun _ : Fin t => a - 1) μ + rhoSpin (t + l') e) := by
  intro x y hxy
  have hxy' : (x : ℕ) < y := hxy
  have hxyQ : ((x : ℕ) : ℚ) < ((y : ℕ) : ℚ) := by exact_mod_cast hxy'
  by_cases hyt : (y : ℕ) < t
  · rw [h4_val_lt _ _ _ x (by omega), h4_val_lt _ _ _ y hyt]
    linarith
  · by_cases hxt : (x : ℕ) < t
    · rw [h4_val_lt _ _ _ x hxt, h4_val_ge _ _ _ y (by omega)]
      have := hμa ⟨y - t, by have := y.isLt; omega⟩
      linarith
    · rw [h4_val_ge _ _ _ x (by omega), h4_val_ge _ _ _ y (by omega)]
      have := h4_tail_anti (t := t) hμ x y (by omega) hxy'.le
      linarith

/-- The inversions of `v = ζ^{(t-1)} + ρ`: for `p < q`, `v p < v q` iff `p = 0` and `q < t`. -/
theorem h4_boundary_inv_iff (t l' : ℕ) (ht : 1 ≤ t) (e a : ℚ)
    (μ : Fin l' → ℚ) (hμ : Antitone μ) (hμa : ∀ j, μ j ≤ a - 1) (p q : Fin (t + l'))
    (hpq : p < q) :
    (Fin.append (fun i : Fin t => if i.val = 0 then a - t else a) μ + rhoSpin (t + l') e) p <
      (Fin.append (fun i : Fin t => if i.val = 0 then a - t else a) μ + rhoSpin (t + l') e) q ↔
      (p : ℕ) = 0 ∧ (q : ℕ) < t := by
  have hpq' : (p : ℕ) < q := hpq
  have hpqQ : ((p : ℕ) : ℚ) < ((q : ℕ) : ℚ) := by exact_mod_cast hpq'
  constructor
  · intro hlt
    by_contra hne
    by_cases hpt : (p : ℕ) < t
    · rw [h4_val_lt _ _ _ p hpt] at hlt
      by_cases hp0 : (p : ℕ) = 0
      · have hqt : t ≤ (q : ℕ) := by omega
        have hqtQ : (t : ℚ) ≤ ((q : ℕ) : ℚ) := by exact_mod_cast hqt
        rw [h4_val_ge _ _ _ q hqt] at hlt
        simp only [hp0, ite_true] at hlt
        have := hμa ⟨q - t, by have := q.isLt; omega⟩
        push_cast at hlt
        linarith
      · simp only [hp0, ite_false] at hlt
        by_cases hqt : (q : ℕ) < t
        · rw [h4_val_lt _ _ _ q hqt] at hlt
          simp only [show ¬ ((q : ℕ) = 0) by omega, ite_false] at hlt
          linarith
        · have hqtQ : (t : ℚ) ≤ ((q : ℕ) : ℚ) := by exact_mod_cast (by omega : t ≤ (q : ℕ))
          rw [h4_val_ge _ _ _ q (by omega)] at hlt
          have := hμa ⟨q - t, by have := q.isLt; omega⟩
          linarith
    · rw [h4_val_ge _ _ _ p (by omega), h4_val_ge _ _ _ q (by omega)] at hlt
      have := h4_tail_anti (t := t) hμ p q (by omega) hpq'.le
      linarith
  · rintro ⟨hp0, hqt⟩
    have hqtQ : ((q : ℕ) : ℚ) < (t : ℚ) := by exact_mod_cast hqt
    rw [h4_val_lt _ _ _ p (by omega), h4_val_lt _ _ _ q hqt]
    simp only [hp0, ite_true, show ¬ ((q : ℕ) = 0) by omega, ite_false]
    push_cast
    linarith

/-- The number of pairs `(0, q)` with `1 ≤ q ≤ t - 1`. -/
theorem h4_card_pairs (t l' : ℕ) :
    (univ.filter fun pq : Fin (t + l') × Fin (t + l') =>
      pq.1 < pq.2 ∧ ((pq.1 : ℕ) = 0 ∧ (pq.2 : ℕ) < t)).card = t - 1 := by
  rw [← Nat.card_Ico 1 t]
  refine Finset.card_bij (fun pq _ => (pq.2 : ℕ)) ?_ ?_ ?_
  · intro pq hpq
    simp only [mem_filter, mem_univ, true_and, Fin.lt_def] at hpq
    simp only [Finset.mem_Ico]
    omega
  · intro pq1 h1 pq2 h2 heq
    simp only [mem_filter, mem_univ, true_and, Fin.lt_def] at h1 h2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext heq)
  · intro b hb
    simp only [Finset.mem_Ico] at hb
    refine ⟨(⟨0, by omega⟩, ⟨b, by omega⟩), ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and, Fin.lt_def]
    omega

theorem thm_4_1_3_boundary_sort_proof (t l' : ℕ) (ht : 1 ≤ t) (e a : ℚ)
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
    invCount v = t - 1 := by
  intro v u
  refine ⟨h4_boundary_u_strictAnti t l' e a μ hμ hμa, ?_, ?_, ?_, ?_⟩
  · intro i i' hi'
    have hi'Q : ((i' : ℕ) : ℚ) = ((i : ℕ) : ℚ) + 1 := by exact_mod_cast hi'
    simp only [u, v, Pi.add_apply, Fin.append_left, h4_rho_apply, Fin.val_castAdd,
      show ¬ (i'.val = 0) by omega, ite_false]
    rw [hi'Q]
    ring
  · intro i hi i₀ hi₀
    have hiQ : ((i : ℕ) : ℚ) + 1 = (t : ℚ) := by exact_mod_cast hi
    simp only [u, v, Pi.add_apply, Fin.append_left, h4_rho_apply, Fin.val_castAdd, hi₀,
      ite_true]
    push_cast
    linarith
  · intro j
    simp only [u, v, Pi.add_apply, Fin.append_right]
  · unfold invCount
    rw [← h4_card_pairs t l']
    congr 1
    apply Finset.filter_congr
    intro pq _
    constructor
    · rintro ⟨hlt, hv⟩
      exact ⟨hlt, (h4_boundary_inv_iff t l' ht e a μ hμ hμa pq.1 pq.2 hlt).mp hv⟩
    · rintro ⟨hlt, hv⟩
      exact ⟨hlt, (h4_boundary_inv_iff t l' ht e a μ hμ hμa pq.1 pq.2 hlt).mpr hv⟩

/-! ## Lemma 3.4, the Borel–Weil–Bott weight core -/

/-- A tail coordinate of `Fin.append f g + ρ` with `|g j| ≤ a` has absolute value `< a + l' + e`. -/
theorem h4_tail_small {t l' : ℕ} (f : Fin t → ℚ) (g : Fin l' → ℚ) (e a : ℚ) (he : 0 ≤ e)
    (hg : ∀ j, |g j| ≤ a) (j : Fin l') :
    |(Fin.append f g + rhoSpin (t + l') e) (Fin.natAdd t j)| < a + l' + e := by
  rw [Pi.add_apply, Fin.append_right, h4_rho_apply, Fin.val_natAdd]
  have hj : ((j : ℕ) : ℚ) + 1 ≤ (l' : ℚ) := by
    have := j.isLt
    exact_mod_cast this
  have hj0 : (0 : ℚ) ≤ ((j : ℕ) : ℚ) := Nat.cast_nonneg _
  have hgj := abs_le.mp (hg j)
  push_cast
  rw [abs_lt]
  constructor <;> linarith [hgj.1, hgj.2]

/-- A head coordinate of `Fin.append f g + ρ`. -/
theorem h4_head {t l' : ℕ} (f : Fin t → ℚ) (g : Fin l' → ℚ) (e : ℚ) (i : Fin t) :
    (Fin.append f g + rhoSpin (t + l') e) (Fin.castAdd l' i) =
      f i + ((t : ℚ) + l' - 1 - ((i : ℕ) : ℚ) + e) := by
  rw [Pi.add_apply, Fin.append_left, h4_rho_apply, Fin.val_castAdd]
  push_cast
  ring

/-- Equal multisets of values have equally many values `≥ M`. -/
theorem h4_card_ge_eq {n : ℕ} (A B : Fin n → ℚ) (M : ℚ)
    (h : univ.val.map A = univ.val.map B) :
    (univ.filter fun x => M ≤ A x).card = (univ.filter fun x => M ≤ B x).card := by
  have hc := congrArg (fun s => Multiset.card (Multiset.filter (fun y => M ≤ y) s)) h
  simp only [Multiset.filter_map, Multiset.card_map] at hc
  exact hc

theorem lemma_3_4_bbw_core_proof (t l' : ℕ) (e a w : ℚ) (he : 0 ≤ e) (ha : 0 ≤ a)
    (γ : Fin t → ℚ) (hγ : Antitone γ) (hγw : ∀ i, a - w ≤ γ i)
    (hmargin : w + 1 ≤ 2 * a + 2 * (l' + e))
    (η μ : Fin l' → ℚ) (hη : ∀ j, |η j| ≤ a) (hμ : ∀ j, |μ j| ≤ a)
    (hmult : univ.val.map (fun i => |(Fin.append γ η + rhoSpin (t + l') e) i|) =
      univ.val.map (fun i => |(Fin.append (fun _ : Fin t => a) μ + rhoSpin (t + l') e) i|)) :
    ∀ i, γ i = a := by
  set L := Fin.append γ η + rhoSpin (t + l') e with hL
  set R := Fin.append (fun _ : Fin t => a) μ + rhoSpin (t + l') e with hR
  set M : ℚ := a + l' + e with hM
  have hM0 : 0 ≤ M := by
    have : (0 : ℚ) ≤ l' := Nat.cast_nonneg _
    linarith
  have hit : ∀ i : Fin t, ((i : ℕ) : ℚ) + 1 ≤ (t : ℚ) := by
    intro i
    have := i.isLt
    exact_mod_cast this
  -- the head of `R` is `≥ M`
  have hRhead : ∀ i : Fin t, M ≤ R (Fin.castAdd l' i) := by
    intro i
    rw [hR, h4_head]
    linarith [hit i]
  -- `R` is `≥ M` exactly on the head
  have hRset : (univ.filter fun x => M ≤ |R x|) =
      univ.filter fun x : Fin (t + l') => (x : ℕ) < t := by
    ext x
    simp only [mem_filter, mem_univ, true_and]
    induction x using Fin.addCases with
    | left i =>
      simp only [Fin.val_castAdd, i.isLt, iff_true]
      rw [abs_of_nonneg (le_trans hM0 (hRhead i))]
      exact hRhead i
    | right j =>
      simp only [Fin.val_natAdd, show ¬ (t + (j : ℕ) < t) by omega, iff_false, not_le]
      exact h4_tail_small _ μ e a he hμ j
  -- `|L|` is `≥ M` only on the head
  have hLsub : (univ.filter fun x => M ≤ |L x|) ⊆
      univ.filter fun x : Fin (t + l') => (x : ℕ) < t := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    induction x using Fin.addCases with
    | left i => simp only [Fin.val_castAdd, i.isLt]
    | right j =>
      exfalso
      exact absurd hx (not_le.mpr (h4_tail_small γ η e a he hη j))
  have hLset : (univ.filter fun x => M ≤ |L x|) =
      univ.filter fun x : Fin (t + l') => (x : ℕ) < t := by
    refine Finset.eq_of_subset_of_card_le hLsub ?_
    rw [← hRset, h4_card_ge_eq _ _ M hmult]
  -- hence every head coordinate of `L` is `≥ M` (the margin excludes `≤ -M`)
  have hLhead : ∀ i : Fin t, M ≤ L (Fin.castAdd l' i) := by
    intro i
    have hmem : Fin.castAdd l' i ∈ univ.filter fun x => M ≤ |L x| := by
      rw [hLset]
      simp only [mem_filter, mem_univ, true_and, Fin.val_castAdd, i.isLt]
    simp only [mem_filter, mem_univ, true_and] at hmem
    have hlow : -M < L (Fin.castAdd l' i) := by
      rw [hL, h4_head]
      linarith [hit i, hγw i]
    rcases le_abs'.mp hmem with h | h
    · linarith
    · exact h
  -- the heads, as strictly decreasing functions of `Fin t`
  let f : Fin t → ℚ := fun i => L (Fin.castAdd l' i)
  let g : Fin t → ℚ := fun i => R (Fin.castAdd l' i)
  have hf : StrictAnti f := by
    intro i i' hii'
    have hQ : ((i : ℕ) : ℚ) < ((i' : ℕ) : ℚ) := by exact_mod_cast hii'
    simp only [f, hL, h4_head]
    linarith [hγ hii'.le]
  have hg : StrictAnti g := by
    intro i i' hii'
    have hQ : ((i : ℕ) : ℚ) < ((i' : ℕ) : ℚ) := by exact_mod_cast hii'
    simp only [g, hR, h4_head]
    linarith
  have hrange : Set.range f = Set.range g := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      have hmem : |L (Fin.castAdd l' i)| ∈ univ.val.map (fun x => |R x|) := by
        rw [← hmult]
        exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
      obtain ⟨x, -, hx⟩ := Multiset.mem_map.mp hmem
      rw [abs_of_nonneg (le_trans hM0 (hLhead i))] at hx
      induction x using Fin.addCases with
      | left i' =>
        refine ⟨i', ?_⟩
        rw [abs_of_nonneg (le_trans hM0 (hRhead i'))] at hx
        exact hx
      | right j =>
        exfalso
        have := h4_tail_small (fun _ : Fin t => a) μ e a he hμ j
        rw [← hR] at this
        linarith [hLhead i]
    · rintro ⟨i, rfl⟩
      have hmem : |R (Fin.castAdd l' i)| ∈ univ.val.map (fun x => |L x|) := by
        rw [hmult]
        exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
      obtain ⟨x, -, hx⟩ := Multiset.mem_map.mp hmem
      rw [abs_of_nonneg (le_trans hM0 (hRhead i))] at hx
      induction x using Fin.addCases with
      | left i' =>
        refine ⟨i', ?_⟩
        rw [abs_of_nonneg (le_trans hM0 (hLhead i'))] at hx
        exact hx
      | right j =>
        exfalso
        have := h4_tail_small γ η e a he hη j
        rw [← hL] at this
        linarith [hRhead i]
  have hfg := (hf.range_inj_of_wellFoundedGT hg).mp hrange
  intro i
  have hi := congrFun hfg i
  simp only [f, g, hL, hR, h4_head] at hi
  linarith

end KPOrth

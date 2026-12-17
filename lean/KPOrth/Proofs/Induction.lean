-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KPOrth.Defs.Young
public import KPOrth.Defs.Weights
public import KPOrth.Defs.Lyapunov
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.Logic.Function.Iterate

/-!
# The interlocking induction of Section 6, the final step of Theorem 1.2,
# and the elimination of Theorem 5.6 (from the two decrease statements as hypotheses)
-/

@[expose] public section

namespace KPOrth

open Finset

/-! ## Section 6: the interlocking induction -/

/-- The Section 6 induction for abstract propositions `Atw`, `Ahtw`, `Abig`, `Ahbig`, `Atop`. -/
theorem sec_6_induction_core (k : ℕ) (hk : 2 ≤ k)
    (Atw Ahtw Abig Ahbig : ℕ → Prop) (Atop : Prop)
    (h42 : Atw 0 ∧ Ahtw 0 ∧ Abig 1 ∧ Ahbig 1)
    (h43e : ∀ t, 1 ≤ t → t + 1 ≤ k → Even (k - t) →
      (∀ s, s < t → Atw s) → Abig t → (∀ s, s < t → Ahtw s) → Ahbig t →
      Atw t ∧ Abig (t + 1))
    (h43o : ∀ t, 1 ≤ t → t + 1 ≤ k → Odd (k - t) →
      (∀ s, s < t → Atw s) → Abig t → Abig (t + 1) → (∀ s, s < t → Ahtw s) → Ahbig t →
      Ahtw t ∧ (t + 2 ≤ k → Ahbig (t + 1)))
    (h57o : ∀ t, 1 ≤ t → t + 1 ≤ k → Odd (k - t) →
      (∀ s, s < t → Atw s) → Abig t → Atw t ∧ Abig (t + 1))
    (h57e : ∀ t, 1 ≤ t → t + 2 ≤ k → Even (k - t) →
      (∀ s, s < t → Ahtw s) → Ahbig t → Atw t → Ahtw t ∧ Ahbig (t + 1))
    (h27 : Abig k → Atop) :
    (∀ t, t < k → Atw t ∧ Ahtw t) ∧ Atop := by
  have key : ∀ t, t < k → Atw t ∧ Ahtw t ∧ Abig (t + 1) ∧ (t + 2 ≤ k → Ahbig (t + 1)) := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro htk
      rcases Nat.eq_zero_or_pos t with rfl | htpos
      · exact ⟨h42.1, h42.2.1, h42.2.2.1, fun _ => h42.2.2.2⟩
      · have hAtw : ∀ s, s < t → Atw s := fun s hs => (ih s hs (by omega)).1
        have hAhtw : ∀ s, s < t → Ahtw s := fun s hs => (ih s hs (by omega)).2.1
        have hprev := ih (t - 1) (by omega) (by omega)
        have hAbig : Abig t := by
          have h := hprev.2.2.1
          rwa [Nat.sub_add_cancel htpos] at h
        have hAhbig : Ahbig t := by
          have h := hprev.2.2.2 (by omega)
          rwa [Nat.sub_add_cancel htpos] at h
        rcases Nat.even_or_odd (k - t) with he | ho
        · have h1 := h43e t htpos (by omega) he hAtw hAbig hAhtw hAhbig
          have ht2 : t + 2 ≤ k := by
            obtain ⟨m, hm⟩ := he
            omega
          have h2 := h57e t htpos ht2 he hAhtw hAhbig h1.1
          exact ⟨h1.1, h2.1, h1.2, fun _ => h2.2⟩
        · have h1 := h57o t htpos (by omega) ho hAtw hAbig
          have h2 := h43o t htpos (by omega) ho hAtw hAbig h1.2 hAhtw hAhbig
          exact ⟨h1.1, h2.1, h1.2, h2.2⟩
  refine ⟨fun t ht => ⟨(key t ht).1, (key t ht).2.1⟩, h27 ?_⟩
  have h := (key (k - 1) (by omega)).2.2.1
  rwa [Nat.sub_add_cancel (by omega)] at h

/-! ## Theorem 1.2, the final step -/

section Triangulated

open CategoryTheory Limits Pretriangulated

theorem thm_1_2_final_step_proof {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ m : ℤ, (shiftFunctor C m).Additive] [Pretriangulated C]
    (A : ObjectProperty C) [A.IsTriangulated] [A.IsClosedUnderIsomorphisms]
    (twist : C ⥤ C) (htwist : ∀ X, A X → A (twist.obj X)) (O : C) (hO : A O)
    (hadm : ∀ X : C, ∃ T ∈ distTriang C, Nonempty (T.obj₂ ≅ X) ∧ A T.obj₃ ∧
      ∀ Y : C, A Y → ∀ f : T.obj₁ ⟶ Y, f = 0)
    (hserre : ∀ F : C, (∀ m : ℕ, ∀ i : ℤ,
      ∀ f : F ⟶ (shiftFunctor C i).obj (twist.obj^[m] O), f = 0) → IsZero F) :
    ∀ X : C, A X := by
  intro X
  obtain ⟨T, hT, ⟨e⟩, h3, horth⟩ := hadm X
  have hiter : ∀ m : ℕ, A (twist.obj^[m] O) := by
    intro m
    induction m with
    | zero => simpa using hO
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact htwist _ ih
  have hzero : IsZero T.obj₁ :=
    hserre _ fun m i f => horth _ (A.le_shift i _ (hiter m)) f
  have hiso : IsIso T.mor₂ := (T.isZero₁_iff_isIso₂ hT).1 hzero
  have h2 : A T.obj₂ := A.prop_of_iso (asIso T.mor₂).symm h3
  exact A.prop_of_iso e h2

end Triangulated

/-! ## Theorem 5.6, the elimination -/

/-- `L(β, j) ≥ -t^2` for nonnegative rows and `j ≥ 1`. -/
theorem h2_lyap_lower (t : ℕ) (β : Fin t → ℤ) (hβ : ∀ i, 0 ≤ β i) (j : ℤ) (hj : 1 ≤ j) :
    -((t : ℤ) ^ 2) ≤ lyap t β j := by
  unfold lyap
  have hsum : 0 ≤ ∑ i : Fin t, 2 * ((t : ℤ) - i) * β i := by
    apply Finset.sum_nonneg
    intro i _
    have hi := i.isLt
    exact mul_nonneg (mul_nonneg (by norm_num) (by omega)) (hβ i)
  have hmax0 : 0 ≤ max 0 ((t : ℤ) + 1 - j) := le_max_left _ _
  have hmaxt : max 0 ((t : ℤ) + 1 - j) ≤ t := max_le (by omega) (by omega)
  have hsq : (max 0 ((t : ℤ) + 1 - j)) ^ 2 ≤ (t : ℤ) ^ 2 := pow_le_pow_left₀ hmax0 hmaxt 2
  linarith

theorem h2_elimination_core (k t : ℕ) (w : ℤ) (InD : (Fin t → ℤ) → ℤ → Prop)
    (h55 : ∀ β, InYD w β → ∀ j : ℤ, (j = t + 1 ∨ j = t + 2) →
      (∀ j' : ℤ, 1 ≤ j' → j' ≤ t → (j' - j) % 2 = 0 → InD β j') → InD β j)
    (hkoszul : ∀ β, InYD w β → ∀ d : Fin t,
      (∀ γ, InYD w γ → ∀ j' : ℤ, 1 ≤ j' → j' ≤ t + 2 →
        (∃ r : ℤ, 0 ≤ r ∧ ¬ (r = 0 ∧ j' = (d : ℤ) + 1) ∧
          univ.image (etaGL k γ) =
            insert (etaGL k β d + (((d : ℤ) + 1) - j' - 2 * r))
              ((univ.image (etaGL k β)).erase (etaGL k β d))) →
        InD γ j') →
      InD β ((d : ℤ) + 1))
    (hdec1 : ∀ (β : Fin t → ℤ) (j j' : ℤ), (j = t + 1 ∨ j = t + 2) → 1 ≤ j' → j' ≤ t →
      lyap t β j' + 1 ≤ lyap t β j)
    (hdec2 : ∀ (β γ : Fin t → ℤ), Antitone β → Antitone γ → ∀ (d : Fin t) (r j' : ℤ),
      0 ≤ r → 1 ≤ j' → j' ≤ t + 2 → ¬ (r = 0 ∧ j' = (d : ℤ) + 1) →
      univ.image (etaGL k γ) =
        insert (etaGL k β d + (((d : ℤ) + 1) - j' - 2 * r))
          ((univ.image (etaGL k β)).erase (etaGL k β d)) →
      lyap t γ j' + 1 ≤ lyap t β ((d : ℤ) + 1)) :
    ∀ β, InYD w β → ∀ j : ℤ, 1 ≤ j → j ≤ t + 2 → InD β j := by
  have main : ∀ n : ℕ, ∀ β, InYD w β → ∀ j : ℤ, 1 ≤ j → j ≤ t + 2 →
      (lyap t β j + (t : ℤ) ^ 2).toNat = n → InD β j := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro β hβ j hj1 hj2 hn
      have hlow := h2_lyap_lower t β hβ.2.1 j hj1
      have desc : ∀ γ, InYD w γ → ∀ j' : ℤ, 1 ≤ j' → j' ≤ t + 2 →
          lyap t γ j' + 1 ≤ lyap t β j → InD γ j' := by
        intro γ hγ j' h1 h2 hlt
        have hlow' := h2_lyap_lower t γ hγ.2.1 j' h1
        have hlt' : (lyap t γ j' + (t : ℤ) ^ 2).toNat < n := by
          generalize (t : ℤ) ^ 2 = T2 at hlow hlow' hn ⊢
          omega
        exact ih _ hlt' γ hγ j' h1 h2 rfl
      by_cases hjt : j ≤ t
      · obtain ⟨d, hdj⟩ : ∃ d : Fin t, ((d : ℕ) : ℤ) + 1 = j :=
          ⟨⟨(j - 1).toNat, by omega⟩, by simp only; omega⟩
        subst hdj
        exact hkoszul β hβ d fun γ hγ j' h1 h2 ⟨r, hr, hne, himg⟩ =>
          desc γ hγ j' h1 h2 (hdec2 β γ hβ.1 hγ.1 d r j' hr h1 h2 hne himg)
      · have hj : j = t + 1 ∨ j = t + 2 := by omega
        exact h55 β hβ j hj fun j' h1 h2 _ =>
          desc β hβ j' h1 (by omega) (hdec1 β j j' hj h1 h2)
  intro β hβ j hj1 hj2
  exact main _ β hβ j hj1 hj2 rfl

end KPOrth

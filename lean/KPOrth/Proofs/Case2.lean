-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KPOrth.Proofs.Arith
public import KPOrth.Proofs.Induction
public import KPOrth.Proofs.Lyapunov
public import Mathlib.Order.WellFounded

/-!
# The surviving diagrams in the Koszul step of Theorem 5.6

The shifted entries in the sorted image lie between two bounds. Evaluating
these at the last and first rows bounds the entire unshifted diagram.
When the removed value is reinserted, strict decrease recovers every entry.
-/

@[expose] public section

namespace KPOrth

open Finset

/-- Replacing one shifted entry by a value within the width-`W` bounds
gives a diagram of width at most `W` after sorting and removing the shift. -/
theorem p_insert_range {k t : ℕ} {w W : ℤ} {β γ : Fin t → ℤ}
    (hβ : InYD w β) (hγ : Antitone γ) (d : Fin t) {x : ℤ}
    (himg : univ.image (etaGL k γ) = insert x ((univ.image (etaGL k β)).erase (etaGL k β d)))
    (hw : w ≤ W) (hlo : (k : ℤ) - 1 - t ≤ x) (hhi : x ≤ W + k - 2) :
    InYD W γ := by
  have hb (i : Fin t) : (k : ℤ) - 1 - t ≤ etaGL k γ i ∧ etaGL k γ i ≤ W + k - 2 := by
    have hi : etaGL k γ i ∈ univ.image (etaGL k γ) := mem_image_of_mem _ (mem_univ i)
    rw [himg, mem_insert] at hi
    rcases hi with heq | hmem
    · rw [heq]
      exact ⟨hlo, hhi⟩
    · obtain ⟨j, _, hj⟩ := mem_image.mp (mem_of_mem_erase hmem)
      rw [← hj]
      have hmin := hβ.2.1 j
      have hmax := hβ.2.2 j
      unfold etaGL
      omega
  have ht := d.pos
  let last : Fin t := ⟨t - 1, by omega⟩
  let first : Fin t := ⟨0, ht⟩
  refine ⟨hγ, ?_, ?_⟩
  · intro i
    apply le_trans _ (hγ (show i ≤ last from Fin.mk_le_mk.mpr (by omega)))
    have hl := (hb last).1
    have hlast : last.val = t - 1 := rfl
    unfold etaGL at hl
    omega
  · intro i
    apply le_trans (hγ (show first ≤ i from Fin.mk_le_mk.mpr (Nat.zero_le _)))
    have hu := (hb first).2
    have hfirst : first.val = 0 := rfl
    unfold etaGL at hu
    omega

/-- A strictly decreasing enumeration of a finite image is unique. -/
theorem p_eta_unique {k t : ℕ} {β γ : Fin t → ℤ} (hβ : Antitone β) (hγ : Antitone γ)
    (heq : univ.image (etaGL k γ) = univ.image (etaGL k β)) : γ = β := by
  have hrange : Set.range (etaGL k γ) = Set.range (etaGL k β) := by
    simpa only [coe_image, coe_univ, Set.image_univ] using
      congrArg (fun s : Finset ℤ => (s : Set ℤ)) heq
  have h := ((h3_etaGL_strictAnti k hγ).range_inj_of_wellFoundedGT
    (h3_etaGL_strictAnti k hβ)).mp hrange
  funext i
  exact add_right_cancel (show γ i + ((k : ℤ) - 2 - i) = β i + ((k : ℤ) - 2 - i) from congrFun h i)

theorem thm_5_6_case2_range_proof (k t : ℕ) (w : ℤ) (β γ : Fin t → ℤ) (hβ : InYD w β) (hγ : Antitone γ)
    (d : Fin t) (r j' : ℤ) (hr : 0 ≤ r) (hj' : 0 ≤ j')
    (hx : (k : ℤ) - 1 - t ≤ etaGL k β d + (((d : ℤ) + 1) - j' - 2 * r))
    (himg : univ.image (etaGL k γ) =
      insert (etaGL k β d + (((d : ℤ) + 1) - j' - 2 * r))
        ((univ.image (etaGL k β)).erase (etaGL k β d))) :
    (1 ≤ j' → InYD w γ) ∧ (j' = 0 → InYD (w + 1) γ) ∧ (r = 0 → j' = (d : ℤ) + 1 → γ = β) := by
  have hd := hβ.2.2 d
  refine ⟨?_, ?_, ?_⟩
  · intro hjpos
    apply p_insert_range hβ hγ d himg le_rfl hx
    unfold etaGL
    linarith only [hd, hr, hjpos]
  · intro _
    apply p_insert_range hβ hγ d himg (by omega) hx
    unfold etaGL
    linarith only [hd, hr, hj']
  · intro hr0 hjeq
    have hdmem : etaGL k β d ∈ univ.image (etaGL k β) := mem_image_of_mem _ (mem_univ d)
    rw [show (d : ℤ) + 1 - j' - 2 * r = 0 by omega, add_zero, insert_erase hdmem] at himg
    exact p_eta_unique hβ.1 hγ himg

theorem thm_5_6_elimination_proof (k t : ℕ) (w : ℤ) (InD : (Fin t → ℤ) → ℤ → Prop)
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
    ∀ β, InYD w β → ∀ j : ℤ, 1 ≤ j → j ≤ t + 2 → InD β j := by
  refine h2_elimination_core k t w InD h55 ?_
    (thm_5_6_case1_proof t) (thm_5_6_lyapunov_proof k t)
  intro β hβ d ih
  apply hkoszul β hβ d
  rintro γ hγ j' hjlo hjhi ⟨r, hr, hne, hx, himg⟩
  have hwidth := (thm_5_6_case2_range_proof k t w β γ hβ hγ d r j' hr
    (by omega) hx himg).1 hjlo
  exact ih γ hwidth j' hjlo hjhi ⟨r, hr, hne, himg⟩

end KPOrth

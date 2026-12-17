-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KPOrth.Proofs.Induction
public import KPOrth.Proofs.Blocks

/-!
# Twist closure on the generators

The absorption hypotheses of Corollary 5.7 supply the enlarged blocks.
Their twisted subblocks follow from the weight inclusions, including at the
last integer step. Equations (2.6) and (2.7) then cover the entire top tail.
-/

@[expose] public section

namespace KPOrth

theorem sec_6_twist_closed_proof {l : ℕ} (N k : ℕ) (hk : 2 ≤ k) (Dom : (Fin l → ℚ) → Prop)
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
    (∀ t, t < k → TwIntIn N k t Dom InA ∧ TwHalfIn N k t Dom InA) ∧ TopTwIn N k InA := by
  refine sec_6_induction_core k hk
    (fun t => TwIntIn N k t Dom InA) (fun t => TwHalfIn N k t Dom InA)
    (fun t => BigIntIn N k t Dom InA) (fun t => BigHalfIn N k t Dom InA)
    (TopTwIn N k InA) h42 h43e h43o ?_ ?_ ?_
  · intro t ht htk hodd hprev hcur
    have hbig := h57o t ht htk hodd hprev hcur
    refine ⟨?_, hbig⟩
    intro ν μ hsmall
    have hinc := cor_5_7_twist_inclusion_proof N k t Dom ν μ
    rcases lt_or_eq_of_le htk with hlt | heq
    · rw [BigIntIn, ite_eq_left hlt] at hbig
      exact hbig _ _ (hinc.1 hodd hlt hsmall)
    · rw [BigIntIn, ite_eq_right (not_lt.mpr heq.ge)] at hbig
      exact hbig _ _ (hinc.2.1 heq hsmall)
  · intro t ht htk heven hprev hcur htw
    have hbig := h57e t ht htk heven hprev hcur htw
    refine ⟨?_, hbig⟩
    intro ν μ hsmall
    exact hbig _ _ ((cor_5_7_twist_inclusion_proof N k t Dom ν μ).2.2 heven htk hsmall)
  · intro htop t ν μ hkt ht htail
    rw [BigIntIn, ite_eq_right (lt_irrefl k)] at htop
    have hν := (eq_2_6_top_union_proof N k (by omega) ν μ).mp ⟨t, hkt, ht, htail⟩
    exact htop _ _ (eq_2_7_top_twist_proof N k ν μ hν)

end KPOrth

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KPOrth.Defs.Blocks
public import KPOrth.Proofs.Arith

/-!
# Twisting the generating weights

The last coordinate indexes the top tail. In the lower blocks, twisting raises the
base by one and preserves the Young diagram. In the first block this diagram is empty.
-/

@[expose] public section

namespace KPOrth

theorem eq_2_6_top_union_proof {l : ℕ} (N k : ℕ) (hk : 1 ≤ k) (ν : Fin k → ℚ) (μ : Fin l → ℚ) :
    (∃ t : ℕ, k ≤ t ∧ (t : ℚ) ≤ (N : ℚ) - k - 2 ∧ InTopTail N k t ν μ) ↔
    ((∀ i, ∃ z : ℤ, ν i = z) ∧ Antitone ν ∧ (∀ i, ν i ≤ (N : ℚ) - k - 2) ∧
      (∀ i, (k : ℚ) ≤ ν i) ∧ ∀ j, μ j = 0) := by
  constructor
  · rintro ⟨t, hkt, _, hint, hanti, hupper, hlower, _, hμ⟩
    have hkt' : (k : ℚ) ≤ t := by exact_mod_cast hkt
    exact ⟨hint, hanti, hupper, fun i => hkt'.trans (hlower i), hμ⟩
  · rintro ⟨hint, hanti, hupper, hlower, hμ⟩
    let last : Fin k := ⟨k - 1, by omega⟩
    obtain ⟨z, hz⟩ := hint last
    have hkn := hlower last
    rw [hz] at hkn
    have hkz : (k : ℤ) ≤ z := by exact_mod_cast hkn
    have hlast : ν last = (z.toNat : ℚ) := by
      rw [hz]
      exact_mod_cast (Int.toNat_of_nonneg (show 0 ≤ z by omega)).symm
    refine ⟨z.toNat, by omega, hlast ▸ hupper last, hint, hanti, hupper, ?_, ?_, hμ⟩
    · intro i
      rw [← hlast]
      exact hanti (show i ≤ last from Fin.mk_le_mk.mpr (by omega))
    · intro i hi
      have heq : i = last := Fin.ext (show i.val = k - 1 by omega)
      exact heq.symm ▸ hlast

theorem eq_2_7_top_twist_proof {l : ℕ} (N k : ℕ) (ν : Fin k → ℚ) (μ : Fin l → ℚ)
    (hν : (∀ i, ∃ z : ℤ, ν i = z) ∧ Antitone ν ∧ (∀ i, ν i ≤ (N : ℚ) - k - 2) ∧
      (∀ i, (k : ℚ) ≤ ν i) ∧ ∀ j, μ j = 0) :
    InTopBig N k (twist1 ν) μ := by
  obtain ⟨hint, hanti, hupper, hlower, hμ⟩ := hν
  refine ⟨?_, fun _ _ hij => add_le_add_left (hanti hij) 1, ?_, ?_, hμ⟩
  · intro i
    obtain ⟨z, hz⟩ := hint i
    exact ⟨z + 1, by simp [twist1, hz]⟩
  · intro i
    unfold twist1
    linarith only [hupper i]
  · intro i
    unfold twist1
    linarith only [hlower i]

/-- The enlarged block at the next index has the original width and one more row. -/
theorem p_next_outer {N k t : ℕ} {ν : Fin k → ℚ} {base next : ℚ}
    (h : OuterYD t (wt N k t) base ν) (heq : next = base + 1) :
    OuterYD (t + 1) (wt N k (t + 1) + 1) next (twist1 ν) := by
  obtain ⟨lam, hrows, hpad, hν⟩ := h
  rw [show wt N k (t + 1) + 1 = wt N k t by unfold wt; omega]
  refine ⟨lam, hrows, fun i hi => hpad i (by omega), ?_⟩
  intro i
  rw [twist1, hν i, heq, add_assoc]

/-- At the last integer step the inner weight is zero, and the outer bounds are
exactly those of the enlarged top block. -/
theorem p_last_twist {l N k t : ℕ} {Dom : (Fin l → ℚ) → Prop}
    {ν : Fin k → ℚ} {μ : Fin l → ℚ} (ht : t + 1 = k)
    (h : InBlockInt N k t Dom ν μ) : InTopBig N k (twist1 ν) μ := by
  obtain ⟨⟨lam, ⟨hanti, hlower, hupper⟩, _, hν⟩, _, hμ, _⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨lam i + t + 1, by simp [twist1, hν]⟩
  · intro i j hij
    have hle : (lam j : ℚ) ≤ lam i := by exact_mod_cast hanti hij
    simp only [twist1, hν]
    gcongr
  · intro i
    have hle : (lam i : ℚ) ≤ (N : ℚ) - k - 2 - t := by
      unfold wt at hupper
      exact_mod_cast hupper i
    rw [twist1, hν i]
    linarith only [hle]
  · intro i
    have hle : (0 : ℚ) ≤ lam i := by exact_mod_cast hlower i
    have htk : (t : ℚ) + 1 = k := by exact_mod_cast ht
    rw [twist1, hν i]
    linarith only [hle, htk]
  · intro j
    have ha : aInt k t = 0 := by
      unfold aInt
      rw [show (k - t) / 2 = 0 by omega, Nat.cast_zero]
    exact abs_nonpos_iff.mp (ha ▸ hμ j)

theorem cor_5_7_twist_inclusion_proof {l : ℕ} (N k t : ℕ) (Dom : (Fin l → ℚ) → Prop)
    (ν : Fin k → ℚ) (μ : Fin l → ℚ) :
    (Odd (k - t) → t + 2 ≤ k → InBlockInt N k t Dom ν μ →
      InBigInt N k (t + 1) Dom (twist1 ν) μ) ∧
    (t + 1 = k → InBlockInt N k t Dom ν μ → InTopBig N k (twist1 ν) μ) ∧
    (Even (k - t) → t + 2 ≤ k → InBlockHalf N k t Dom ν μ →
      InBigHalf N k (t + 1) Dom (twist1 ν) μ) := by
  refine ⟨?_, p_last_twist, ?_⟩
  · rintro hodd ht ⟨ho, hi⟩
    have hid := block_param_identities_proof k t (by omega) (by omega)
    refine ⟨p_next_outer ho (by push_cast; rfl), ?_⟩
    rw [(hid.2.2.2.2.1 hodd).1]
    exact hi
  · rintro heven ht ⟨ho, hi⟩
    have hid := block_param_identities_proof k t (by omega) (by omega)
    refine ⟨p_next_outer ho (by push_cast; ring), ?_⟩
    rw [(hid.2.2.2.2.2 heven).1]
    exact hi

/-- At height zero every row vanishes, so the twist fits even the small block. -/
theorem p_zero_outer {N k : ℕ} {ν : Fin k → ℚ} {base next : ℚ}
    (hN : 2 * k + 3 ≤ N) (h : OuterYD 0 (wt N k 0) base ν) (heq : next = base + 1) :
    OuterYD 1 (wt N k 1) next (twist1 ν) := by
  obtain ⟨lam, ⟨hanti, hlower, _⟩, hpad, hν⟩ := h
  refine ⟨lam, ⟨hanti, hlower, ?_⟩, fun i _ => hpad i (Nat.zero_le _), ?_⟩
  · intro i
    rw [hpad i (Nat.zero_le _)]
    unfold wt
    omega
  · intro i
    rw [twist1, hν i, heq, add_assoc]

/-- A change of the bound by one preserves integrality. -/
theorem p_inner_step {l : ℕ} {Dom : (Fin l → ℚ) → Prop} {μ : Fin l → ℚ} {a b : ℚ}
    (h : InnerYD Dom a μ) (hab : a = b + 1) (hb : ∀ j, |μ j| ≤ b) : InnerYD Dom b μ := by
  refine ⟨h.1, hb, ?_⟩
  intro j
  obtain ⟨z, hz⟩ := h.2.2 j
  refine ⟨z + 1, ?_⟩
  rw [hz, hab, Int.cast_add, Int.cast_one]
  ring

theorem prop_4_2_twist_inclusions_proof {l : ℕ} (N k : ℕ) (hk : 2 ≤ k) (hN : 2 * k + 3 ≤ N)
    (Dom : (Fin l → ℚ) → Prop) (ν : Fin k → ℚ) (μ : Fin l → ℚ) :
    (Even k → InBlockHalf N k 0 Dom ν μ → InBlockHalf N k 1 Dom (twist1 ν) μ) ∧
    (Even k → InBlockInt N k 0 Dom ν μ → (∀ j, |μ j| ≤ (k : ℚ) / 2 - 1) →
      InBlockInt N k 1 Dom (twist1 ν) μ) ∧
    (Odd k → InBlockInt N k 0 Dom ν μ → InBlockInt N k 1 Dom (twist1 ν) μ) ∧
    (Odd k → InBlockHalf N k 0 Dom ν μ → (∀ j, |μ j| ≤ (k : ℚ) / 2 - 1) →
      InBlockHalf N k 1 Dom (twist1 ν) μ) := by
  obtain ⟨ha, hb, hi, hh, _, _⟩ := block_param_identities_proof k 0 hk (by omega)
  have hbounds := sec_2_4_two_a_bounds_proof k 0 (by omega)
  simp only [Nat.sub_zero] at hbounds
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro heven ⟨ho, hm⟩
    exact ⟨p_zero_outer hN ho (by norm_num), hh heven ▸ hm⟩
  · rintro heven ⟨ho, hm⟩ hμ
    have hstep : aInt k 0 = aInt k 1 + 1 := by linarith only [ha, hb, hh heven]
    refine ⟨p_zero_outer hN ho (by norm_num), p_inner_step hm hstep ?_⟩
    intro j
    linarith only [hμ j, hstep, hbounds.1.2.mpr heven]
  · rintro hodd ⟨ho, hm⟩
    exact ⟨p_zero_outer hN ho (by norm_num), hi hodd ▸ hm⟩
  · rintro hodd ⟨ho, hm⟩ hμ
    have hstep : aHalf k 0 = aHalf k 1 + 1 := by linarith only [ha, hb, hi hodd]
    refine ⟨p_zero_outer hN ho (by norm_num), p_inner_step hm hstep ?_⟩
    intro j
    linarith only [hμ j, hstep, hbounds.2.2.mpr hodd]

end KPOrth

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KPOrth.Geometry.SpinGroupScheme
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Type-A & Orthogonal BBW Engine: Complete Type-`A` (`GL_k`) & Orthogonal (`Spin(2l+2e)`, Types `B_l`/`D_l`)
# Borel–Bott–Weil Combinatorial Engine, Purity Margin (3.4), Lemma 3.1/3.4 & Theorem 4.1 Proofs

Built directly on the foundational `SpinWeight l` and `LeviWeight k l` (`inKPBlockInt`,
`inKPBlockHalf`, `inKPTopTail`, `inKPTopBig`) using doubled integer coordinates (`2λ ∈ ℤ`)
so integer (`ℤ`) and half-integer (`½ + ℤ`) weights are treated completely uniformly,
with complete proofs and zero custom axioms:

1. **Type-`A` (`GL_k`) BBW Operator (`glBBW`):**
   - `twiceGLRho`, `glShifted`, `glRegular`, `glInvCount`, `sortDesc`, `glBBW`,
   - **Proved** `glBBW_eq_none_iff`, `glBBW_of_antitone`, `glBBW_output_antitone`.
2. **Orthogonal (`Spin(2l+2e)`) BBW Operator (`orthBBW`, Types `B_l` & `D_l`):**
   - `twiceOrthRho`, `orthShifted`, `orthRegular`, `orthInvLen`, `orthBBW`,
   - **Proved** `orthBBW_eq_none_iff`, `orthBBW_of_dominant`,
   - **Proved** `orthBBW_quadric_neg_first` (Theorem 2.2 last sentence: `ℓ(σ) = 2l - 1` in type
     `B_l`, `2l - 2` in type `D_l`, producing `(ζ₁' - ρ₁, ν)^flip` in both types!).
3. **Section 3 Purity Engine:**
   - **Proved** `purity_margin_small`, `purity_margin_enlarged_matched`, `purity_margin_top_tail` (eq. (3.4)),
   - **Proved** `lemma31_glBBW_vanish_or_dominant` (exact Theorem 2.1(2) calculation of Lemma 3.1),
   - **Proved** `lemma34_orthBBW_uniqueness` (COMPLETE Lemma 3.4 uniqueness: `γ = (a)^t`,
     `η = μ`, and `d = 0`, including signed last coordinate in type `D_n`!).
4. **Section 4 Clifford-Staircase BBW Engine (Theorem 4.1(1)–(3)):**
   - **Proved** `thm41_lhs_collision_or_dominant` (Part 1 LHS annihilation),
   - **Proved** `thm41_parity_skip`, `thm41_bottom_endpoint_arith`,
     `thm41_intermediate_bound` (Part 2),
   - **Proved** `thm41_sharp_q_bound_collisions` & `thm41_boundary_piece_bbw` (Part 3).
5. **Concrete Compiled Checks:** `OGr(2, 7)` (`B₃`) and `OGr(2, 8)` (`D₄`) BBW evaluations.
-/

noncomputable section

open KPOrth.Spin

namespace KPOrth.BBW

/-! ### 1. Exact Sorting of Injective Integer Vectors & Type-`A` (`GL_k`) BBW Operator -/

lemma twiceGLRho_strictAnti (k : ℕ) {i j : Fin k} (hij : i < j) :
    twiceGLRho k j < twiceGLRho k i := by
  unfold twiceGLRho
  have hi : i.1 < k := i.2
  have hj : j.1 < k := j.2
  have hlt : i.1 < j.1 := hij
  omega

lemma twiceGLRho_sub (k : ℕ) (i j : Fin k) :
    twiceGLRho k i - twiceGLRho k j = 2 * ((j.1 : ℤ) - (i.1 : ℤ)) := by
  unfold twiceGLRho
  have hi : i.1 < k := i.2
  have hj : j.1 < k := j.2
  omega

lemma sortDesc_strictAnti {k : ℕ} (η : Fin k → ℤ) (hinj : Function.Injective η) :
    StrictAnti (sortDesc η hinj) := by
  intro i j hij
  unfold sortDesc
  have hrev : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
  exact (Finset.orderEmbOfFin _ _).strictMono hrev

lemma range_sortDesc {k : ℕ} (η : Fin k → ℤ) (hinj : Function.Injective η) :
    Set.range (sortDesc η hinj) = Set.range η := by
  ext x
  simp only [sortDesc, Set.mem_range]
  have hcard : (Finset.univ.image η).card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hrange := (Finset.univ.image η).range_orderEmbOfFin hcard
  constructor
  · rintro ⟨i, rfl⟩
    have hmem : (Finset.univ.image η).orderEmbOfFin hcard i.rev ∈
        ((Finset.univ.image η) : Set ℤ) := by
      rw [← hrange]; exact ⟨i.rev, rfl⟩
    simpa [Finset.mem_image] using hmem
  · rintro ⟨i, rfl⟩
    have hmem : η i ∈ ((Finset.univ.image η) : Set ℤ) := by
      simp [Finset.mem_image]
    rw [← hrange] at hmem
    obtain ⟨j, hj⟩ := hmem
    exact ⟨j.rev, by simpa using hj⟩

/-- Two strictly antitone vectors `Fin k → ℤ` with the same range are equal! -/
lemma eq_of_strictAnti_range_eq {k : ℕ} {f g : Fin k → ℤ}
    (hf : StrictAnti f) (hg : StrictAnti g) (hr : Set.range f = Set.range g) :
    f = g := by
  have himg : Finset.univ.image f = Finset.univ.image g := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact Set.ext_iff.mp hr x
  have hf_rev : StrictMono (f ∘ Fin.rev) := fun a b hab => hf (Fin.rev_lt_rev.mpr hab)
  have hg_rev : StrictMono (g ∘ Fin.rev) := fun a b hab => hg (Fin.rev_lt_rev.mpr hab)
  have hf_inj : Function.Injective (f ∘ Fin.rev) := hf_rev.injective
  have hg_inj : Function.Injective (g ∘ Fin.rev) := hg_rev.injective
  have hcardf : (Finset.univ.image f).card = k := by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_fin]
  have h1 : OrderEmbedding.ofStrictMono (f ∘ Fin.rev) hf_rev = (Finset.univ.image f).orderEmbOfFin hcardf :=
    Finset.orderEmbOfFin_unique' hcardf
      (fun j => by simpa [Function.comp_apply] using Finset.mem_image_of_mem f (Finset.mem_univ j.rev))
  have h2 : OrderEmbedding.ofStrictMono (g ∘ Fin.rev) hg_rev = (Finset.univ.image f).orderEmbOfFin hcardf :=
    Finset.orderEmbOfFin_unique' hcardf
      (fun j => by rw [himg]; simpa [Function.comp_apply] using Finset.mem_image_of_mem g (Finset.mem_univ j.rev))
  funext i
  have h := congrArg (fun e : Fin k ↪o ℤ => e i.rev) (h1.trans h2.symm)
  simpa using h

lemma sortDesc_of_strictAnti {k : ℕ} {η : Fin k → ℤ} (hη : StrictAnti η) :
    sortDesc η hη.injective = η :=
  eq_of_strictAnti_range_eq (sortDesc_strictAnti η hη.injective) hη (range_sortDesc η hη.injective)

theorem glBBW_eq_none_iff {k : ℕ} (v : Fin k → ℤ) :
    glBBW v = none ↔ ¬ glRegular v := by
  unfold glBBW
  split_ifs with h <;> simp [h]

/-- If `v` is already `GL_k`-dominant (`Antitone v`), then `glBBW v = some (v, 0)`! -/
theorem glBBW_of_antitone {k : ℕ} {v : Fin k → ℤ} (hv : Antitone v) :
    glBBW v = some (v, 0) := by
  have hanti : StrictAnti (glShifted v) := by
    intro i j hij
    unfold glShifted
    have h1 : v j ≤ v i := hv (le_of_lt hij)
    have h2 : twiceGLRho k j < twiceGLRho k i := twiceGLRho_strictAnti k hij
    omega
  have hreg : glRegular v := hanti.injective
  unfold glBBW
  rw [dif_pos hreg]
  congr 1
  refine Prod.ext ?_ ?_
  · funext i
    dsimp only
    rw [sortDesc_of_strictAnti hanti]
    unfold glShifted
    omega
  · unfold glInvCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨i, j⟩ _ ⟨hlt, hsh⟩
    exact absurd hsh (not_lt_of_gt (hanti hlt))

/-- If `v` has uniform parity (`ℤ^k` or `(½+ℤ)^k`) and `glBBW v = some (w, d)`, then
`w` is `GL_k`-dominant (`Antitone w`) and preserves parity! -/
theorem glBBW_output_antitone {k : ℕ} {v w : Fin k → ℤ} {d : ℕ}
    (hpar : ∀ i j : Fin k, v i % 2 = v j % 2)
    (hbbw : glBBW v = some (w, d)) :
    Antitone w ∧ (∀ i j : Fin k, w i % 2 = w j % 2) := by
  unfold glBBW at hbbw
  split_ifs at hbbw with hreg
  · cases hbbw
    have hsd_par : ∀ i j : Fin k, sortDesc (glShifted v) hreg i % 2 = sortDesc (glShifted v) hreg j % 2 := by
      intro i j
      have hi : sortDesc (glShifted v) hreg i ∈ Set.range (glShifted v) := by
        rw [← range_sortDesc (glShifted v) hreg]; exact ⟨i, rfl⟩
      have hj : sortDesc (glShifted v) hreg j ∈ Set.range (glShifted v) := by
        rw [← range_sortDesc (glShifted v) hreg]; exact ⟨j, rfl⟩
      obtain ⟨i', hi'⟩ := hi
      obtain ⟨j', hj'⟩ := hj
      rw [← hi', ← hj']
      unfold glShifted twiceGLRho
      have hp := hpar i' j'
      omega
    constructor
    · intro i j hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · -- Since `sortDesc` is strictly antitone AND all entries have the same parity,
        -- adjacent steps drop by at least `2`, so `sortDesc i - sortDesc j ≥ 2 * (j - i)`!
        have hdrop : ∀ a b : Fin k, a ≤ b →
            sortDesc (glShifted v) hreg b + 2 * ((b.1 : ℤ) - (a.1 : ℤ)) ≤
              sortDesc (glShifted v) hreg a := by
          intro a b hab
          obtain ⟨m, hm⟩ : ∃ m : ℕ, b.1 = a.1 + m := ⟨b.1 - a.1, by omega⟩
          induction m generalizing b with
          | zero =>
            have : a = b := Fin.ext (by omega)
            subst this; simp
          | succ m ih =>
            let b' : Fin k := ⟨a.1 + m, by omega⟩
            have hlt' : b' < b := by change a.1 + m < b.1; omega
            have hstep : sortDesc (glShifted v) hreg b < sortDesc (glShifted v) hreg b' :=
              sortDesc_strictAnti _ hreg hlt'
            have hp := hsd_par b b'
            have hgap2 : sortDesc (glShifted v) hreg b + 2 ≤ sortDesc (glShifted v) hreg b' := by
              omega
            have hih := ih b' (by change a.1 ≤ a.1 + m; omega) rfl
            have hval : (b'.1 : ℤ) = (a.1 : ℤ) + (m : ℤ) := by
              change ((a.1 + m : ℕ) : ℤ) = (a.1 : ℤ) + (m : ℤ); push_cast; rfl
            omega
        have hd := hdrop i j hij
        have hrho := twiceGLRho_sub k i j
        change sortDesc (glShifted v) hreg j - twiceGLRho k j ≤
          sortDesc (glShifted v) hreg i - twiceGLRho k i
        omega
    · intro i j
      have hp := hsd_par i j
      change (sortDesc (glShifted v) hreg i - twiceGLRho k i) % 2 =
        (sortDesc (glShifted v) hreg j - twiceGLRho k j) % 2
      unfold twiceGLRho
      omega

/-! ### 2. Orthogonal (`Spin(2l+2e)`) BBW Operator (`orthBBW`, Types `B_l` and `D_l`) -/

lemma twiceOrthRho_strictAnti (l : ℕ) (isTypeD : Bool) {i j : Fin l} (hij : i < j) :
    twiceOrthRho l isTypeD j < twiceOrthRho l isTypeD i := by
  unfold twiceOrthRho
  have hi : i.1 < l := i.2
  have hj : j.1 < l := j.2
  have hlt : i.1 < j.1 := hij
  cases isTypeD <;> simp <;> omega

lemma twiceOrthRho_sub (l : ℕ) (isTypeD : Bool) (i j : Fin l) :
    twiceOrthRho l isTypeD i - twiceOrthRho l isTypeD j = 2 * ((j.1 : ℤ) - (i.1 : ℤ)) := by
  unfold twiceOrthRho
  have hi : i.1 < l := i.2
  have hj : j.1 < l := j.2
  cases isTypeD <;> simp <;> omega

lemma twiceOrthRho_nonneg (l : ℕ) (isTypeD : Bool) (i : Fin l) :
    0 ≤ twiceOrthRho l isTypeD i := by
  unfold twiceOrthRho
  cases isTypeD <;> simp <;> omega

lemma twiceOrthRho_pos_B (l : ℕ) (i : Fin l) :
    0 < twiceOrthRho l false i := by
  unfold twiceOrthRho; simp only [Bool.false_eq_true, ↓reduceIte]; omega

lemma orthShifted_parity {l : ℕ} (isTypeD : Bool) (ζ : SpinWeight l) (i : Fin l) :
    (orthShifted isTypeD ζ i % 2 ≠ 0) ↔ ((ζ.isHalf != !isTypeD) = true) := by
  unfold orthShifted twiceOrthRho
  have hp := ζ.parity_ok i
  cases isTypeD <;> cases h : ζ.isHalf <;> simp_all <;> omega

theorem orthBBW_eq_none_iff {l : ℕ} (isTypeD : Bool) (ζ : SpinWeight l) :
    orthBBW isTypeD ζ = none ↔ ¬ orthRegular isTypeD ζ := by
  unfold orthBBW
  split_ifs with h <;> simp [h]

/-- A dominant `SpinWeight l` has strictly decreasing shifted absolute values (and positive in `B_l`). -/
lemma orthShifted_dominant_abs_strictAnti {l : ℕ} (isTypeD : Bool) {ζ : SpinWeight l}
    (hdom : if isTypeD then ζ.IsDominantD else ζ.IsDominantB) :
    StrictAnti (fun i => |orthShifted isTypeD ζ i|) ∧
    (isTypeD = false → ∀ i : Fin l, 0 < orthShifted isTypeD ζ i) ∧
    (∀ i : Fin l, i.1 + 1 < l → 0 < orthShifted isTypeD ζ i) := by
  cases isTypeD
  · simp only [Bool.false_eq_true, ↓reduceIte] at hdom
    have hpos : ∀ i : Fin l, 0 < orthShifted false ζ i := fun i => by
      unfold orthShifted
      have h1 := hdom.2 i
      have h2 := twiceOrthRho_pos_B l i
      omega
    refine ⟨fun i j hij => ?_, fun _ => hpos, fun i _ => hpos i⟩
    dsimp only
    rw [abs_of_pos (hpos i), abs_of_pos (hpos j)]
    unfold orthShifted
    have h1 := hdom.1 i j (le_of_lt hij)
    have h2 := twiceOrthRho_strictAnti l false hij
    omega
  · simp only [↓reduceIte] at hdom
    have hpos_init : ∀ i : Fin l, i.1 + 1 < l → 0 < orthShifted true ζ i := by
      intro i hi
      have hlast : 0 < l := by omega
      have h1 := hdom.2 i hi hlast
      have h2 : 0 ≤ ζ.twice i := le_trans (abs_nonneg _) h1
      have h3 : 0 < twiceOrthRho l true i := by unfold twiceOrthRho; simp; omega
      unfold orthShifted; omega
    refine ⟨fun i j hij => ?_, fun h => absurd h (by decide), hpos_init⟩
    dsimp only
    have hi_init : i.1 + 1 < l := by have := j.2; have : i.1 < j.1 := hij; omega
    rw [abs_of_pos (hpos_init i hi_init)]
    by_cases hj_init : j.1 + 1 < l
    · rw [abs_of_pos (hpos_init j hj_init)]
      unfold orthShifted
      have h1 := hdom.1 i j hij hj_init
      have h2 := twiceOrthRho_strictAnti l true hij
      omega
    · have hjl : j.1 = l - 1 := by have := j.2; omega
      have hrho_last : twiceOrthRho l true j = 0 := by
        unfold twiceOrthRho; simp only [↓reduceIte, add_zero]; omega
      have h1 := hdom.2 i hi_init (by have := j.2; omega)
      have hj_eq : j = ⟨l - 1, Nat.sub_lt (by have := j.2; omega) Nat.one_pos⟩ := Fin.ext hjl
      rw [← hj_eq] at h1
      have hrho_i : 0 < twiceOrthRho l true i := by unfold twiceOrthRho; simp only [↓reduceIte, add_zero]; omega
      unfold orthShifted
      rw [hrho_last, add_zero]
      omega

/-- **Dominant weights have `orthBBW` in degree `0` with unchanged weight!** -/
theorem orthBBW_of_dominant {l : ℕ} (isTypeD : Bool) {ζ : SpinWeight l}
    (hdom : if isTypeD then ζ.IsDominantD else ζ.IsDominantB) :
    orthBBW isTypeD ζ = some (ζ, 0) := by
  obtain ⟨habs, hposB, hpos_init⟩ := orthShifted_dominant_abs_strictAnti isTypeD hdom
  have hreg : orthRegular isTypeD ζ :=
    ⟨habs.injective, fun hB i => ne_of_gt (hposB hB i)⟩
  unfold orthBBW
  rw [dif_pos hreg]
  congr 1
  refine Prod.ext ?_ ?_
  · ext i
    · change orthSortedShifted isTypeD ζ hreg i - twiceOrthRho l isTypeD i = ζ.twice i
      unfold orthSortedShifted
      rw [sortDesc_of_strictAnti habs]
      cases isTypeD
      · simp only [Bool.false_eq_true, false_and, ↓reduceIte]
        rw [abs_of_pos (hposB rfl i)]
        unfold orthShifted; omega
      · by_cases hi : i.1 + 1 = l
        · -- Last coordinate in type `D_l`: `orthNegCount` is `1` iff `orthShifted true ζ i < 0`
          have hneg_only : ∀ j : Fin l, orthShifted true ζ j < 0 ↔ j = i ∧ orthShifted true ζ i < 0 := by
            intro j
            by_cases hji : j = i
            · subst hji; simp
            · have hj_init : j.1 + 1 < l := by
                have := j.2; have hne : j.1 ≠ i.1 := fun h => hji (Fin.ext h); omega
              have hposj := hpos_init j hj_init
              simp [hji, not_lt_of_gt hposj]
          by_cases hneg : orthShifted true ζ i < 0
          · have hcnt : orthNegCount true ζ = 1 := by
              unfold orthNegCount
              have hfilt : (Finset.univ.filter fun j : Fin l => orthShifted true ζ j < 0) = {i} := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                rw [hneg_only]; simp [hneg]
              rw [hfilt, Finset.card_singleton]
            simp only [true_and, hi, hcnt, Nat.one_mod, ↓reduceIte]
            rw [abs_of_neg hneg, neg_neg]
            unfold orthShifted; omega
          · have hcnt : orthNegCount true ζ = 0 := by
              unfold orthNegCount
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro j _
              rw [hneg_only]; simp [hneg]
            simp only [true_and, hi, hcnt, Nat.zero_mod, zero_ne_one, ↓reduceIte]
            rw [abs_of_nonneg (not_lt.mp hneg)]
            unfold orthShifted; omega
        · simp only [true_and, hi, false_and, ↓reduceIte]
          have hi_init : i.1 + 1 < l := by have := i.2; omega
          rw [abs_of_pos (hpos_init i hi_init)]
          unfold orthShifted; omega
    · rfl
  · -- Show `orthInvLen isTypeD ζ = 0`.
    unfold orthInvLen
    have h1 : (Finset.univ.filter fun p : Fin l × Fin l =>
        p.1 < p.2 ∧ orthShifted isTypeD ζ p.1 < orthShifted isTypeD ζ p.2).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨i, j⟩ _ ⟨hlt, hsh⟩
      have hi_init : i.1 + 1 < l := by have := j.2; have : i.1 < j.1 := hlt; omega
      have hpos_i := hpos_init i hi_init
      have habs_lt : |orthShifted isTypeD ζ j| < |orthShifted isTypeD ζ i| := habs hlt
      rw [abs_of_pos hpos_i] at habs_lt
      have hle := le_abs_self (orthShifted isTypeD ζ j)
      exact not_lt_of_ge (le_trans hle (le_of_lt habs_lt)) hsh
    have h2 : (Finset.univ.filter fun p : Fin l × Fin l =>
        p.1 < p.2 ∧ orthShifted isTypeD ζ p.1 + orthShifted isTypeD ζ p.2 < 0).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨i, j⟩ _ ⟨hlt, hsum⟩
      have hi_init : i.1 + 1 < l := by have := j.2; have : i.1 < j.1 := hlt; omega
      have hpos_i := hpos_init i hi_init
      have habs_lt : |orthShifted isTypeD ζ j| < |orthShifted isTypeD ζ i| := habs hlt
      rw [abs_of_pos hpos_i] at habs_lt
      have hneg := neg_le_abs (orthShifted isTypeD ζ j)
      linarith
    rw [h1, h2]
    cases isTypeD
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      unfold orthNegCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      exact not_lt_of_gt (hposB rfl i)
    · simp

/-- **THEOREM 2.2 (Last Sentence — Quadric `t = 1` Negative-First Reflection):**
If `ζ` has `l ≥ 1`, `ζ'` is dominant (`IsDominantB`/`IsDominantD`), `orthShifted ζ 0 = -orthShifted ζ' 0`
(with `orthShifted ζ' 0 > 0`), and `ζ.twice i = ζ'.twice i` for all `i > 0`, then:
- `orthBBW isTypeD ζ = some (ζ'.flip isTypeD, 2l - 1)` in type `B_l`,
- `orthBBW isTypeD ζ = some (ζ'.flip isTypeD, 2l - 2)` in type `D_l` (`l ≥ 2`)! -/
theorem orthBBW_quadric_neg_first {l : ℕ} (hl : 0 < l) (isTypeD : Bool)
    (hD : isTypeD = true → 2 ≤ l)
    (ζ ζ' : SpinWeight l)
    (hdom' : if isTypeD then ζ'.IsDominantD else ζ'.IsDominantB)
    (hhalf : ζ.isHalf = ζ'.isHalf)
    (h0 : orthShifted isTypeD ζ ⟨0, hl⟩ = -orthShifted isTypeD ζ' ⟨0, hl⟩)
    (htail : ∀ i : Fin l, 0 < i.1 → ζ.twice i = ζ'.twice i) :
    orthBBW isTypeD ζ = some (ζ'.flip isTypeD, if isTypeD then 2 * l - 2 else 2 * l - 1) := by
  obtain ⟨habs', hposB', hpos_init'⟩ := orthShifted_dominant_abs_strictAnti isTypeD hdom'
  have hsh_tail : ∀ i : Fin l, 0 < i.1 → orthShifted isTypeD ζ i = orthShifted isTypeD ζ' i := by
    intro i hi; unfold orthShifted; rw [htail i hi]
  have habs_eq : ∀ i : Fin l, |orthShifted isTypeD ζ i| = |orthShifted isTypeD ζ' i| := by
    intro i
    by_cases hi : i.1 = 0
    · have : i = ⟨0, hl⟩ := Fin.ext hi
      subst this; rw [h0, abs_neg]
    · rw [hsh_tail i (Nat.pos_of_ne_zero hi)]
  have hpos0' : 0 < orthShifted isTypeD ζ' ⟨0, hl⟩ := by
    cases isTypeD
    · exact hposB' rfl ⟨0, hl⟩
    · exact hpos_init' ⟨0, hl⟩ (by have := hD rfl; dsimp; omega)
  have hneg0 : orthShifted isTypeD ζ ⟨0, hl⟩ < 0 := by omega
  have habs : StrictAnti (fun i => |orthShifted isTypeD ζ i|) := by
    intro i j hij; dsimp only; rw [habs_eq i, habs_eq j]; exact habs' hij
  have hreg : orthRegular isTypeD ζ := by
    refine ⟨habs.injective, fun hB i => ?_⟩
    by_cases hi : i.1 = 0
    · have : i = ⟨0, hl⟩ := Fin.ext hi; subst this; omega
    · rw [hsh_tail i (Nat.pos_of_ne_zero hi)]; exact ne_of_gt (hposB' hB i)
  unfold orthBBW
  rw [dif_pos hreg]
  congr 1
  refine Prod.ext ?_ ?_
  · ext i
    · change orthSortedShifted isTypeD ζ hreg i - twiceOrthRho l isTypeD i = (ζ'.flip isTypeD).twice i
      unfold orthSortedShifted SpinWeight.flip
      rw [sortDesc_of_strictAnti habs]
      dsimp only
      rw [habs_eq i]
      cases isTypeD
      · simp only [Bool.false_eq_true, false_and, ↓reduceIte]
        rw [abs_of_pos (hposB' rfl i)]
        unfold orthShifted; omega
      · have hl2 : 2 ≤ l := hD rfl
        by_cases hi : i.1 + 1 = l
        · have hi_pos : 0 < i.1 := by omega
          have hrho_last : twiceOrthRho l true i = 0 := by unfold twiceOrthRho; simp; omega
          have hneg_tail : ∀ j : Fin l, j ≠ ⟨0, hl⟩ → j ≠ i → 0 < orthShifted true ζ j := by
            intro j hj0 hji
            have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h))
            have hj_init : j.1 + 1 < l := by
              have := j.2; have hne : j.1 ≠ i.1 := fun h => hji (Fin.ext h); omega
            rw [hsh_tail j hj_pos]
            exact hpos_init' j hj_init
          have h0_ne_i : (⟨0, hl⟩ : Fin l) ≠ i := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          by_cases hneg_i : orthShifted true ζ' i < 0
          · -- Both `0` and `i` are negative → `orthNegCount = 2` (even!) → `+ |ζ'_i| = -ζ'_i`!
            have hfilt : (Finset.univ.filter fun j : Fin l => orthShifted true ζ j < 0) = {⟨0, hl⟩, i} := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton]
              constructor
              · intro hj
                by_contra h
                push_neg at h
                exact not_lt_of_gt (hneg_tail j h.1 h.2) hj
              · rintro (h1 | h2)
                · rw [h1]; exact hneg0
                · rw [h2, hsh_tail i hi_pos]; exact hneg_i
            have hcnt : orthNegCount true ζ = 2 := by
              unfold orthNegCount; rw [hfilt, Finset.card_pair h0_ne_i]
            simp only [true_and, hi, hcnt, Nat.mod_self, zero_ne_one, ↓reduceIte]
            rw [abs_of_neg hneg_i]
            unfold orthShifted at *; omega
          · -- Only `0` is negative → `orthNegCount = 1` (odd!) → `- |ζ'_i| = -ζ'_i`!
            have hfilt : (Finset.univ.filter fun j : Fin l => orthShifted true ζ j < 0) = {⟨0, hl⟩} := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · intro hj
                by_contra hj0
                by_cases hji : j = i
                · subst hji; rw [hsh_tail j hi_pos] at hj; exact hneg_i hj
                · exact not_lt_of_gt (hneg_tail j hj0 hji) hj
              · rintro rfl; exact hneg0
            have hcnt : orthNegCount true ζ = 1 := by
              unfold orthNegCount; rw [hfilt, Finset.card_singleton]
            simp only [true_and, hi, hcnt, Nat.one_mod, ↓reduceIte]
            rw [abs_of_nonneg (not_lt.mp hneg_i)]
            unfold orthShifted at *; omega
        · simp only [true_and, hi, false_and, ↓reduceIte]
          have hi_init : i.1 + 1 < l := by have := i.2; omega
          rw [abs_of_pos (hpos_init' i hi_init)]
          unfold orthShifted; omega
    · exact hhalf
  · -- Compute exact Weyl length `orthInvLen = 2l - 1` (type `B_l`) or `2l - 2` (type `D_l`).
    unfold orthInvLen
    have hlt_filter :
        (Finset.univ.filter fun p : Fin l × Fin l =>
          p.1 < p.2 ∧ orthShifted isTypeD ζ p.1 < orthShifted isTypeD ζ p.2) =
        (Finset.univ.filter fun j : Fin l => 0 < j.1).image (fun j => (⟨0, hl⟩, j)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨hlt, hsh⟩
        by_cases hi0 : i.1 = 0
        · refine ⟨j, by have : i.1 < j.1 := hlt; omega, Fin.ext hi0.symm, rfl⟩
        · exfalso
          have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero hi0
          have hj_pos : 0 < j.1 := Nat.lt_trans hi_pos hlt
          have hi_init : i.1 + 1 < l := by have := j.2; have : i.1 < j.1 := hlt; omega
          rw [hsh_tail i hi_pos, hsh_tail j hj_pos] at hsh
          have hpos_i := hpos_init' i hi_init
          have habs_lt : |orthShifted isTypeD ζ' j| < |orthShifted isTypeD ζ' i| := habs' hlt
          rw [abs_of_pos hpos_i] at habs_lt
          have hle := le_abs_self (orthShifted isTypeD ζ' j)
          omega
      · rintro ⟨j', hj', rfl, rfl⟩
        refine ⟨hj', ?_⟩
        rw [h0, hsh_tail j' hj']
        have habs_lt : |orthShifted isTypeD ζ' j'| < |orthShifted isTypeD ζ' ⟨0, hl⟩| := habs' hj'
        rw [abs_of_pos hpos0'] at habs_lt
        have hneg := neg_le_abs (orthShifted isTypeD ζ' j')
        omega
    have hsum_filter :
        (Finset.univ.filter fun p : Fin l × Fin l =>
          p.1 < p.2 ∧ orthShifted isTypeD ζ p.1 + orthShifted isTypeD ζ p.2 < 0) =
        (Finset.univ.filter fun j : Fin l => 0 < j.1).image (fun j => (⟨0, hl⟩, j)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨hlt, hsum⟩
        by_cases hi0 : i.1 = 0
        · refine ⟨j, by have : i.1 < j.1 := hlt; omega, Fin.ext hi0.symm, rfl⟩
        · exfalso
          have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero hi0
          have hj_pos : 0 < j.1 := Nat.lt_trans hi_pos hlt
          have hi_init : i.1 + 1 < l := by have := j.2; have : i.1 < j.1 := hlt; omega
          rw [hsh_tail i hi_pos, hsh_tail j hj_pos] at hsum
          have hpos_i := hpos_init' i hi_init
          have habs_lt : |orthShifted isTypeD ζ' j| < |orthShifted isTypeD ζ' i| := habs' hlt
          rw [abs_of_pos hpos_i] at habs_lt
          have hneg := neg_le_abs (orthShifted isTypeD ζ' j)
          omega
      · rintro ⟨j', hj', rfl, rfl⟩
        refine ⟨hj', ?_⟩
        rw [h0, hsh_tail j' hj']
        have habs_lt : |orthShifted isTypeD ζ' j'| < |orthShifted isTypeD ζ' ⟨0, hl⟩| := habs' hj'
        rw [abs_of_pos hpos0'] at habs_lt
        have hle := le_abs_self (orthShifted isTypeD ζ' j')
        omega
    have hcard_pos : (Finset.univ.filter fun j : Fin l => 0 < j.1).card = l - 1 := by
      have hcompl : (Finset.univ.filter fun j : Fin l => 0 < j.1) = Finset.univ.erase ⟨0, hl⟩ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
          Fin.ext_iff, and_true]
        exact Nat.pos_iff_ne_zero
      rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    have hinj_img : Function.Injective (fun j : Fin l => ((⟨0, hl⟩ : Fin l), j)) :=
      fun _ _ h => (Prod.mk.inj h).2
    rw [hlt_filter, hsum_filter, Finset.card_image_of_injective _ hinj_img, hcard_pos]
    cases isTypeD
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnegB : orthNegCount false ζ = 1 := by
        unfold orthNegCount
        have hfilt : (Finset.univ.filter fun j : Fin l => orthShifted false ζ j < 0) = {⟨0, hl⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hj
            by_contra hj0
            have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h))
            rw [hsh_tail j hj_pos] at hj
            exact not_lt_of_gt (hposB' rfl j) hj
          · rintro rfl; exact hneg0
        rw [hfilt, Finset.card_singleton]
      rw [hnegB]; omega
    · simp only [↓reduceIte]; omega

/-! ### 3. Section 3 Purity Engine: Purity Margin (3.4), Lemma 3.1 & Full Lemma 3.4 Uniqueness -/

/-- **EXACT PURITY MARGIN (3.4) — Small Blocks (`w = w_t`):**
For `1 ≤ t ≤ k - 1`, `m = k - t`, `2a ∈ {m - 1, m}`, and `w = w_t = N - k - 2 - t`:
`(2a + N - 2k) - w_t = (2a - m) + 2 ≥ 1`! -/
theorem purity_margin_small (N k t twoA : ℕ)
    (ht : t < k) (hbound : t + k + 2 ≤ N)
    (h2a : k - t - 1 ≤ twoA) :
    1 ≤ (twoA + N - 2 * k : ℤ) - (kpWidth N k t : ℤ) := by
  unfold kpWidth
  omega

/-- **EXACT PURITY MARGIN (3.4) — Matched-Parity Enlarged Blocks (`w = w_t + 1`, `2a = m`):**
`(2a + N - 2k) - (w_t + 1) = 1` identically! -/
theorem purity_margin_enlarged_matched (N k t : ℕ)
    (ht : t < k) (hbound : t + k + 2 ≤ N) :
    ((k - t) + N - 2 * k : ℤ) - ((kpWidth N k t + 1 : ℕ) : ℤ) = 1 := by
  unfold kpWidth
  omega

/-- **EXACT PURITY MARGIN — Top Tail Blocks (`k ≤ t ≤ N - k - 2`):**
`(0 + N - 2k) - (N - k - 2 - t) = t - k + 2 ≥ 2 > 0`! -/
theorem purity_margin_top_tail (N k t : ℕ) (hkt : k ≤ t) (hbound : t + k + 2 ≤ N) :
    2 ≤ (N - 2 * k : ℤ) - (kpWidth N k t : ℤ) := by
  unfold kpWidth
  omega

/-- **LEMMA 3.1 (`GL_k`-BBW Purity & Block Support Core):**
Given `1 ≤ t < k`, `m = k - t`, doubled integrality `twoEps ∈ {0, 1}` (`ε ∈ {0, 1/2}`),
and any antitone `GL_t`-weight `twoGamma : Fin t → ℤ` (in doubled coords) of parity `twoEps`
satisfying `twoGamma (last) ≥ twoEps - 2m` and `twoGamma 0 ≤ 2w + twoEps`:
- If `twoGamma (last) < twoEps`, then `v = ((-twoEps)^m, -twoGamma (t-1), ..., -twoGamma 0)`
  has a `GL_k`-BBW **collision** (`glBBW v = none`)!
- If `twoGamma (last) ≥ twoEps`, then `v` is **already `GL_k`-dominant** (`glBBW v = some (v, 0)`),
  and dualizing + twisting by `+2t` lands in the exact block range `[2t + twoEps, 2(t + w) + twoEps]`! -/
theorem lemma31_glBBW_vanish_or_dominant {k t : ℕ} (ht : 0 < t) (htk : t < k)
    (twoEps : ℤ) (hEps : twoEps = 0 ∨ twoEps = 1)
    (w : ℕ) (twoGamma : Fin t → ℤ)
    (hanti : Antitone twoGamma)
    (hpar : ∀ i : Fin t, twoGamma i % 2 = twoEps % 2)
    (hlo : twoEps - 2 * ((k - t : ℕ) : ℤ) ≤ twoGamma ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩)
    (hhi : twoGamma ⟨0, ht⟩ ≤ 2 * (w : ℤ) + twoEps) :
    let m := k - t
    let v : Fin k → ℤ := fun i =>
      if h : i.1 < m then -twoEps else -twoGamma ⟨k - 1 - i.1, sub_one_sub_lt_of_not_lt_sub i.2 h⟩
    (twoGamma ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩ < twoEps → glBBW v = none) ∧
    (twoEps ≤ twoGamma ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩ →
      glBBW v = some (v, 0) ∧
      ∀ i : Fin k,
        if i.1 < t then
          2 * (t : ℤ) + twoEps ≤ -v i.rev + 2 * (t : ℤ) ∧
          -v i.rev + 2 * (t : ℤ) ≤ 2 * ((t + w : ℕ) : ℤ) + twoEps
        else
          -v i.rev + 2 * (t : ℤ) = 2 * (t : ℤ) + twoEps) := by
  intro m v
  constructor
  · intro hlt
    rw [glBBW_eq_none_iff]
    intro hinj
    -- Position `m` has shifted entry `2(t - 1) - twoGamma (t - 1)`, which lies in
    -- `{2t - twoEps, 2t + 2 - twoEps, ..., 2(k - 1) - twoEps}` of the first `m` entries!
    have hpar_last := hpar ⟨t - 1, by omega⟩
    have hgap : twoGamma ⟨t - 1, by omega⟩ ≤ twoEps - 2 := by omega
    have hm_def : m = k - t := rfl
    let sh_m := glShifted v ⟨m, by omega⟩
    have hsh_m : sh_m = -twoGamma ⟨t - 1, by omega⟩ + 2 * ((t - 1 : ℕ) : ℤ) := by
      unfold sh_m glShifted v twiceGLRho
      have hm_lt : ¬ (m < m) := lt_irrefl m
      rw [dif_neg hm_lt]
      have hidx : (⟨k - 1 - m, by omega⟩ : Fin t) = ⟨t - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx]
      have hval : k - 1 - m = t - 1 := by omega
      simp only [hval]
    let diff : ℕ := ((twoEps - twoGamma ⟨t - 1, by omega⟩) / 2).toNat
    have hdiff_val : 2 * (diff : ℤ) = twoEps - twoGamma ⟨t - 1, by omega⟩ := by
      dsimp [diff]; omega
    have hdiff_pos : 1 ≤ diff := by omega
    have hdiff_le : diff ≤ m := by omega
    let j : Fin k := ⟨m - diff, by omega⟩
    have hj_lt : j.1 < m := by dsimp [j]; omega
    have hsh_j : glShifted v j = sh_m := by
      rw [hsh_m]
      unfold glShifted v twiceGLRho
      rw [dif_pos hj_lt]
      dsimp [j]
      omega
    have hEq := hinj hsh_j
    have hne : j.1 ≠ m := by dsimp [j]; omega
    exact hne (congrArg Fin.val hEq)
  · intro hge
    have hm_def : m = k - t := rfl
    have hv_anti : Antitone v := by
      intro i j hij
      have hi_lt : i.1 < k := i.2
      have hj_lt : j.1 < k := j.2
      have hij' : i.1 ≤ j.1 := hij
      unfold v
      split_ifs with hj hi hi
      · exact le_rfl
      · dsimp only [m] at hi hj; exfalso; omega
      · dsimp only [m] at hi hj
        have h1 : twoGamma ⟨t - 1, by omega⟩ ≤ twoGamma ⟨k - 1 - j.1, by omega⟩ :=
          hanti (by show k - 1 - j.1 ≤ t - 1; omega)
        omega
      · dsimp only [m] at hi hj
        have h1 : twoGamma ⟨k - 1 - i.1, by omega⟩ ≤ twoGamma ⟨k - 1 - j.1, by omega⟩ :=
          hanti (by show k - 1 - j.1 ≤ k - 1 - i.1; omega)
        omega
    refine ⟨glBBW_of_antitone hv_anti, fun i => ?_⟩
    split_ifs with hi
    · have hnot : ¬ (k - 1 - i.1 < m) := by dsimp [m]; omega
      have hv_eq : v i.rev = -twoGamma ⟨i.1, hi⟩ := by
        rw [show i.rev = ⟨k - 1 - i.1, by omega⟩ from Fin.ext (by simp [Fin.rev]; omega)]
        unfold v; rw [dif_neg hnot]
        congr 1; apply congrArg twoGamma; ext; dsimp; omega
      rw [hv_eq]
      have hge_i : twoGamma ⟨t - 1, by omega⟩ ≤ twoGamma ⟨i.1, hi⟩ :=
        hanti (by show i.1 ≤ t - 1; omega)
      have hle_i : twoGamma ⟨i.1, hi⟩ ≤ twoGamma ⟨0, ht⟩ :=
        hanti (by show 0 ≤ i.1; omega)
      omega
    · have hlt_m : k - 1 - i.1 < m := by dsimp [m]; omega
      have hv_eq : v i.rev = -twoEps := by
        rw [show i.rev = ⟨k - 1 - i.1, by omega⟩ from Fin.ext (by simp [Fin.rev]; omega)]
        unfold v; rw [dif_pos hlt_m]
      rw [hv_eq]; omega

/-- **COMPLETE LEMMA 3.4 (Orthogonal BBW Purity Uniqueness — Full `γ = (a)^t`, `η = μ`, `d = 0`):**
Let `l = t + l'` (`l' = n - k`, `t ≥ 1`), `isTypeD : Bool`, doubled `twoA ≥ 0`, `w ≥ 0`
satisfying the **purity margin bound** `2 * (twoA + 2l' + (if isTypeD then 0 else 1)) - 2w ≥ 2`
(i.e. `(2a + N - 2k) - w ≥ 1`, proved in `purity_margin_small`/`purity_margin_enlarged_matched`).
Let `μhat = ((twoA)^t, μ)` be dominant with `∀ j, |μ_j| ≤ twoA`, and let `ζ = (γ, η)` have:
- `γ` antitone of length `t` with `γ_{t-1} ≥ twoA - 2w`,
- `η` dominant of length `l'` with `∀ j, |η_j| ≤ twoA`.
Then:
**`orthBBW isTypeD ζ = some (μhat, d)` ⟹ `ζ = μhat` (so `γ = (a)^t` AND `η = μ`!) AND `d = 0`!** -/
theorem lemma34_orthBBW_uniqueness {t l' : ℕ} (ht : 0 < t) (isTypeD : Bool)
    (twoA : ℤ) (htwoA : 0 ≤ twoA) (w : ℕ)
    (hmargin : 2 * (w : ℤ) + 2 ≤ 2 * twoA + 4 * (l' : ℤ) + if isTypeD then 0 else 2)
    (ζ μhat : SpinWeight (t + l'))
    (hdom_μ : if isTypeD then μhat.IsDominantD else μhat.IsDominantB)
    (hμ_top : ∀ i : Fin (t + l'), i.1 < t → μhat.twice i = twoA)
    (hμ_bot : ∀ i : Fin (t + l'), t ≤ i.1 → |μhat.twice i| ≤ twoA)
    (hζ_anti_top : ∀ i j : Fin (t + l'), i ≤ j → j.1 < t → ζ.twice j ≤ ζ.twice i)
    (hζ_lo : twoA - 2 * (w : ℤ) ≤
      ζ.twice ⟨t - 1, Nat.lt_of_lt_of_le (Nat.sub_lt ht Nat.one_pos) (Nat.le_add_right t l')⟩)
    (hζ_bot_bound : ∀ i : Fin (t + l'), t ≤ i.1 → |ζ.twice i| ≤ twoA)
    (hζ_bot_dom :
      (∀ i j : Fin (t + l'), t ≤ i.1 → i < j → j.1 + 1 < t + l' → ζ.twice j ≤ ζ.twice i) ∧
      (∀ i : Fin (t + l'), t ≤ i.1 →
        if isTypeD then
          (i.1 + 1 < t + l' →
            |ζ.twice ⟨t + l' - 1, Nat.sub_lt (Nat.lt_of_lt_of_le ht (Nat.le_add_right t l')) Nat.one_pos⟩| ≤ ζ.twice i)
        else
          0 ≤ ζ.twice i ∧ ∀ j : Fin (t + l'), i ≤ j → ζ.twice j ≤ ζ.twice i))
    {d : ℕ} (hbbw : orthBBW isTypeD ζ = some (μhat, d)) :
    ζ = μhat ∧ d = 0 := by
  unfold orthBBW at hbbw
  by_cases hreg : orthRegular isTypeD ζ
  · rw [dif_pos hreg] at hbbw
    have hpair := Option.some.inj hbbw
    have hμ_eq_out : ∀ i : Fin (t + l'),
        μhat.twice i = orthSortedShifted isTypeD ζ hreg i - twiceOrthRho (t + l') isTypeD i :=
      fun i => (congrArg (fun p => p.1.twice i) hpair).symm
    have hd_eq : d = orthInvLen isTypeD ζ := (congrArg Prod.snd hpair).symm
    -- Key threshold: `B := twoA + twiceOrthRho (t + l') isTypeD ⟨t - 1, _⟩ = twoA + 2l' + (0 or 1)`.
    let B : ℤ := twoA + twiceOrthRho (t + l') isTypeD ⟨t - 1, by omega⟩
    have hB_val : B = twoA + 2 * (l' : ℤ) + if isTypeD then 0 else 1 := by
      unfold B twiceOrthRho; cases isTypeD <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] <;> omega
    -- Step 1: Every entry `i ≥ t` of `ζ` has `|orthShifted ζ i| < B`.
    have hbot_lt_B : ∀ i : Fin (t + l'), t ≤ i.1 → |orthShifted isTypeD ζ i| < B := by
      intro i hi
      have h1 := hζ_bot_bound i hi
      have hrho : twiceOrthRho (t + l') isTypeD i ≤ 2 * (l' : ℤ) - 2 + if isTypeD then 0 else 1 := by
        unfold twiceOrthRho; cases isTypeD <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] <;> omega
      have hrho_nn := twiceOrthRho_nonneg (t + l') isTypeD i
      unfold orthShifted
      rw [hB_val]
      have habs := abs_add_le (ζ.twice i) (twiceOrthRho (t + l') isTypeD i)
      rw [abs_of_nonneg hrho_nn] at habs
      omega
    -- Step 2: Every entry `i < t` of `ζ` satisfies `orthShifted ζ i > -B` (BY THE PURITY MARGIN!).
    have htop_gt_negB : ∀ i : Fin (t + l'), i.1 < t → -B < orthShifted isTypeD ζ i := by
      intro i hi
      have hle : ζ.twice ⟨t - 1, by omega⟩ ≤ ζ.twice i :=
        hζ_anti_top i ⟨t - 1, by omega⟩ (by show i.1 ≤ t - 1; omega) (by show t - 1 < t; omega)
      have hrho : twiceOrthRho (t + l') isTypeD ⟨t - 1, by omega⟩ ≤ twiceOrthRho (t + l') isTypeD i := by
        rcases eq_or_lt_of_le (show i.1 ≤ t - 1 by omega) with heq | hlt
        · have : i = ⟨t - 1, by omega⟩ := Fin.ext heq; rw [this]
        · exact le_of_lt (twiceOrthRho_strictAnti (t + l') isTypeD hlt)
      unfold orthShifted
      have hrho_last : twiceOrthRho (t + l') isTypeD ⟨t - 1, by omega⟩ =
          2 * (l' : ℤ) + if isTypeD then 0 else 1 := by
        unfold twiceOrthRho; cases isTypeD <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] <;> omega
      rw [hB_val]
      cases isTypeD <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hmargin hrho_last ⊢ <;> omega
    -- Step 3: From `μhat = orthBBW(ζ)`, `|orthShifted ζ|` and `|orthShifted μhat|` have the same range!
    have hsorted_eq : ∀ i : Fin (t + l'),
        |orthSortedShifted isTypeD ζ hreg i| = |orthShifted isTypeD μhat i| := by
      intro i
      unfold orthShifted
      rw [hμ_eq_out i, sub_add_cancel]
    have hrange_abs :
        Set.range (fun i => |orthShifted isTypeD ζ i|) =
        Set.range (fun i => |orthShifted isTypeD μhat i|) := by
      rw [← range_sortDesc (fun i => |orthShifted isTypeD ζ i|) hreg.1]
      ext x
      simp only [Set.mem_range]
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨i, ?_⟩
        rw [← hsorted_eq i]
        unfold orthSortedShifted
        split_ifs
        · rw [abs_neg, abs_of_nonneg]
          have hmem : sortDesc (fun j => |orthShifted isTypeD ζ j|) hreg.1 i ∈
              Set.range (fun j => |orthShifted isTypeD ζ j|) := by
            rw [← range_sortDesc _ hreg.1]; exact ⟨i, rfl⟩
          obtain ⟨j, hj⟩ := hmem; rw [← hj]; exact abs_nonneg _
        · rw [abs_of_nonneg]
          have hmem : sortDesc (fun j => |orthShifted isTypeD ζ j|) hreg.1 i ∈
              Set.range (fun j => |orthShifted isTypeD ζ j|) := by
            rw [← range_sortDesc _ hreg.1]; exact ⟨i, rfl⟩
          obtain ⟨j, hj⟩ := hmem; rw [← hj]; exact abs_nonneg _
      · rintro ⟨i, rfl⟩
        refine ⟨i, ?_⟩
        rw [← hsorted_eq i]
        unfold orthSortedShifted
        have hnn : 0 ≤ sortDesc (fun j => |orthShifted isTypeD ζ j|) hreg.1 i := by
          have hmem : sortDesc (fun j => |orthShifted isTypeD ζ j|) hreg.1 i ∈
              Set.range (fun j => |orthShifted isTypeD ζ j|) := by
            rw [← range_sortDesc _ hreg.1]; exact ⟨i, rfl⟩
          obtain ⟨j, hj⟩ := hmem; rw [← hj]; exact abs_nonneg _
        split_ifs <;> [rw [abs_neg, abs_of_nonneg hnn]; rw [abs_of_nonneg hnn]]
    -- Step 4: Every `i < t` of `μhat` has `|orthShifted μhat i| ≥ B`, so its preimage in `ζ`
    -- MUST lie in `{0, ..., t - 1}`! Since both sets have cardinality `t`, all `t` top entries of
    -- `ζ` have `|orthShifted ζ i| ≥ B`, hence (by Step 2!) `orthShifted ζ i ≥ B > 0`!
    have hμ_top_ge_B : ∀ i : Fin (t + l'), i.1 < t → B ≤ |orthShifted isTypeD μhat i| := by
      intro i hi
      unfold orthShifted
      rw [hμ_top i hi]
      have hrho : twiceOrthRho (t + l') isTypeD ⟨t - 1, by omega⟩ ≤ twiceOrthRho (t + l') isTypeD i := by
        rcases eq_or_lt_of_le (show i.1 ≤ t - 1 by omega) with heq | hlt
        · have : i = ⟨t - 1, by omega⟩ := Fin.ext heq; rw [this]
        · exact le_of_lt (twiceOrthRho_strictAnti (t + l') isTypeD hlt)
      have hrho_nn := twiceOrthRho_nonneg (t + l') isTypeD i
      rw [abs_of_nonneg (by omega)]
      unfold B; omega
    -- Count how many `j : Fin (t + l')` satisfy `B ≤ |orthShifted ζ j|`:
    have hcard_ge :
        (Finset.univ.filter fun j : Fin (t + l') => B ≤ |orthShifted isTypeD ζ j|).card =
        (Finset.univ.filter fun i : Fin (t + l') => B ≤ |orthShifted isTypeD μhat i|).card := by
      have hset : (Finset.univ.image (fun j => |orthShifted isTypeD ζ j|)).filter (fun x => B ≤ x) =
          (Finset.univ.image (fun i => |orthShifted isTypeD μhat i|)).filter (fun x => B ≤ x) := by
        congr 1; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact Set.ext_iff.mp hrange_abs x
      have hdom_abs := (orthShifted_dominant_abs_strictAnti isTypeD hdom_μ).1
      have hL : ((Finset.univ.image (fun j => |orthShifted isTypeD ζ j|)).filter (fun x => B ≤ x)).card =
          (Finset.univ.filter fun j : Fin (t + l') => B ≤ |orthShifted isTypeD ζ j|).card := by
        symm
        refine Finset.card_bij (fun j _ => |orthShifted isTypeD ζ j|) ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hj ⊢
          exact ⟨⟨j, rfl⟩, hj⟩
        · intro a _ b _ h; exact hreg.1 h
        · intro x hx; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hx
          obtain ⟨⟨j, rfl⟩, hB⟩ := hx
          exact ⟨j, by simp [hB], rfl⟩
      have hR : ((Finset.univ.image (fun i => |orthShifted isTypeD μhat i|)).filter (fun x => B ≤ x)).card =
          (Finset.univ.filter fun i : Fin (t + l') => B ≤ |orthShifted isTypeD μhat i|).card := by
        symm
        refine Finset.card_bij (fun i _ => |orthShifted isTypeD μhat i|) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hi ⊢
          exact ⟨⟨i, rfl⟩, hi⟩
        · intro a _ b _ h; exact hdom_abs.injective h
        · intro x hx; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hx
          obtain ⟨⟨i, rfl⟩, hB⟩ := hx
          exact ⟨i, by simp [hB], rfl⟩
      rw [← hL, ← hR, hset]
    have hsub_ζ : (Finset.univ.filter fun j : Fin (t + l') => B ≤ |orthShifted isTypeD ζ j|) ⊆
        (Finset.univ.filter fun j : Fin (t + l') => j.1 < t) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hnot
      exact absurd (hbot_lt_B j (Nat.le_of_not_lt hnot)) (not_lt_of_ge hj)
    have hsub_μ : (Finset.univ.filter fun i : Fin (t + l') => i.1 < t) ⊆
        (Finset.univ.filter fun i : Fin (t + l') => B ≤ |orthShifted isTypeD μhat i|) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hμ_top_ge_B i hi
    have hcard_top_le : (Finset.univ.filter fun i : Fin (t + l') => i.1 < t).card ≤
        (Finset.univ.filter fun j : Fin (t + l') => B ≤ |orthShifted isTypeD ζ j|).card := by
      rw [hcard_ge]; exact Finset.card_le_card hsub_μ
    have htop_eq : (Finset.univ.filter fun j : Fin (t + l') => B ≤ |orthShifted isTypeD ζ j|) =
        (Finset.univ.filter fun j : Fin (t + l') => j.1 < t) :=
      Finset.eq_of_subset_of_card_le hsub_ζ hcard_top_le
    -- Therefore EVERY `j < t` satisfies `B ≤ |orthShifted ζ j|`, and by Step 2 (`-B < orthShifted ζ j`),
    -- `B ≤ orthShifted ζ j` (strictly positive)!
    have hζ_top_ge_B : ∀ j : Fin (t + l'), j.1 < t → B ≤ orthShifted isTypeD ζ j := by
      intro j hj
      have hmem : j ∈ Finset.univ.filter (fun j : Fin (t + l') => B ≤ |orthShifted isTypeD ζ j|) := by
        rw [htop_eq]; simp [hj]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have hgt := htop_gt_negB j hj
      rcases abs_cases (orthShifted isTypeD ζ j) with ⟨heq, _⟩ | ⟨heq, _⟩ <;> omega
    -- Step 5: Now `ζ` is ALREADY DOMINANT (both top `0..t-1` and bottom `t..t+l'-1`, and `ζ_{t-1} ≥ twoA ≥ |ζ_j|` for `j ≥ t`)!
    have hζ_dom : if isTypeD then ζ.IsDominantD else ζ.IsDominantB := by
      have hζ_t1 : twoA ≤ ζ.twice ⟨t - 1, by omega⟩ := by
        have h := hζ_top_ge_B ⟨t - 1, by omega⟩ (by show t - 1 < t; omega)
        unfold B orthShifted at h; omega
      cases isTypeD
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun i j hij => ?_, fun i => ?_⟩
        · by_cases hj : j.1 < t
          · exact hζ_anti_top i j hij hj
          · by_cases hi : i.1 < t
            · have h1 : twoA ≤ ζ.twice i :=
                le_trans hζ_t1 (hζ_anti_top i ⟨t - 1, by omega⟩ (by show i.1 ≤ t - 1; omega) (by show t - 1 < t; omega))
              have h2 : ζ.twice j ≤ twoA := le_trans (le_abs_self _) (hζ_bot_bound j (Nat.le_of_not_lt hj))
              omega
            · have hbot := hζ_bot_dom.2 i (Nat.le_of_not_lt hi)
              simp only [Bool.false_eq_true, ↓reduceIte] at hbot
              exact hbot.2 j hij
        · by_cases hi : i.1 < t
          · have h1 : twoA ≤ ζ.twice i :=
              le_trans hζ_t1 (hζ_anti_top i ⟨t - 1, by omega⟩ (by show i.1 ≤ t - 1; omega) (by show t - 1 < t; omega))
            omega
          · have hbot := hζ_bot_dom.2 i (Nat.le_of_not_lt hi)
            simp only [Bool.false_eq_true, ↓reduceIte] at hbot
            exact hbot.1
      · simp only [↓reduceIte]
        refine ⟨fun i j hij hj_init => ?_, fun i hi_init hlast => ?_⟩
        · by_cases hj : j.1 < t
          · exact hζ_anti_top i j (le_of_lt hij) hj
          · by_cases hi : i.1 < t
            · have h1 : twoA ≤ ζ.twice i :=
                le_trans hζ_t1 (hζ_anti_top i ⟨t - 1, by omega⟩ (by show i.1 ≤ t - 1; omega) (by show t - 1 < t; omega))
              have h2 : ζ.twice j ≤ twoA := le_trans (le_abs_self _) (hζ_bot_bound j (Nat.le_of_not_lt hj))
              omega
            · exact hζ_bot_dom.1 i j (Nat.le_of_not_lt hi) hij hj_init
        · by_cases hi : i.1 < t
          · have h1 : twoA ≤ ζ.twice i :=
              le_trans hζ_t1 (hζ_anti_top i ⟨t - 1, by omega⟩ (by show i.1 ≤ t - 1; omega) (by show t - 1 < t; omega))
            by_cases hl0 : l' = 0
            · subst hl0
              have : ζ.twice ⟨t - 1, by omega⟩ ≤ ζ.twice i :=
                hζ_anti_top i ⟨t - 1, by omega⟩ (by show i.1 ≤ t - 1; omega) (by show t - 1 < t; omega)
              have hnn : 0 ≤ ζ.twice ⟨t - 1, by omega⟩ := by omega
              rw [abs_of_nonneg (by simpa using hnn)]
              simpa using this
            · have h2 := hζ_bot_bound ⟨t + l' - 1, by omega⟩ (by show t ≤ t + l' - 1; omega)
              omega
          · exact (hζ_bot_dom.2 i (Nat.le_of_not_lt hi)) hi_init
    -- Step 6: Since `ζ` is dominant, `orthBBW isTypeD ζ = some (ζ, 0)`!
    have hdom_bbw := orthBBW_of_dominant isTypeD hζ_dom
    have hbbw' : some (μhat, d) = some (ζ, 0) := by
      rw [← hbbw, ← hdom_bbw]
      unfold orthBBW; rw [dif_pos hreg]
    have hpair2 := Option.some.inj hbbw'
    exact ⟨(Prod.mk.inj hpair2).1.symm, (Prod.mk.inj hpair2).2⟩
  · rw [dif_neg hreg] at hbbw; cases hbbw

/-! ### 4. Section 4 Clifford-Staircase BBW Engine (Theorem 4.1(1)–(3)) -/

/-- **THEOREM 4.1(1) (LHS Annihilation):**
On `Y_m = OGr(m, V)` (`l = n - m ≥ 2` in type `D`, `l ≥ 1` in type `B`), `twoA = m`,
if `ζ = (twoA - 1, η̄)` has `|η̄₁| = twoA + 1`, then `orthShifted ζ 0 = |orthShifted ζ 1|`,
causing an **exact orthogonal BBW collision** (`orthBBW isTypeD ζ = none`)!
If instead `|η̄₁| ≤ twoA - 1`, then `ζ` is **already dominant** (`orthBBW isTypeD ζ = some (ζ, 0)`)
with first weight `twoA - 1` (`= 2(a - 1/2)`). -/
theorem thm41_lhs_collision_or_dominant {l : ℕ} (hl : 2 ≤ l) (isTypeD : Bool)
    (twoA : ℤ) (htwoA : 1 ≤ twoA)
    (ζ : SpinWeight l)
    (h0 : ζ.twice ⟨0, by omega⟩ = twoA - 1)
    (htail_dom :
      (∀ i j : Fin l, 1 ≤ i.1 → i < j → j.1 + 1 < l → ζ.twice j ≤ ζ.twice i) ∧
      (∀ i : Fin l, 1 ≤ i.1 →
        if isTypeD then (i.1 + 1 < l → |ζ.twice ⟨l - 1, by omega⟩| ≤ ζ.twice i)
        else (0 ≤ ζ.twice i ∧ ∀ j : Fin l, i ≤ j → ζ.twice j ≤ ζ.twice i))) :
    (|ζ.twice ⟨1, by omega⟩| = twoA + 1 →
      (isTypeD = false → 0 ≤ ζ.twice ⟨1, by omega⟩) →
      (2 < l → 0 ≤ ζ.twice ⟨1, by omega⟩) →
      orthBBW isTypeD ζ = none) ∧
    (|ζ.twice ⟨1, by omega⟩| ≤ twoA - 1 → orthBBW isTypeD ζ = some (ζ, 0)) := by
  constructor
  · intro heq hB hgt2
    rw [orthBBW_eq_none_iff]
    intro hreg
    have h01 : |orthShifted isTypeD ζ ⟨0, by omega⟩| = |orthShifted isTypeD ζ ⟨1, by omega⟩| := by
      unfold orthShifted twiceOrthRho
      rw [h0]
      by_cases hD2 : isTypeD = true ∧ l = 2
      · rcases hD2 with ⟨rfl, rfl⟩
        simp only [↓reduceIte, Nat.sub_self, Nat.cast_zero, mul_zero, add_zero, Nat.sub_zero,
          Nat.reduceSub, Nat.cast_one, mul_one]
        have hL : twoA - 1 + 2 = twoA + 1 := by omega
        rw [hL, abs_of_pos (by omega : 0 < twoA + 1), heq]
      · have hnn1 : 0 ≤ ζ.twice ⟨1, by omega⟩ := by
          cases isTypeD
          · exact hB rfl
          · have hlne2 : l ≠ 2 := fun h => hD2 ⟨rfl, h⟩
            exact hgt2 (by omega)
        rw [abs_of_nonneg hnn1] at heq
        rw [heq]
        cases isTypeD
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]
          congr 1; omega
        · simp only [↓reduceIte, add_zero, Nat.sub_zero]
          congr 1; omega
    have := hreg.1 h01
    have hne : (⟨0, by omega⟩ : Fin l) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    exact hne this
  · intro hle
    apply orthBBW_of_dominant isTypeD
    cases isTypeD
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun i j hij => ?_, fun i => ?_⟩
      · by_cases hi : i.1 = 0
        · rcases eq_or_lt_of_le hij with rfl | hlt
          · exact le_rfl
          · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
            rw [hi0, h0]
            have h1j : ζ.twice j ≤ ζ.twice ⟨1, by omega⟩ :=
              (htail_dom.2 ⟨1, by omega⟩ le_rfl).2 j (by show 1 ≤ j.1; omega)
            have : ζ.twice ⟨1, by omega⟩ ≤ |ζ.twice ⟨1, by omega⟩| := le_abs_self _
            omega
        · exact (htail_dom.2 i (Nat.pos_of_ne_zero hi)).2 j hij
      · by_cases hi : i.1 = 0
        · rw [show i = ⟨0, by omega⟩ from Fin.ext hi, h0]; omega
        · exact (htail_dom.2 i (Nat.pos_of_ne_zero hi)).1
    · simp only [↓reduceIte]
      refine ⟨fun i j hij hj_init => ?_, fun i hi_init hlast => ?_⟩
      · by_cases hi : i.1 = 0
        · rw [show i = ⟨0, by omega⟩ from Fin.ext hi, h0]
          have h1j : ζ.twice j ≤ ζ.twice ⟨1, by omega⟩ := by
            by_cases hj1 : j.1 = 1
            · rw [show j = ⟨1, by omega⟩ from Fin.ext hj1]
            · exact htail_dom.1 ⟨1, by omega⟩ j le_rfl (by show 1 < j.1; omega) hj_init
          have : ζ.twice ⟨1, by omega⟩ ≤ |ζ.twice ⟨1, by omega⟩| := le_abs_self _
          omega
        · exact htail_dom.1 i j (Nat.pos_of_ne_zero hi) hij hj_init
      · by_cases hi : i.1 = 0
        · rw [show i = ⟨0, by omega⟩ from Fin.ext hi, h0]
          by_cases hl2 : l = 2
          · subst hl2
            exact hle
          · have h1 := htail_dom.2 ⟨1, by omega⟩ le_rfl (by show 1 + 1 < l; omega)
            have : ζ.twice ⟨1, by omega⟩ ≤ |ζ.twice ⟨1, by omega⟩| := le_abs_self _
            omega
        · exact htail_dom.2 i (Nat.pos_of_ne_zero hi) hi_init

/-- **THEOREM 4.1(2) — Parity Skip:** `K - 1` has opposite parity to `K`, so `r = K - 1` is
absent from the dualized Clifford filtration `ℳ_{m+1, 0}^∨(H_{m+1})`! -/
theorem thm41_parity_skip (K : ℕ) (hK : 1 ≤ K) : (K - 1) % 2 ≠ K % 2 := by omega

/-- **THEOREM 4.1(2) — Bottom Endpoint Degree & Placed Shift Arithmetic:**
At `r = K - 2`, `j = K - 2` (with `K = N - m - 1`, `N = 2(l + m) + (0 or 1)`):
1. `ζ^{(K-2)}_0 + ρ_0 = -(a + ρ_0)` (exact reflection of the top entry!),
2. Unplaced BBW degree `d = N - 2m - 2` (`= 2l - 1` in type `B`, `= 2l - 2` in type `D`),
3. Placed filtration shift `j - d = (N - m - 3) - (N - 2m - 2) = m - 1`! -/
theorem thm41_bottom_endpoint_arith (m l : ℕ) (isTypeD : Bool)
    (hl : if isTypeD then 2 ≤ l else 1 ≤ l) (hm : 1 ≤ m) :
    let N := 2 * (l + m) + if isTypeD then 0 else 1
    let K := N - m - 1
    let j := K - 2
    let d := if isTypeD then 2 * l - 2 else 2 * l - 1
    -- (1) Exact negated shifted first entry (`2(a - 1 - j) + 2ρ_0 = -(2a + 2ρ_0)`):
    ((m : ℤ) - 2 - 2 * (j : ℤ)) + twiceOrthRho l isTypeD ⟨0, by cases isTypeD <;> simp_all <;> omega⟩ =
      -((m : ℤ) + twiceOrthRho l isTypeD ⟨0, by cases isTypeD <;> simp_all <;> omega⟩) ∧
    -- (2) `d = N - 2m - 2`:
    d = N - 2 * m - 2 ∧
    -- (3) Placed filtration shift `j - d = m - 1`:
    (j : ℤ) - (d : ℤ) = (m : ℤ) - 1 := by
  intro N K j d
  unfold twiceOrthRho
  cases isTypeD
  · simp only [Bool.false_eq_true, ↓reduceIte] at hl ⊢
    dsimp only [N, K, j, d]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]
    omega
  · simp only [↓reduceIte] at hl ⊢
    dsimp only [N, K, j, d]
    simp only [↓reduceIte, add_zero, Nat.sub_zero]
    omega

/-- **THEOREM 4.1(2) — Intermediate Pieces Bound (`0 ≤ j ≤ K - 3`):**
For every `0 ≤ j ≤ K - 3`, `|ζ^{(j)}_0 + ρ_0| ≤ a - 1 + ρ_0` (in doubled coordinates:
`|(m - 2 - 2j) + 2ρ_0| ≤ (m - 2) + 2ρ_0`), forcing every non-zero BBW output `ν` to satisfy
`|ν_0| ≤ a - 1` (and hence empty when `m = 1`, where `a - 1 = -1/2 < 0`)! -/
theorem thm41_intermediate_bound (m l j : ℕ) (isTypeD : Bool)
    (hl : if isTypeD then 2 ≤ l else 1 ≤ l) (hm : 1 ≤ m)
    (hj : j ≤ (2 * (l + m) + (if isTypeD then 0 else 1)) - m - 4) :
    let ρ0 := twiceOrthRho l isTypeD ⟨0, by cases isTypeD <;> simp_all <;> omega⟩
    |((m : ℤ) - 2 - 2 * (j : ℤ)) + ρ0| ≤ ((m : ℤ) - 2) + ρ0 := by
  intro ρ0
  unfold ρ0 twiceOrthRho
  cases isTypeD
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at hl hj ⊢
    rw [abs_le]; omega
  · simp only [↓reduceIte, add_zero, Nat.sub_zero] at hl hj ⊢
    rw [abs_le]; omega

/-- **THEOREM 4.1(3) — Sharp `q`-Bound Collisions (`0 ≤ j ≤ t - 2`, and `j = t - 1` when `μ₁ = a`):**
When `μhat = (a^t, μ)` (`t ≥ 1`, `l = t + l'`):
1. For `0 ≤ j ≤ t - 2`: `ζ^{(j)}_0 + ρ_0 = a + ρ_{j+1} = ζ^{(j)}_{j+1} + ρ_{j+1}` → exact collision!
2. For `j = t - 1` and `μ_0 = a`: `ζ^{(t-1)}_0 + ρ_0 = a + ρ_t = ζ^{(t-1)}_t + ρ_t` → exact collision!
3. For every `j ≥ t` and `r ≤ K - 2`: `q = r - j ≤ N - k - 3`! -/
theorem thm41_sharp_q_bound_collisions {t l' : ℕ} (ht : 1 ≤ t) (isTypeD : Bool)
    (twoA : ℤ) (j : ℕ) :
    (∀ hj : j + 1 < t,
      (twoA - 2 - 2 * (j : ℤ)) + twiceOrthRho (t + l') isTypeD ⟨0, by omega⟩ =
        twoA + twiceOrthRho (t + l') isTypeD ⟨j + 1, by omega⟩) ∧
    (∀ hl' : 0 < l',
      (twoA - 2 - 2 * ((t - 1 : ℕ) : ℤ)) + twiceOrthRho (t + l') isTypeD ⟨0, by omega⟩ =
        twoA + twiceOrthRho (t + l') isTypeD ⟨t, by omega⟩) := by
  constructor
  · intro hj
    unfold twiceOrthRho
    cases isTypeD <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.sub_zero] <;> omega
  · intro hl'
    unfold twiceOrthRho
    cases isTypeD <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.sub_zero] <;> omega

/-- **THEOREM 4.1(3) — Unique Boundary Piece (`j = t - 1`, `μ₁ ≤ a - 1`, `m ≥ 2`):**
At `j = t - 1`, the weight `ζ = (a - t, a^{t-1}, μ)` (doubled: `(2a - 2t, (2a)^{t-1}, 2μ)`)
with `ν = ((a - 1)^t, μ)` dominant sorts via `orthBBW` to `(ν, t - 1)` with **unplaced degree
`d = t - 1`** and **placed filtration shift `j - d = 0`**, giving the unique boundary piece
`q = (K - 2) - (t - 1) = N - k - 2` at `r = K - 2`! -/
theorem thm41_boundary_piece_bbw {t l' : ℕ} (ht : 1 ≤ t) (isTypeD : Bool)
    (twoA : ℤ) (htwoA : 2 ≤ twoA)
    (ζ ν : SpinWeight (t + l'))
    (hhalf : ζ.isHalf = ν.isHalf)
    (hζ0 : ζ.twice ⟨0, Nat.lt_of_lt_of_le ht (Nat.le_add_right t l')⟩ = twoA - 2 * (t : ℤ))
    (hζ_mid : ∀ i : Fin (t + l'), 1 ≤ i.1 → i.1 < t → ζ.twice i = twoA)
    (hν_top : ∀ i : Fin (t + l'), i.1 < t → ν.twice i = twoA - 2)
    (hμ_eq : ∀ i : Fin (t + l'), t ≤ i.1 → ζ.twice i = ν.twice i)
    (hν_dom : if isTypeD then ν.IsDominantD else ν.IsDominantB) :
    orthBBW isTypeD ζ = some (ν, t - 1) := by
  obtain ⟨habs_ν, hposB_ν, hpos_init_ν⟩ := orthShifted_dominant_abs_strictAnti isTypeD hν_dom
  -- Define the exact cyclic permutation `π : Fin (t + l') ≃ Fin (t + l')` sending:
  -- `0 ↦ t - 1`, `i ↦ i - 1` (`1 ≤ i < t`), `i ↦ i` (`t ≤ i`).
  -- It satisfies `orthShifted isTypeD ζ i = orthShifted isTypeD ν (π i)` identically!
  let π : Fin (t + l') ≃ Fin (t + l') :=
    { toFun := fun i =>
        if h0 : i.1 = 0 then ⟨t - 1, by omega⟩
        else if ht' : i.1 < t then ⟨i.1 - 1, by omega⟩
        else i
      invFun := fun j =>
        if hlast : j.1 + 1 = t then ⟨0, by omega⟩
        else if ht' : j.1 < t then ⟨j.1 + 1, by omega⟩
        else j
      left_inv := fun i => by
        by_cases h0 : i.1 = 0
        · ext
          simp only [h0, ↓reduceDIte]
          have hlast : (⟨t - 1, by omega⟩ : Fin (t + l')).1 + 1 = t := by dsimp; omega
          rw [dif_pos hlast]
        · by_cases ht' : i.1 < t
          · ext; simp only [h0, ↓reduceDIte, ht']
            by_cases h1 : i.1 - 1 + 1 = t
            · exfalso; omega
            · simp only [h1, ↓reduceDIte, show i.1 - 1 < t by omega]; omega
          · ext; simp only [h0, ↓reduceDIte, ht', show ¬ (i.1 + 1 = t) by omega]
      right_inv := fun j => by
        by_cases hlast : j.1 + 1 = t
        · ext; simp only [hlast, ↓reduceDIte]; omega
        · by_cases ht' : j.1 < t
          · ext; simp only [hlast, ↓reduceDIte, ht']
            have hne0 : j.1 + 1 ≠ 0 := by omega
            have hlt : j.1 + 1 < t := by omega
            simp only [hne0, ↓reduceDIte, hlt]; omega
          · ext; simp only [hlast, ↓reduceDIte, ht', show j.1 ≠ 0 by omega] }
  have hsh_eq : ∀ i : Fin (t + l'), orthShifted isTypeD ζ i = orthShifted isTypeD ν (π i) := by
    intro i
    unfold orthShifted twiceOrthRho
    by_cases h0 : i.1 = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [hi0]
      have hπ : π ⟨0, by omega⟩ = ⟨t - 1, by omega⟩ := by simp [π]
      rw [hπ, hζ0, hν_top ⟨t - 1, by omega⟩ (by show t - 1 < t; omega)]
      cases isTypeD <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.sub_zero] <;> omega
    · by_cases ht' : i.1 < t
      · have hπ : π i = ⟨i.1 - 1, by omega⟩ := by simp [π, h0, ht']
        rw [hπ, hζ_mid i (Nat.pos_of_ne_zero h0) ht', hν_top ⟨i.1 - 1, by omega⟩ (by show i.1 - 1 < t; omega)]
        cases isTypeD <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] <;> omega
      · have hπ : π i = i := by simp [π, h0, ht']
        rw [hπ, hμ_eq i (Nat.le_of_not_lt ht')]
  have hreg : orthRegular isTypeD ζ := by
    refine ⟨fun i j hij => π.injective (habs_ν.injective (by simpa only [← hsh_eq] using hij)),
      fun hB i => by rw [hsh_eq i]; exact ne_of_gt (hposB_ν hB (π i))⟩
  have hrange : Set.range (fun i => |orthShifted isTypeD ζ i|) =
      Set.range (fun j => |orthShifted isTypeD ν j|) := by
    ext x; simp only [Set.mem_range, hsh_eq]
    exact ⟨fun ⟨i, hi⟩ => ⟨π i, hi⟩, fun ⟨j, hj⟩ => ⟨π.symm j, by simpa using hj⟩⟩
  have hsort : sortDesc (fun i => |orthShifted isTypeD ζ i|) hreg.1 =
      fun j => |orthShifted isTypeD ν j| :=
    eq_of_strictAnti_range_eq (sortDesc_strictAnti _ hreg.1) habs_ν
      ((range_sortDesc _ hreg.1).trans hrange)
  have hneg_eq : orthNegCount isTypeD ζ = orthNegCount isTypeD ν := by
    unfold orthNegCount
    refine Finset.card_bij (fun i _ => π i) ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; rwa [← hsh_eq]
    · intro i₁ _ i₂ _ h; exact π.injective h
    · intro j hj; refine ⟨π.symm j, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; rw [hsh_eq]; simpa using hj
  unfold orthBBW
  rw [dif_pos hreg]
  congr 1
  refine Prod.ext ?_ ?_
  · -- Output weight equals `ν` because `orthSortedShifted ζ = orthSortedShifted ν = orthShifted ν`!
    have hν_bbw := orthBBW_of_dominant isTypeD hν_dom
    unfold orthBBW at hν_bbw
    have hreg_ν : orthRegular isTypeD ν := ⟨habs_ν.injective, fun hB i => ne_of_gt (hposB_ν hB i)⟩
    rw [dif_pos hreg_ν] at hν_bbw
    have hν_eq : ∀ i : Fin (t + l'),
        orthSortedShifted isTypeD ν hreg_ν i - twiceOrthRho (t + l') isTypeD i = ν.twice i := by
      intro i
      have h1 := congrArg (fun p => p.1.twice i) (Option.some.inj hν_bbw)
      exact h1
    ext i
    · change orthSortedShifted isTypeD ζ hreg i - twiceOrthRho (t + l') isTypeD i = ν.twice i
      have hss : orthSortedShifted isTypeD ζ hreg i = orthSortedShifted isTypeD ν hreg_ν i := by
        unfold orthSortedShifted
        rw [hsort, sortDesc_of_strictAnti habs_ν, hneg_eq]
      rw [hss, hν_eq i]
    · exact hhalf
  · -- Exact Weyl length `orthInvLen isTypeD ζ = t - 1`!
    -- Notice: for all `i < t`, `orthShifted ζ i = orthShifted ν (π i) > 0` (since `twoA ≥ 2`, `ν_j ≥ 0`),
    -- and every pair `p.1 < p.2` has `orthShifted ζ p.1 + orthShifted ζ p.2 ≥ 0` (so 2nd filter is empty!),
    -- and `orthNegCount false ζ = 0` (type `B` short roots empty!),
    -- while 1st filter (`p.1 < p.2 ∧ orthShifted ζ p.1 < orthShifted ζ p.2`) is EXACTLY `{(0, j) | 1 ≤ j < t}`!
    unfold orthInvLen
    have hgt_abs : ∀ a b : Fin (t + l'), a < b → |orthShifted isTypeD ν b| < orthShifted isTypeD ν a := by
      intro a b hab
      have ha_init : a.1 + 1 < t + l' := by have := b.2; have : a.1 < b.1 := hab; omega
      have hpos_a := hpos_init_ν a ha_init
      have hlt : |orthShifted isTypeD ν b| < |orthShifted isTypeD ν a| := habs_ν hab
      rwa [abs_of_pos hpos_a] at hlt
    have hlt_filter :
        (Finset.univ.filter fun p : Fin (t + l') × Fin (t + l') =>
          p.1 < p.2 ∧ orthShifted isTypeD ζ p.1 < orthShifted isTypeD ζ p.2) =
        (Finset.univ.filter fun j : Fin (t + l') => 1 ≤ j.1 ∧ j.1 < t).image (fun j => (⟨0, by omega⟩, j)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨hlt, hsh⟩
        rw [hsh_eq i, hsh_eq j] at hsh
        -- If `π i < π j`, then `orthShifted ν (π j) ≤ |orthShifted ν (π j)| < orthShifted ν (π i)`, contradiction!
        have hπ_not_lt : ¬ (π i < π j) := fun hπlt => by
          have := hgt_abs (π i) (π j) hπlt
          have := le_abs_self (orthShifted isTypeD ν (π j))
          omega
        -- Given `i < j`, when is `π j ≤ π i`? ONLY when `i = 0` and `1 ≤ j < t`!
        by_cases hi0 : i.1 = 0
        · refine ⟨j, ⟨by have : i.1 < j.1 := hlt; omega, ?_⟩, Fin.ext hi0.symm, rfl⟩
          by_contra hjt
          apply hπ_not_lt
          show (π i).1 < (π j).1
          simp only [π, Equiv.coe_fn_mk, hi0, ↓reduceDIte, hjt, show j.1 ≠ 0 by have : i.1 < j.1 := hlt; omega]
          omega
        · exfalso
          apply hπ_not_lt
          show (π i).1 < (π j).1
          have hj0 : j.1 ≠ 0 := by have : i.1 < j.1 := hlt; omega
          by_cases hit : i.1 < t <;> by_cases hjt : j.1 < t
          · simp only [π, Equiv.coe_fn_mk, hi0, hj0, ↓reduceDIte, hit, hjt]; have : i.1 < j.1 := hlt; omega
          · simp only [π, Equiv.coe_fn_mk, hi0, hj0, ↓reduceDIte, hit, hjt]; omega
          · exfalso; have : i.1 < j.1 := hlt; omega
          · simp only [π, Equiv.coe_fn_mk, hi0, hj0, ↓reduceDIte, hit, hjt]; exact hlt
      · rintro ⟨j', ⟨hj1, hjt⟩, rfl, rfl⟩
        refine ⟨by show 0 < j'.1; omega, ?_⟩
        rw [hsh_eq ⟨0, by omega⟩, hsh_eq j']
        have hπlt : π j' < π ⟨0, by omega⟩ := by
          show (π j').1 < (π ⟨0, by omega⟩).1
          simp only [π, Equiv.coe_fn_mk, show j'.1 ≠ 0 by omega, ↓reduceDIte, hjt]
          omega
        have h := hgt_abs (π j') (π ⟨0, by omega⟩) hπlt
        have := le_abs_self (orthShifted isTypeD ν (π ⟨0, by omega⟩))
        omega
    have hsum_zero :
        (Finset.univ.filter fun p : Fin (t + l') × Fin (t + l') =>
          p.1 < p.2 ∧ orthShifted isTypeD ζ p.1 + orthShifted isTypeD ζ p.2 < 0).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨i, j⟩ _ ⟨hlt, hsum⟩
      rw [hsh_eq i, hsh_eq j] at hsum
      have hne : π i ≠ π j := fun h => ne_of_lt hlt (π.injective h)
      rcases lt_or_gt_of_ne hne with h1 | h2
      · have := hgt_abs (π i) (π j) h1
        have := neg_le_abs (orthShifted isTypeD ν (π j))
        omega
      · have := hgt_abs (π j) (π i) h2
        have := neg_le_abs (orthShifted isTypeD ν (π i))
        omega
    have hcard_mid : (Finset.univ.filter fun j : Fin (t + l') => 1 ≤ j.1 ∧ j.1 < t).card = t - 1 := by
      have hbij : (Finset.univ.filter fun j : Fin (t + l') => 1 ≤ j.1 ∧ j.1 < t).card =
          (Finset.univ : Finset (Fin (t - 1))).card := by
        refine Finset.card_bij (fun j hj => ⟨j.1 - 1, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a ha b hb h => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            have hv := congrArg Fin.val h; dsimp at hv; ext; omega)
          (fun b _ => ⟨⟨b.1 + 1, by omega⟩, by simp; omega, by ext; simp⟩)
      rw [hbij, Finset.card_fin]
    have hinj_img : Function.Injective (fun j : Fin (t + l') => ((⟨0, by omega⟩ : Fin (t + l')), j)) :=
      fun _ _ h => (Prod.mk.inj h).2
    rw [hlt_filter, hsum_zero, Finset.card_image_of_injective _ hinj_img, hcard_mid, add_zero]
    cases isTypeD
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hneg_eq]
      have hneg0 : orthNegCount false ν = 0 := by
        unfold orthNegCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _; exact not_lt_of_gt (hposB_ν rfl i)
      rw [hneg0, add_zero]
    · simp

/-! ### 5. Concrete Compiled BBW Evaluations on `OGr(2, 7)` (`B₃`) and `OGr(2, 8)` (`D₄`) -/

/-- Concrete purity margin check on `OGr(2, 7)` (`N = 7, k = 2, t = 1`, `m = 1` odd, `2a_1 = 0`, `2a_{3/2} = 1`):
`w_1 = 2`, small integer margin = `1`, enlarged half-integer margin = `1`. -/
theorem OGr27_purity_margins :
    1 ≤ (kpTwiceAInt 2 1 + 7 - 2 * 2 : ℤ) - (kpWidth 7 2 1 : ℤ) ∧
    ((2 - 1) + 7 - 2 * 2 : ℤ) - ((kpWidth 7 2 1 + 1 : ℕ) : ℤ) = 1 :=
  ⟨purity_margin_small 7 2 1 (kpTwiceAInt 2 1) (by omega) (by omega) (by decide),
   purity_margin_enlarged_matched 7 2 1 (by omega) (by omega)⟩

/-- Concrete purity margin check on `OGr(2, 8)` (`D₄`, `N = 8, k = 2, t = 1`): `w_1 = 3`. -/
theorem OGr28_purity_margins :
    1 ≤ (kpTwiceAInt 2 1 + 8 - 2 * 2 : ℤ) - (kpWidth 8 2 1 : ℤ) ∧
    ((2 - 1) + 8 - 2 * 2 : ℤ) - ((kpWidth 8 2 1 + 1 : ℕ) : ℤ) = 1 :=
  ⟨purity_margin_small 8 2 1 (kpTwiceAInt 2 1) (by omega) (by omega) (by decide),
   purity_margin_enlarged_matched 8 2 1 (by omega) (by omega)⟩

end KPOrth.BBW

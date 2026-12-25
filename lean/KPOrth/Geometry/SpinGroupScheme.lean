-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KPOrth.Defs.Core
public import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.CliffordAlgebra.Even
public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
public import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.HopfAlgebra.Quotient
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import Mathlib.RingTheory.Bialgebra.Quotient
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic
public import KPOrth.Foundations.GroupSchemeHomogeneous

@[expose] public section

/-!
# Algebraic Spin Group Scheme `Spin(V, Q)`, `SO(V, Q)`, `SL_d`, Parabolic `P_k`, Levi `L_k`,
# Spinor Representations, Weight Lattice `P_G`, and Kuznetsov–Polishchuk Block Weights

Pure-Mathlib `v4.37.1` formalization upgrading the trial `SpinGroupScheme` to genuine
**affine group schemes** (`AffineGroupScheme k` with proved commutative `HopfAlgebra` structures)
connected directly to `KPOrth.GroupScheme` (`GroupSchemeHom`, `AlgebraicRep`, `PrincipalBundle`,
`HomogeneousQuotient`):

1. **General Hopf-ideal generator criterion (`isHopfIdeal_span`), direct product group scheme
   `ProductGroupScheme G₁ G₂`, closed subgroup `ClosedSubgroupScheme`, and general intertwining
   Hopf-ideal theorem `intertwineIdeal_isHopfIdeal`.**
2. **Genuine Affine Classical & Spin Group Schemes (`AffineGroupScheme k`):**
   - `SLGroupScheme k d : AffineGroupScheme k` (`k[X_{ij}] / ⟨det(X) - 1⟩`, antipode `adjugate X`),
     with tautological representation `slStdRep : AlgebraicRep (SLGroupScheme k d) d`.
   - `SOGroupScheme Q hSymm hNondeg : AffineGroupScheme k` (Hopf-ideal quotient of `SL_N` by
     `X Q Xᵀ = Q` and `Xᵀ Q⁻¹ X = Q⁻¹`), with `soToSL : GroupSchemeHom SO SL` and
     vector representation `soVectorRep : AlgebraicRep (SOGroupScheme Q ...) N`.
   - `SpinGroupScheme Q hSymm hNondeg ρ : AffineGroupScheme k` for any `d`-dimensional Clifford
     representation matrices `ρ : Fin N → Matrix (Fin d) (Fin d) k`: Hopf-ideal quotient of
     `SL_d × SO(V, Q)` by the exact intertwining relations `g · ρ(e_j) = (∑_i A_{ij} ρ(e_i)) · g`
     (for all `j : Fin N`), equipped with:
     - **Genuine double-cover homomorphism `spinToSO : GroupSchemeHom SpinGroupScheme SOGroupScheme`**,
     - **Genuine algebraic spinor representation `spinorRep : AlgebraicRep SpinGroupScheme d`**,
     - **Genuine algebraic vector representation `spinVectorRep : AlgebraicRep SpinGroupScheme N`**,
     - **Associated algebraic spinor bundle `homogeneousSpinorBundle`** on any `HomogeneousQuotient`.
3. **Functor of points `SpinPoint`, Clifford spinor reps (`spinorCliffordRep`, `spinorCliffordRepB`),
   exact weight lattice `P_G = ℤ^n ∪ (½ + ℤ)^n` (`SpinWeight`, `LeviWeight`), KP block weight sets
   (`inKPBlockInt`, `inKPBlockHalf`, `inKPTopTail`, `inKPTopBig`), and concrete compiled examples**
   (`g5_spinor_norm`, `spinorD2_vacuum_check`, `spinorWeight_OGr27_in_B_half`, `SO3_Scheme`).
-/

noncomputable section

open CliffordAlgebra TensorProduct Matrix MvPolynomial Coalgebra Bialgebra HopfAlgebra
open KPOrth.GroupScheme

namespace KPOrth.Spin

universe u v

/-! ### 1. General Hopf-Ideal Generator Criterion, Direct Product & Intertwining Subgroup -/

/-- General generator criterion for a Hopf ideal in a commutative Hopf algebra `A`:
to show `I = Ideal.span S` satisfies `Ideal.IsHopfIdeal k I`, it suffices to check
counit vanishing, comultiplication vanishing under `mkQ ⊗ mkQ`, and antipode stability
on the generators `s ∈ S`! -/
theorem isHopfIdeal_span {k : Type u} [CommRing k] {A : Type u} [CommRing A] [HopfAlgebra k A]
    (S : Set A)
    (hcounit : ∀ s ∈ S, Coalgebra.counit (R := k) s = 0)
    (hcomul : ∀ s ∈ S,
      Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k (Ideal.span S))
        (Ideal.Quotient.mkₐ k (Ideal.span S)) (Coalgebra.comul (R := k) s) = 0)
    (hantipode : ∀ s ∈ S, HopfAlgebra.antipode k s ∈ Ideal.span S) :
    Ideal.IsHopfIdeal k (Ideal.span S) := by
  let I := Ideal.span S
  have hcoideal : (I.restrictScalars k).IsCoideal := by
    refine ⟨?_, ?_⟩
    · intro x hx
      refine Submodule.span_induction (p := fun x _ => Coalgebra.counit (R := k) x = 0)
        hcounit (map_zero _) (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun c a _ ha => by
          change Coalgebra.counit (R := k) (c * a) = 0
          rw [Bialgebra.counit_mul, ha, mul_zero]) hx
    · intro x hx
      let Φ : A →ₐ[k] (A ⧸ I) ⊗[k] (A ⧸ I) :=
        (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ k I) (Ideal.Quotient.mkₐ k I)).comp
          (Bialgebra.comulAlgHom k A)
      change Φ x = 0
      refine Submodule.span_induction (p := fun x _ => Φ x = 0)
        hcomul (map_zero _) (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun c a _ ha => by
          change Φ (c * a) = 0
          rw [map_mul, ha, mul_zero]) hx
  refine @Ideal.IsHopfIdeal.mk k A _ _ _ I hcoideal ?_
  intro x hx
  refine Submodule.span_induction (p := fun x _ => HopfAlgebra.antipode k x ∈ I)
    hantipode (by rw [map_zero]; exact I.zero_mem)
    (fun a b _ _ ha hb => by rw [map_add]; exact I.add_mem ha hb)
    (fun c a _ ha => by
      change HopfAlgebra.antipode k (c * a) ∈ I
      rw [HopfAlgebra.antipode_mul_antidistrib]
      exact I.mul_mem_right _ ha) hx

/-- Direct product of two affine group schemes `G₁ ×_k G₂` over `k` via `TensorProduct.instHopfAlgebra`. -/
def ProductGroupScheme {k : Type u} [CommRing k]
    (G₁ G₂ : AffineGroupScheme k) : AffineGroupScheme k where
  H := G₁.H ⊗[k] G₂.H
  commRing := inferInstance
  hopf := inferInstance

/-- First projection `G₁ ×_k G₂ ⟶ G₁` (contravariantly `a ↦ a ⊗ 1`). -/
def productFst {k : Type u} [CommRing k] (G₁ G₂ : AffineGroupScheme k) :
    GroupSchemeHom (ProductGroupScheme G₁ G₂) G₁ where
  comap :=
    BialgHom.ofAlgHom (Algebra.TensorProduct.includeLeft : G₁.H →ₐ[k] G₁.H ⊗[k] G₂.H)
      (by
        ext x
        change Coalgebra.counit (R := k) (x ⊗ₜ[k] (1 : G₂.H)) = Coalgebra.counit (R := k) x
        rw [TensorProduct.counit_tmul, Bialgebra.counit_one, one_smul])
      (by
        ext x
        symm
        change Coalgebra.comul (R := k) (x ⊗ₜ[k] (1 : G₂.H)) =
          Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : G₁.H →ₐ[k] G₁.H ⊗[k] G₂.H)
            (Algebra.TensorProduct.includeLeft : G₁.H →ₐ[k] G₁.H ⊗[k] G₂.H) (Coalgebra.comul (R := k) x)
        have h1 : Coalgebra.comul (R := k) (x ⊗ₜ[k] (1 : G₂.H)) =
            (TensorProduct.tensorTensorTensorComm k G₁.H G₁.H G₂.H G₂.H)
              (Coalgebra.comul (R := k) x ⊗ₜ[k] Coalgebra.comul (R := k) (1 : G₂.H)) := rfl
        rw [h1, Bialgebra.comul_one]
        change (TensorProduct.tensorTensorTensorComm k G₁.H G₁.H G₂.H G₂.H)
          (Coalgebra.comul (R := k) x ⊗ₜ[k] ((1 : G₂.H) ⊗ₜ[k] (1 : G₂.H))) = _
        generalize Coalgebra.comul (R := k) x = t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => simp
        | add t₁ t₂ h₁ h₂ => simp [TensorProduct.add_tmul, map_add, h₁, h₂])

/-- Second projection `G₁ ×_k G₂ ⟶ G₂` (contravariantly `b ↦ 1 ⊗ b`). -/
def productSnd {k : Type u} [CommRing k] (G₁ G₂ : AffineGroupScheme k) :
    GroupSchemeHom (ProductGroupScheme G₁ G₂) G₂ where
  comap :=
    BialgHom.ofAlgHom (Algebra.TensorProduct.includeRight : G₂.H →ₐ[k] G₁.H ⊗[k] G₂.H)
      (by
        ext y
        change Coalgebra.counit (R := k) ((1 : G₁.H) ⊗ₜ[k] y) = Coalgebra.counit (R := k) y
        rw [TensorProduct.counit_tmul, Bialgebra.counit_one, smul_eq_mul, mul_one])
      (by
        ext y
        symm
        change Coalgebra.comul (R := k) ((1 : G₁.H) ⊗ₜ[k] y) =
          Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : G₂.H →ₐ[k] G₁.H ⊗[k] G₂.H)
            (Algebra.TensorProduct.includeRight : G₂.H →ₐ[k] G₁.H ⊗[k] G₂.H) (Coalgebra.comul (R := k) y)
        have h1 : Coalgebra.comul (R := k) ((1 : G₁.H) ⊗ₜ[k] y) =
            (TensorProduct.tensorTensorTensorComm k G₁.H G₁.H G₂.H G₂.H)
              (Coalgebra.comul (R := k) (1 : G₁.H) ⊗ₜ[k] Coalgebra.comul (R := k) y) := rfl
        rw [h1, Bialgebra.comul_one]
        change (TensorProduct.tensorTensorTensorComm k G₁.H G₁.H G₂.H G₂.H)
          (((1 : G₁.H) ⊗ₜ[k] (1 : G₁.H)) ⊗ₜ[k] Coalgebra.comul (R := k) y) = _
        generalize Coalgebra.comul (R := k) y = t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => simp
        | add t₁ t₂ h₁ h₂ => simp [TensorProduct.tmul_add, map_add, h₁, h₂])

/-- Closed subgroup scheme `Spec (G.H ⧸ I)` of `G` cut out by any Hopf ideal `I ◁ G.H`. -/
def ClosedSubgroupScheme {k : Type u} [CommRing k] (G : AffineGroupScheme k)
    (I : Ideal G.H) [Ideal.IsHopfIdeal k I] : AffineGroupScheme k where
  H := G.H ⧸ I
  commRing := inferInstance
  hopf := inferInstance

/-- Canonical closed-subgroup inclusion `Spec (G.H ⧸ I) ↪ G`. -/
def closedSubgroupIncl {k : Type u} [CommRing k] (G : AffineGroupScheme k)
    (I : Ideal G.H) [Ideal.IsHopfIdeal k I] :
    GroupSchemeHom (ClosedSubgroupScheme G I) G where
  comap := Bialgebra.Quotient.mkBialgHom I

/-- General intertwining Hopf-ideal generators inside ANY affine group scheme `G` carrying two
matrix representations `gRep` (rank `d`) and `ARep` (rank `N`) and matrices
`ρ : Fin N → Matrix (Fin d) (Fin d) k`:
entries of `g · ρ(e_j) - (∑_i A_{ij} ρ(e_i)) · g` for all `j : Fin N`. -/
def intertwineGens {k : Type u} [CommRing k] {G : AffineGroupScheme k} {N d : ℕ}
    (gRep : AlgebraicRep G d) (ARep : AlgebraicRep G N)
    (ρ : Fin N → Matrix (Fin d) (Fin d) k) : Set G.H :=
  let ρG : Fin N → Matrix (Fin d) (Fin d) G.H := fun i => (ρ i).map (algebraMap k G.H)
  Set.range fun t : Fin N × Fin d × Fin d =>
    (gRep.mat * ρG t.1 - (∑ i : Fin N, ARep.mat i t.1 • ρG i) * gRep.mat) t.2.1 t.2.2

/-- General intertwining ideal in `G.H`. -/
def intertwineIdeal {k : Type u} [CommRing k] {G : AffineGroupScheme k} {N d : ℕ}
    (gRep : AlgebraicRep G d) (ARep : AlgebraicRep G N)
    (ρ : Fin N → Matrix (Fin d) (Fin d) k) : Ideal G.H :=
  Ideal.span (intertwineGens gRep ARep ρ)

/-- **GENERAL PROVED HOPF-IDEAL THEOREM:** for ANY affine group scheme `G`, ANY two algebraic
representations `gRep` (`d`-dim) and `ARep` (`N`-dim), and ANY `ρ : Fin N → M_d(k)`,
the intertwining relations `g · ρ(e_j) = (∑_i A_{ij} ρ(e_i)) · g` generate a Hopf ideal! -/
theorem intertwineIdeal_isHopfIdeal {k : Type u} [CommRing k] {G : AffineGroupScheme k} {N d : ℕ}
    (gRep : AlgebraicRep G d) (ARep : AlgebraicRep G N)
    (ρ : Fin N → Matrix (Fin d) (Fin d) k) :
    Ideal.IsHopfIdeal k (intertwineIdeal gRep ARep ρ) := by
  let I := intertwineIdeal gRep ARep ρ
  let gMat : Matrix (Fin d) (Fin d) G.H := gRep.mat
  let AMat : Matrix (Fin N) (Fin N) G.H := ARep.mat
  let ρG : Fin N → Matrix (Fin d) (Fin d) G.H := fun i => (ρ i).map (algebraMap k G.H)
  apply isHopfIdeal_span (intertwineGens gRep ARep ρ)
  · rintro _ ⟨⟨j, a, b⟩, rfl⟩
    let ε := Bialgebra.counitAlgHom k G.H
    have hmap : (gMat * ρG j - (∑ i : Fin N, AMat i j • ρG i) * gMat).map ε.toRingHom = 0 := by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul]
      have hg1 : gMat.map ε.toRingHom = 1 := by ext u v; exact gRep.counit_mat u v
      have hA1 : ∀ i : Fin N, ε (AMat i j) = (1 : Matrix (Fin N) (Fin N) k) i j :=
        fun i => ARep.counit_mat i j
      have hρ : ∀ l : Fin N, (ρG l).map ε.toRingHom = ρ l := by intro l; ext u v; simp [ρG]
      rw [hg1, hρ j, Matrix.one_mul, Matrix.mul_one]
      have hsum : (∑ i : Fin N, AMat i j • ρG i).map ε.toRingHom = ρ j := by
        ext u v
        simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          map_sum, map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hA1, ρG]
        rw [Finset.sum_eq_single j]
        · simp [Matrix.one_apply]
        · intro i _ hij; simp [Matrix.one_apply, hij]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hsum, sub_self]
    exact congrFun (congrFun hmap a) b
  · let π := Ideal.Quotient.mkₐ k I
    let Φ : G.H →ₐ[k] (G.H ⧸ I) ⊗[k] (G.H ⧸ I) :=
      (Algebra.TensorProduct.map π π).comp (Bialgebra.comulAlgHom k G.H)
    let ιL : G.H →ₐ[k] (G.H ⧸ I) ⊗[k] (G.H ⧸ I) := (Algebra.TensorProduct.includeLeft).comp π
    let ιR : G.H →ₐ[k] (G.H ⧸ I) ⊗[k] (G.H ⧸ I) := (Algebra.TensorProduct.includeRight).comp π
    let g₁ := gMat.map ιL.toRingHom
    let g₂ := gMat.map ιR.toRingHom
    let A₁ := AMat.map ιL.toRingHom
    let A₂ := AMat.map ιR.toRingHom
    let ρ₀ : Fin N → Matrix (Fin d) (Fin d) ((G.H ⧸ I) ⊗[k] (G.H ⧸ I)) :=
      fun l => (ρ l).map (algebraMap k _)
    have hΦg : gMat.map Φ.toRingHom = g₁ * g₂ := by
      ext u v
      change (Algebra.TensorProduct.map π π) (Coalgebra.comul (R := k) (gMat u v)) =
        ∑ c : Fin d, g₁ u c * g₂ c v
      rw [gRep.comul_mat u v, map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      change π (gMat u c) ⊗ₜ[k] π (gMat c v) =
        (π (gMat u c) ⊗ₜ[k] 1) * (1 ⊗ₜ[k] π (gMat c v))
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    have hΦA : AMat.map Φ.toRingHom = A₁ * A₂ := by
      ext u v
      change (Algebra.TensorProduct.map π π) (Coalgebra.comul (R := k) (AMat u v)) =
        ∑ c : Fin N, A₁ u c * A₂ c v
      rw [ARep.comul_mat u v, map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      change π (AMat u c) ⊗ₜ[k] π (AMat c v) =
        (π (AMat u c) ⊗ₜ[k] 1) * (1 ⊗ₜ[k] π (AMat c v))
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    have hrel1 : ∀ l : Fin N, g₁ * ρ₀ l = (∑ i : Fin N, A₁ i l • ρ₀ i) * g₁ := by
      intro l; ext u v
      have h0 : Ideal.Quotient.mk I ((gMat * ρG l - (∑ i : Fin N, AMat i l • ρG i) * gMat) u v) = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span ⟨(l, u, v), rfl⟩)
      have h1 := congrArg (Algebra.TensorProduct.includeLeft : (G.H ⧸ I) →ₐ[k] (G.H ⧸ I) ⊗[k] (G.H ⧸ I)) h0
      rw [map_zero] at h1
      have hρL : ∀ m : Fin N, (ρG m).map ιL.toRingHom = ρ₀ m := by
        intro m; ext x y
        change ιL (algebraMap k G.H (ρ m x y)) = algebraMap k _ (ρ m x y)
        exact ιL.commutes (ρ m x y)
      have hmat : (gMat * ρG l - (∑ i : Fin N, AMat i l • ρG i) * gMat).map ιL.toRingHom =
          g₁ * ρ₀ l - (∑ i : Fin N, A₁ i l • ρ₀ i) * g₁ := by
        rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, hρL l]
        congr 1; congr 1
        ext x y
        simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul]
        refine Finset.sum_congr rfl fun i _ => congrArg (A₁ i l * ·) (congrFun (congrFun (hρL i) x) y)
      have hval := congrFun (congrFun hmat u) v
      rw [Matrix.map_apply] at hval
      exact sub_eq_zero.mp (hval.symm.trans h1)
    have hrel2 : ∀ l : Fin N, g₂ * ρ₀ l = (∑ i : Fin N, A₂ i l • ρ₀ i) * g₂ := by
      intro l; ext u v
      have h0 : Ideal.Quotient.mk I ((gMat * ρG l - (∑ i : Fin N, AMat i l • ρG i) * gMat) u v) = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span ⟨(l, u, v), rfl⟩)
      have h1 := congrArg (Algebra.TensorProduct.includeRight : (G.H ⧸ I) →ₐ[k] (G.H ⧸ I) ⊗[k] (G.H ⧸ I)) h0
      rw [map_zero] at h1
      have hρR : ∀ m : Fin N, (ρG m).map ιR.toRingHom = ρ₀ m := by
        intro m; ext x y
        change ιR (algebraMap k G.H (ρ m x y)) = algebraMap k _ (ρ m x y)
        exact ιR.commutes (ρ m x y)
      have hmat : (gMat * ρG l - (∑ i : Fin N, AMat i l • ρG i) * gMat).map ιR.toRingHom =
          g₂ * ρ₀ l - (∑ i : Fin N, A₂ i l • ρ₀ i) * g₂ := by
        rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, hρR l]
        congr 1; congr 1
        ext x y
        simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul]
        refine Finset.sum_congr rfl fun i _ => congrArg (A₂ i l * ·) (congrFun (congrFun (hρR i) x) y)
      have hval := congrFun (congrFun hmat u) v
      rw [Matrix.map_apply] at hval
      exact sub_eq_zero.mp (hval.symm.trans h1)
    rintro _ ⟨⟨j, a, b⟩, rfl⟩
    have hmap : (gMat * ρG j - (∑ i : Fin N, AMat i j • ρG i) * gMat).map Φ.toRingHom = 0 := by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, hΦg]
      have hρΦ : ∀ m : Fin N, (ρG m).map Φ.toRingHom = ρ₀ m := by
        intro m; ext x y
        change Φ (algebraMap k G.H (ρ m x y)) = algebraMap k _ (ρ m x y)
        exact Φ.commutes (ρ m x y)
      have hsumΦ : (∑ i : Fin N, AMat i j • ρG i).map Φ.toRingHom =
          ∑ i : Fin N, (A₁ * A₂) i j • ρ₀ i := by
        ext x y
        simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hAij := congrFun (congrFun hΦA i) j
        simp only [Matrix.map_apply] at hAij
        rw [hAij]
        exact congrArg ((A₁ * A₂) i j * ·) (congrFun (congrFun (hρΦ i) x) y)
      rw [hρΦ j, hsumΦ, Matrix.mul_assoc, hrel2 j, ← Matrix.mul_assoc, Finset.mul_sum]
      have hL : (∑ t : Fin N, g₁ * (A₂ t j • ρ₀ t)) =
          ∑ i : Fin N, ((A₁ * A₂) i j • ρ₀ i) * g₁ := by
        have hstep1 : ∀ t : Fin N, g₁ * (A₂ t j • ρ₀ t) =
            A₂ t j • ((∑ i : Fin N, A₁ i t • ρ₀ i) * g₁) := by
          intro t
          have hsm : g₁ * (A₂ t j • ρ₀ t) = A₂ t j • (g₁ * ρ₀ t) := by
            ext x y; simp [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
          rw [hsm, hrel1 t]
        calc ∑ t : Fin N, g₁ * (A₂ t j • ρ₀ t)
            = ∑ t : Fin N, A₂ t j • ((∑ i : Fin N, A₁ i t • ρ₀ i) * g₁) :=
                Finset.sum_congr rfl fun t _ => hstep1 t
          _ = ∑ i : Fin N, ((A₁ * A₂) i j • ρ₀ i) * g₁ := by
                ext x y
                simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
                  Finset.mul_sum, Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => ?_
                have hinner :
                    (∑ t : Fin N, ∑ c : Fin d, A₂ t j * (A₁ i t * ρ₀ i x c * g₁ c y)) =
                    ∑ c : Fin d, ∑ t : Fin N, A₁ i t * A₂ t j * ρ₀ i x c * g₁ c y := by
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun t _ => by ring
                calc ∑ t : Fin N, ∑ c : Fin d, A₂ t j * (A₁ i t * ρ₀ i x c * g₁ c y)
                    = ∑ c : Fin d, ∑ t : Fin N, A₁ i t * A₂ t j * ρ₀ i x c * g₁ c y := hinner
                  _ = ∑ c : Fin d, ∑ t : Fin N, A₁ i t * A₂ t j * ρ₀ i x c * g₁ c y := rfl
      rw [hL, ← Finset.sum_mul, ← Matrix.mul_assoc, sub_self]
    exact congrFun (congrFun hmap a) b
  · let π := Ideal.Quotient.mk I
    have hSg_mul : gMat.map (HopfAlgebra.antipode k) * gMat = 1 := by
      ext u v
      have h := congrArg (fun f : G.H →ₗ[k] G.H => f (gRep.mat u v))
        (HopfAlgebra.mul_antipode_rTensor_comul (R := k) (A := G.H))
      simp only [LinearMap.comp_apply, gRep.comul_mat u v, map_sum, LinearMap.rTensor_tmul,
        LinearMap.mul'_apply, Algebra.linearMap_apply, gRep.counit_mat u v] at h
      calc (gMat.map (HopfAlgebra.antipode k) * gMat) u v
          = ∑ c : Fin d, HopfAlgebra.antipode k (gRep.mat u c) * gRep.mat c v := rfl
        _ = algebraMap k G.H ((1 : Matrix (Fin d) (Fin d) k) u v) := h
        _ = (1 : Matrix (Fin d) (Fin d) G.H) u v := by by_cases huv : u = v <;> simp [Matrix.one_apply, huv]
    have hg_mul_S : gMat * gMat.map (HopfAlgebra.antipode k) = 1 := by
      ext u v
      have h := congrArg (fun f : G.H →ₗ[k] G.H => f (gRep.mat u v))
        (HopfAlgebra.mul_antipode_lTensor_comul (R := k) (A := G.H))
      simp only [LinearMap.comp_apply, gRep.comul_mat u v, map_sum, LinearMap.lTensor_tmul,
        LinearMap.mul'_apply, Algebra.linearMap_apply, gRep.counit_mat u v] at h
      calc (gMat * gMat.map (HopfAlgebra.antipode k)) u v
          = ∑ c : Fin d, gRep.mat u c * HopfAlgebra.antipode k (gRep.mat c v) := rfl
        _ = algebraMap k G.H ((1 : Matrix (Fin d) (Fin d) k) u v) := h
        _ = (1 : Matrix (Fin d) (Fin d) G.H) u v := by by_cases huv : u = v <;> simp [Matrix.one_apply, huv]
    have hA_mul_S : AMat * AMat.map (HopfAlgebra.antipode k) = 1 := by
      ext u v
      have h := congrArg (fun f : G.H →ₗ[k] G.H => f (ARep.mat u v))
        (HopfAlgebra.mul_antipode_lTensor_comul (R := k) (A := G.H))
      simp only [LinearMap.comp_apply, ARep.comul_mat u v, map_sum, LinearMap.lTensor_tmul,
        LinearMap.mul'_apply, Algebra.linearMap_apply, ARep.counit_mat u v] at h
      calc (AMat * AMat.map (HopfAlgebra.antipode k)) u v
          = ∑ c : Fin N, ARep.mat u c * HopfAlgebra.antipode k (ARep.mat c v) := rfl
        _ = algebraMap k G.H ((1 : Matrix (Fin N) (Fin N) k) u v) := h
        _ = (1 : Matrix (Fin N) (Fin N) G.H) u v := by by_cases huv : u = v <;> simp [Matrix.one_apply, huv]
    let g₀ := gMat.map π
    let gS₀ := (gMat.map (HopfAlgebra.antipode k)).map π
    let A₀ := AMat.map π
    let AS₀ := (AMat.map (HopfAlgebra.antipode k)).map π
    let ρ₀ : Fin N → Matrix (Fin d) (Fin d) (G.H ⧸ I) := fun l => (ρ l).map (algebraMap k _)
    have hgS_g : gS₀ * g₀ = 1 := by
      rw [← Matrix.map_mul, hSg_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    have hg_gS : g₀ * gS₀ = 1 := by
      rw [← Matrix.map_mul, hg_mul_S, Matrix.map_one _ (map_zero _) (map_one _)]
    have hA_AS : A₀ * AS₀ = 1 := by
      rw [← Matrix.map_mul, hA_mul_S, Matrix.map_one _ (map_zero _) (map_one _)]
    have hrel0 : ∀ l : Fin N, g₀ * ρ₀ l = (∑ i : Fin N, A₀ i l • ρ₀ i) * g₀ := by
      intro l; ext u v
      have h0 : π ((gMat * ρG l - (∑ i : Fin N, AMat i l • ρG i) * gMat) u v) = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span ⟨(l, u, v), rfl⟩)
      have hmat : (gMat * ρG l - (∑ i : Fin N, AMat i l • ρG i) * gMat).map π =
          g₀ * ρ₀ l - (∑ i : Fin N, A₀ i l • ρ₀ i) * g₀ := by
        rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul]
        have hsum0 : (∑ i : Fin N, AMat i l • ρG i).map π = ∑ i : Fin N, A₀ i l • ρ₀ i := by
          ext x y
          simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
            map_sum, map_mul, A₀, ρG, ρ₀]
          rfl
        rw [hsum0]
        rfl
      have hval := congrFun (congrFun hmat u) v
      rw [Matrix.map_apply, h0] at hval
      exact sub_eq_zero.mp hval.symm
    have hS_alg : ∀ x y : G.H, HopfAlgebra.antipode k (x * y) =
        HopfAlgebra.antipode k x * HopfAlgebra.antipode k y := fun x y => by
      rw [HopfAlgebra.antipode_mul_antidistrib, mul_comm]
    have hS_const : ∀ c : k, HopfAlgebra.antipode k (algebraMap k G.H c) = algebraMap k G.H c := fun c => by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, HopfAlgebra.antipode_one]
    rintro _ ⟨⟨j, a, b⟩, rfl⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change Ideal.Quotient.mk I
      (HopfAlgebra.antipode k ((gMat * ρG j - (∑ i : Fin N, AMat i j • ρG i) * gMat) a b)) = 0
    have hLHS : Ideal.Quotient.mk I
        (HopfAlgebra.antipode k ((gMat * ρG j - (∑ i : Fin N, AMat i j • ρG i) * gMat) a b)) =
        (gS₀ * ρ₀ j - (∑ i : Fin N, AS₀ i j • ρ₀ i) * gS₀) a b := by
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.map_apply, map_sub, map_sum, Finset.sum_mul, hS_alg, hS_const,
        map_mul, ρG]
      rfl
    rw [hLHS]
    have hvan : gS₀ * ρ₀ j - (∑ i : Fin N, AS₀ i j • ρ₀ i) * gS₀ = 0 := by
      apply sub_eq_zero.mpr
      have hmid : (∑ i : Fin N, (A₀ * AS₀) i j • ρ₀ i) * g₀ =
          ∑ l : Fin N, AS₀ l j • ((∑ i : Fin N, A₀ i l • ρ₀ i) * g₀) := by
        ext x y
        simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.sum_mul, Finset.mul_sum]
        calc ∑ c : Fin d, ∑ i : Fin N, ∑ l : Fin N, A₀ i l * AS₀ l j * ρ₀ i x c * g₀ c y
            = ∑ c : Fin d, ∑ l : Fin N, ∑ i : Fin N, AS₀ l j * (A₀ i l * ρ₀ i x c * g₀ c y) := by
                refine Finset.sum_congr rfl fun c _ => ?_
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ l : Fin N, ∑ c : Fin d, ∑ i : Fin N, AS₀ l j * (A₀ i l * ρ₀ i x c * g₀ c y) :=
                Finset.sum_comm
          _ = ∑ l : Fin N, ∑ i : Fin N, ∑ c : Fin d, AS₀ l j * (A₀ i l * ρ₀ i x c * g₀ c y) :=
                Finset.sum_congr rfl fun l _ => Finset.sum_comm
      have hsm_mul : ∀ (c : G.H ⧸ I) (M : Matrix (Fin d) (Fin d) (G.H ⧸ I)),
          gS₀ * (c • M) = c • (gS₀ * M) := by
        intro c M; ext x y; simp [Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ => by ring
      calc gS₀ * ρ₀ j
          = gS₀ * ((∑ i : Fin N, (A₀ * AS₀) i j • ρ₀ i) * g₀) * gS₀ := by
              rw [Matrix.mul_assoc gS₀, Matrix.mul_assoc, hg_gS, Matrix.mul_one, hA_AS]
              congr 1
              rw [Finset.sum_eq_single j]
              · simp [Matrix.one_apply]
              · intro i _ hij; simp [Matrix.one_apply, hij]
              · intro hj; exact absurd (Finset.mem_univ j) hj
        _ = gS₀ * (∑ l : Fin N, AS₀ l j • ((∑ i : Fin N, A₀ i l • ρ₀ i) * g₀)) * gS₀ := by rw [hmid]
        _ = gS₀ * (∑ l : Fin N, AS₀ l j • (g₀ * ρ₀ l)) * gS₀ := by
              congr 2; exact Finset.sum_congr rfl fun l _ => by rw [hrel0 l]
        _ = (∑ l : Fin N, AS₀ l j • ((gS₀ * g₀) * ρ₀ l)) * gS₀ := by
              rw [Finset.mul_sum]
              congr 1; exact Finset.sum_congr rfl fun l _ => by rw [hsm_mul, Matrix.mul_assoc]
        _ = (∑ l : Fin N, AS₀ l j • ρ₀ l) * gS₀ := by
              congr 1; exact Finset.sum_congr rfl fun l _ => by rw [hgS_g, Matrix.one_mul]
    rw [hvan]; rfl

/-- General orthogonal Hopf-ideal generators inside ANY affine group scheme `G` carrying an
`N`-dimensional algebraic representation `W`: entries of `W Q Wᵀ - Q` and `Wᵀ Q⁻¹ W - Q⁻¹`. -/
def orthIdealGens {k : Type u} [CommRing k] {G : AffineGroupScheme k} {N : ℕ}
    (W : AlgebraicRep G N) (Q : Matrix (Fin N) (Fin N) k) : Set G.H :=
  let Q' := Q.map (algebraMap k G.H)
  let Qi' := Q⁻¹.map (algebraMap k G.H)
  Set.range (fun p : Fin N × Fin N => (W.mat * Q' * W.matᵀ - Q') p.1 p.2) ∪
  Set.range (fun p : Fin N × Fin N => (W.matᵀ * Qi' * W.mat - Qi') p.1 p.2)

/-- General orthogonal ideal `orthIdeal W Q ◁ G.H`. -/
def orthIdeal {k : Type u} [CommRing k] {G : AffineGroupScheme k} {N : ℕ}
    (W : AlgebraicRep G N) (Q : Matrix (Fin N) (Fin N) k) : Ideal G.H :=
  Ideal.span (orthIdealGens W Q)

/-- **GENERAL PROVED ORTHOGONAL HOPF-IDEAL THEOREM:** for ANY affine group scheme `G`,
ANY rank-`N` algebraic representation `W`, and ANY symmetric non-degenerate matrix `Q`,
`orthIdeal W Q` is a Hopf ideal of `G.H`! -/
theorem orthIdeal_isHopfIdeal {k : Type u} [CommRing k] {G : AffineGroupScheme k} {N : ℕ}
    (W : AlgebraicRep G N) (Q : Matrix (Fin N) (Fin N) k)
    (hSymm : Q.IsSymm) (hNondeg : IsUnit Q.det) :
    Ideal.IsHopfIdeal k (orthIdeal W Q) := by
  let I := orthIdeal W Q
  let Q' := Q.map (algebraMap k G.H)
  let Qi' := Q⁻¹.map (algebraMap k G.H)
  let X := W.mat
  have hQ_inv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hNondeg
  have hinv_Q : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hNondeg
  have hQi_symm : Q⁻¹.IsSymm := by
    have h1 : Q⁻¹ᵀ * Q = 1 := by
      have ht := congrArg Matrix.transpose hQ_inv
      rw [Matrix.transpose_mul, Matrix.transpose_one, hSymm.eq] at ht
      exact ht
    calc Q⁻¹ᵀ = Q⁻¹ᵀ * 1 := (Matrix.mul_one _).symm
      _ = Q⁻¹ᵀ * (Q * Q⁻¹) := by rw [hQ_inv]
      _ = (Q⁻¹ᵀ * Q) * Q⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = Q⁻¹ := by rw [h1, Matrix.one_mul]
  apply isHopfIdeal_span (orthIdealGens W Q)
  · rintro _ (⟨⟨a, b⟩, rfl⟩ | ⟨⟨a, b⟩, rfl⟩)
    · have hmap : (X * Q' * Xᵀ - Q').map (Bialgebra.counitAlgHom k G.H).toRingHom = 0 := by
        rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
        have hX1 : X.map (Bialgebra.counitAlgHom k G.H).toRingHom = 1 := by
          ext i j; exact W.counit_mat i j
        have hQ1 : Q'.map (Bialgebra.counitAlgHom k G.H).toRingHom = Q := by
          ext i j; simp [Q']
        rw [hX1, hQ1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, sub_self]
      exact congrFun (congrFun hmap a) b
    · have hmap : (Xᵀ * Qi' * X - Qi').map (Bialgebra.counitAlgHom k G.H).toRingHom = 0 := by
        rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
        have hX1 : X.map (Bialgebra.counitAlgHom k G.H).toRingHom = 1 := by
          ext i j; exact W.counit_mat i j
        have hQ1 : Qi'.map (Bialgebra.counitAlgHom k G.H).toRingHom = Q⁻¹ := by
          ext i j; simp [Qi']
        rw [hX1, hQ1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, sub_self]
      exact congrFun (congrFun hmap a) b
  · let π := Ideal.Quotient.mkₐ k I
    let Φ : G.H →ₐ[k] (G.H ⧸ I) ⊗[k] (G.H ⧸ I) :=
      (Algebra.TensorProduct.map π π).comp (Bialgebra.comulAlgHom k G.H)
    let ιL : G.H →ₐ[k] (G.H ⧸ I) ⊗[k] (G.H ⧸ I) := Algebra.TensorProduct.includeLeft.comp π
    let ιR : G.H →ₐ[k] (G.H ⧸ I) ⊗[k] (G.H ⧸ I) := Algebra.TensorProduct.includeRight.comp π
    let X₁ := X.map ιL.toRingHom
    let X₂ := X.map ιR.toRingHom
    let Q₀ := Q.map (algebraMap k ((G.H ⧸ I) ⊗[k] (G.H ⧸ I)))
    let Qi₀ := Q⁻¹.map (algebraMap k ((G.H ⧸ I) ⊗[k] (G.H ⧸ I)))
    have hΦX : X.map Φ.toRingHom = X₁ * X₂ := by
      ext i j
      change (Algebra.TensorProduct.map π π) (Coalgebra.comul (R := k) (W.mat i j)) =
        ∑ c : Fin N, X₁ i c * X₂ c j
      rw [W.comul_mat i j, map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      change π (X i c) ⊗ₜ[k] π (X c j) = (π (X i c) ⊗ₜ[k] 1) * (1 ⊗ₜ[k] π (X c j))
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    have hQL : Q'.map ιL.toRingHom = Q₀ := by
      ext u v; change ιL (algebraMap k G.H (Q u v)) = algebraMap k _ (Q u v); exact ιL.commutes _
    have hQR : Q'.map ιR.toRingHom = Q₀ := by
      ext u v; change ιR (algebraMap k G.H (Q u v)) = algebraMap k _ (Q u v); exact ιR.commutes _
    have hQiL : Qi'.map ιL.toRingHom = Qi₀ := by
      ext u v; change ιL (algebraMap k G.H (Q⁻¹ u v)) = algebraMap k _ (Q⁻¹ u v); exact ιL.commutes _
    have hQiR : Qi'.map ιR.toRingHom = Qi₀ := by
      ext u v; change ιR (algebraMap k G.H (Q⁻¹ u v)) = algebraMap k _ (Q⁻¹ u v); exact ιR.commutes _
    have hX1Q : X₁ * Q₀ * X₁ᵀ = Q₀ := by
      ext i j
      have h0 : Ideal.Quotient.mk I ((X * Q' * Xᵀ - Q') i j) = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (Or.inl ⟨(i, j), rfl⟩))
      have h1 := congrArg (Algebra.TensorProduct.includeLeft : (G.H ⧸ I) →ₐ[k] (G.H ⧸ I) ⊗[k] (G.H ⧸ I)) h0
      rw [map_zero] at h1
      have hmat : (X * Q' * Xᵀ - Q').map ιL.toRingHom = X₁ * Q₀ * X₁ᵀ - Q₀ := by
        rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hQL]
      have hval := congrFun (congrFun hmat i) j
      rw [Matrix.map_apply] at hval
      exact sub_eq_zero.mp (hval.symm.trans h1)
    have hX2Q : X₂ * Q₀ * X₂ᵀ = Q₀ := by
      ext i j
      have h0 : Ideal.Quotient.mk I ((X * Q' * Xᵀ - Q') i j) = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (Or.inl ⟨(i, j), rfl⟩))
      have h1 := congrArg (Algebra.TensorProduct.includeRight : (G.H ⧸ I) →ₐ[k] (G.H ⧸ I) ⊗[k] (G.H ⧸ I)) h0
      rw [map_zero] at h1
      have hmat : (X * Q' * Xᵀ - Q').map ιR.toRingHom = X₂ * Q₀ * X₂ᵀ - Q₀ := by
        rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hQR]
      have hval := congrFun (congrFun hmat i) j
      rw [Matrix.map_apply] at hval
      exact sub_eq_zero.mp (hval.symm.trans h1)
    have hX1Qi : X₁ᵀ * Qi₀ * X₁ = Qi₀ := by
      ext i j
      have h0 : Ideal.Quotient.mk I ((Xᵀ * Qi' * X - Qi') i j) = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (Or.inr ⟨(i, j), rfl⟩))
      have h1 := congrArg (Algebra.TensorProduct.includeLeft : (G.H ⧸ I) →ₐ[k] (G.H ⧸ I) ⊗[k] (G.H ⧸ I)) h0
      rw [map_zero] at h1
      have hmat : (Xᵀ * Qi' * X - Qi').map ιL.toRingHom = X₁ᵀ * Qi₀ * X₁ - Qi₀ := by
        rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hQiL]
      have hval := congrFun (congrFun hmat i) j
      rw [Matrix.map_apply] at hval
      exact sub_eq_zero.mp (hval.symm.trans h1)
    have hX2Qi : X₂ᵀ * Qi₀ * X₂ = Qi₀ := by
      ext i j
      have h0 : Ideal.Quotient.mk I ((Xᵀ * Qi' * X - Qi') i j) = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (Or.inr ⟨(i, j), rfl⟩))
      have h1 := congrArg (Algebra.TensorProduct.includeRight : (G.H ⧸ I) →ₐ[k] (G.H ⧸ I) ⊗[k] (G.H ⧸ I)) h0
      rw [map_zero] at h1
      have hmat : (Xᵀ * Qi' * X - Qi').map ιR.toRingHom = X₂ᵀ * Qi₀ * X₂ - Qi₀ := by
        rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hQiR]
      have hval := congrFun (congrFun hmat i) j
      rw [Matrix.map_apply] at hval
      exact sub_eq_zero.mp (hval.symm.trans h1)
    rintro _ (⟨⟨a, b⟩, rfl⟩ | ⟨⟨a, b⟩, rfl⟩)
    · have hmap : (X * Q' * Xᵀ - Q').map Φ.toRingHom = 0 := by
        rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hΦX,
          Matrix.transpose_mul]
        have hQΦ : Q'.map Φ.toRingHom = Q₀ := by
          ext u v; change Φ (algebraMap k G.H (Q u v)) = algebraMap k _ (Q u v); exact Φ.commutes _
        rw [hQΦ]
        calc (X₁ * X₂) * Q₀ * (X₂ᵀ * X₁ᵀ) - Q₀
            = X₁ * (X₂ * Q₀ * X₂ᵀ) * X₁ᵀ - Q₀ := by simp only [Matrix.mul_assoc]
          _ = X₁ * Q₀ * X₁ᵀ - Q₀ := by rw [hX2Q]
          _ = 0 := by rw [hX1Q, sub_self]
      exact congrFun (congrFun hmap a) b
    · have hmap : (Xᵀ * Qi' * X - Qi').map Φ.toRingHom = 0 := by
        rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hΦX,
          Matrix.transpose_mul]
        have hQΦ : Qi'.map Φ.toRingHom = Qi₀ := by
          ext u v; change Φ (algebraMap k G.H (Q⁻¹ u v)) = algebraMap k _ (Q⁻¹ u v); exact Φ.commutes _
        rw [hQΦ]
        calc (X₂ᵀ * X₁ᵀ) * Qi₀ * (X₁ * X₂) - Qi₀
            = X₂ᵀ * (X₁ᵀ * Qi₀ * X₁) * X₂ - Qi₀ := by simp only [Matrix.mul_assoc]
          _ = X₂ᵀ * Qi₀ * X₂ - Qi₀ := by rw [hX1Qi]
          _ = 0 := by rw [hX2Qi, sub_self]
      exact congrFun (congrFun hmap a) b
  · let π := Ideal.Quotient.mk I
    have hSX_mul : X.map (HopfAlgebra.antipode k) * X = 1 := by
      ext u v
      have h := congrArg (fun f : G.H →ₗ[k] G.H => f (W.mat u v))
        (HopfAlgebra.mul_antipode_rTensor_comul (R := k) (A := G.H))
      simp only [LinearMap.comp_apply, W.comul_mat u v, map_sum, LinearMap.rTensor_tmul,
        LinearMap.mul'_apply, Algebra.linearMap_apply, W.counit_mat u v] at h
      calc (X.map (HopfAlgebra.antipode k) * X) u v
          = ∑ c : Fin N, HopfAlgebra.antipode k (W.mat u c) * W.mat c v := rfl
        _ = algebraMap k G.H ((1 : Matrix (Fin N) (Fin N) k) u v) := h
        _ = (1 : Matrix (Fin N) (Fin N) G.H) u v := by by_cases huv : u = v <;> simp [Matrix.one_apply, huv]
    have hX_mul_S : X * X.map (HopfAlgebra.antipode k) = 1 := by
      ext u v
      have h := congrArg (fun f : G.H →ₗ[k] G.H => f (W.mat u v))
        (HopfAlgebra.mul_antipode_lTensor_comul (R := k) (A := G.H))
      simp only [LinearMap.comp_apply, W.comul_mat u v, map_sum, LinearMap.lTensor_tmul,
        LinearMap.mul'_apply, Algebra.linearMap_apply, W.counit_mat u v] at h
      calc (X * X.map (HopfAlgebra.antipode k)) u v
          = ∑ c : Fin N, W.mat u c * HopfAlgebra.antipode k (W.mat c v) := rfl
        _ = algebraMap k G.H ((1 : Matrix (Fin N) (Fin N) k) u v) := h
        _ = (1 : Matrix (Fin N) (Fin N) G.H) u v := by by_cases huv : u = v <;> simp [Matrix.one_apply, huv]
    let Q₀ : Matrix (Fin N) (Fin N) (G.H ⧸ I) := Q'.map π
    let Qi₀ : Matrix (Fin N) (Fin N) (G.H ⧸ I) := Qi'.map π
    let X₀ : Matrix (Fin N) (Fin N) (G.H ⧸ I) := X.map π
    let XS₀ : Matrix (Fin N) (Fin N) (G.H ⧸ I) := (X.map (HopfAlgebra.antipode k)).map π
    have hXS_X : XS₀ * X₀ = 1 := by
      rw [← Matrix.map_mul, hSX_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    have hX_XS : X₀ * XS₀ = 1 := by
      rw [← Matrix.map_mul, hX_mul_S, Matrix.map_one _ (map_zero _) (map_one _)]
    have hQ_mod : Q₀ * Qi₀ = 1 := by
      ext u v
      have h := congrFun (congrFun hQ_inv u) v
      rw [Matrix.mul_apply] at h
      simp only [Q₀, Qi₀, Q', Qi', Matrix.mul_apply, Matrix.map_apply, ← map_mul, ← map_sum]
      rw [h]; by_cases huv : u = v <;> simp [Matrix.one_apply, huv]
    have hQiQ_mod : Qi₀ * Q₀ = 1 := by
      ext u v
      have h := congrFun (congrFun hinv_Q u) v
      rw [Matrix.mul_apply] at h
      simp only [Q₀, Qi₀, Q', Qi', Matrix.mul_apply, Matrix.map_apply, ← map_mul, ← map_sum]
      rw [h]; by_cases huv : u = v <;> simp [Matrix.one_apply, huv]
    have hQ0_symm : Q₀ᵀ = Q₀ := by ext u v; simp [Q₀, Q', hSymm.apply u v]
    have hQi0_symm : Qi₀ᵀ = Qi₀ := by ext u v; simp [Qi₀, Qi', hQi_symm.apply u v]
    have h1_mod : X₀ * Q₀ * X₀ᵀ = Q₀ := by
      have h1 : (X * Q' * Xᵀ).map π = X₀ * Q₀ * X₀ᵀ := by
        rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
      rw [← h1]; ext u v
      exact sub_eq_zero.mp ((Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (Or.inl ⟨(u, v), rfl⟩)))
    have h2_mod : X₀ᵀ * Qi₀ * X₀ = Qi₀ := by
      have h1 : (Xᵀ * Qi' * X).map π = X₀ᵀ * Qi₀ * X₀ := by
        rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
      rw [← h1]; ext u v
      exact sub_eq_zero.mp ((Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (Or.inr ⟨(u, v), rfl⟩)))
    have hXS_eq : XS₀ = Q₀ * X₀ᵀ * Qi₀ := by
      calc XS₀ = XS₀ * (Q₀ * Qi₀) := by rw [hQ_mod, Matrix.mul_one]
        _ = XS₀ * (X₀ * Q₀ * X₀ᵀ) * Qi₀ := by rw [h1_mod, Matrix.mul_assoc]
        _ = (XS₀ * X₀) * Q₀ * X₀ᵀ * Qi₀ := by simp only [Matrix.mul_assoc]
        _ = Q₀ * X₀ᵀ * Qi₀ := by rw [hXS_X, Matrix.one_mul]
    have hTrans : (Q₀ * X₀ᵀ * Qi₀)ᵀ = Qi₀ * X₀ * Q₀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hQ0_symm, hQi0_symm, Matrix.transpose_transpose]
      simp only [Matrix.mul_assoc]
    have hS_alg : ∀ x y : G.H, HopfAlgebra.antipode k (x * y) =
        HopfAlgebra.antipode k x * HopfAlgebra.antipode k y := fun x y => by
      rw [HopfAlgebra.antipode_mul_antidistrib, mul_comm]
    have hS_const : ∀ c : k, HopfAlgebra.antipode k (algebraMap k G.H c) = algebraMap k G.H c := fun c => by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, HopfAlgebra.antipode_one]
    rintro _ (⟨⟨a, b⟩, rfl⟩ | ⟨⟨a, b⟩, rfl⟩)
    · rw [← Ideal.Quotient.eq_zero_iff_mem]
      change π (HopfAlgebra.antipode k ((X * Q' * Xᵀ - Q') a b)) = 0
      have hLHS : π (HopfAlgebra.antipode k ((X * Q' * Xᵀ - Q') a b)) =
          (XS₀ * Q₀ * XS₀ᵀ - Q₀) a b := by
        simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
          map_sub, map_sum, Finset.sum_mul, hS_alg, hS_const, map_mul, Q']
        rfl
      rw [hLHS, hXS_eq, hTrans]
      have hvan : (Q₀ * X₀ᵀ * Qi₀) * Q₀ * (Qi₀ * X₀ * Q₀) - Q₀ = 0 := by
        calc (Q₀ * X₀ᵀ * Qi₀) * Q₀ * (Qi₀ * X₀ * Q₀) - Q₀
            = Q₀ * X₀ᵀ * (Qi₀ * Q₀) * (Qi₀ * X₀ * Q₀) - Q₀ := by simp only [Matrix.mul_assoc]
          _ = Q₀ * (X₀ᵀ * Qi₀ * X₀) * Q₀ - Q₀ := by rw [hQiQ_mod, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Q₀ * Qi₀ * Q₀ - Q₀ := by rw [h2_mod]
          _ = 0 := by rw [hQ_mod, Matrix.one_mul, sub_self]
      rw [hvan]; rfl
    · rw [← Ideal.Quotient.eq_zero_iff_mem]
      change π (HopfAlgebra.antipode k ((Xᵀ * Qi' * X - Qi') a b)) = 0
      have hLHS : π (HopfAlgebra.antipode k ((Xᵀ * Qi' * X - Qi') a b)) =
          (XS₀ᵀ * Qi₀ * XS₀ - Qi₀) a b := by
        simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
          map_sub, map_sum, Finset.sum_mul, hS_alg, hS_const, map_mul, Qi']
        rfl
      rw [hLHS, hXS_eq, hTrans]
      have hvan : (Qi₀ * X₀ * Q₀) * Qi₀ * (Q₀ * X₀ᵀ * Qi₀) - Qi₀ = 0 := by
        calc (Qi₀ * X₀ * Q₀) * Qi₀ * (Q₀ * X₀ᵀ * Qi₀) - Qi₀
            = Qi₀ * X₀ * (Q₀ * Qi₀) * (Q₀ * X₀ᵀ * Qi₀) - Qi₀ := by simp only [Matrix.mul_assoc]
          _ = Qi₀ * (X₀ * Q₀ * X₀ᵀ) * Qi₀ - Qi₀ := by rw [hQ_mod, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Qi₀ * Q₀ * Qi₀ - Qi₀ := by rw [h1_mod]
          _ = 0 := by rw [hQiQ_mod, Matrix.one_mul, sub_self]
      rw [hvan]; rfl

/-! ### 2. Special Linear `SL_d`, Special Orthogonal `SO(V, Q)`, and Spin Group Scheme `Spin(V, Q)` -/

section MatrixGroupSchemes

variable (k : Type u) [CommRing k]

end MatrixGroupSchemes

section SLCoordInstances

variable {k : Type u} [CommRing k]

/-- Matrix coordinate polynomial ring `k[X_{ab}]`. -/
abbrev MatPoly (k : Type u) [CommRing k] (d : ℕ) := MvPolynomial (Fin d × Fin d) k

/-- The generic `d × d` matrix `X` over `MatPoly k d`. -/
def genericMat (k : Type u) [CommRing k] (d : ℕ) : Matrix (Fin d) (Fin d) (MatPoly k d) :=
  Matrix.of fun a b => MvPolynomial.X (a, b)

/-- The ideal `⟨det(X) - 1⟩ ◁ k[X_{ab}]` cutting out `SL_d`. -/
def slIdeal (k : Type u) [CommRing k] (d : ℕ) : Ideal (MatPoly k d) :=
  Ideal.span {(genericMat k d).det - 1}

/-- Coordinate ring `𝒪(SL_d) = k[X_{ab}] / ⟨det(X) - 1⟩` (opaque `def` to prevent
double-quotient / `MvPolynomial` typeclass synthesis diamonds). -/
def SLCoordRing (k : Type u) [CommRing k] (d : ℕ) : Type u := MatPoly k d ⧸ slIdeal k d

instance (d : ℕ) : CommRing (SLCoordRing k d) :=
  Ideal.Quotient.commRing (slIdeal k d)

instance (d : ℕ) : Algebra k (SLCoordRing k d) :=
  Ideal.Quotient.algebra k

end SLCoordInstances

section MatrixGroupSchemes2

variable (k : Type u) [CommRing k]

/-- Canonical quotient map `k[X_{ab}] →ₐ[k] SLCoordRing k d`. -/
def slMk (d : ℕ) : MatPoly k d →ₐ[k] SLCoordRing k d :=
  Ideal.Quotient.mkₐ k (slIdeal k d)

/-- Universal lift out of `SLCoordRing k d`. -/
def slLift {d : ℕ} {R : Type*} [CommRing R] [Algebra k R]
    (f : MatPoly k d →ₐ[k] R) (hf : ∀ x ∈ slIdeal k d, f x = 0) :
    SLCoordRing k d →ₐ[k] R :=
  Ideal.Quotient.liftₐ (slIdeal k d) f hf

@[simp]
lemma slLift_slMk {d : ℕ} {R : Type*} [CommRing R] [Algebra k R]
    (f : MatPoly k d →ₐ[k] R) (hf : ∀ x ∈ slIdeal k d, f x = 0) (x : MatPoly k d) :
    slLift k f hf (slMk k d x) = f x := rfl

lemma slAlgHom_ext {d : ℕ} {R : Type*} [CommRing R] [Algebra k R]
    {f g : SLCoordRing k d →ₐ[k] R}
    (h : f.comp (slMk k d) = g.comp (slMk k d)) : f = g :=
  Ideal.Quotient.algHom_ext k h

/-- The generic `SL_d` matrix over `SLCoordRing k d`. -/
def slMat (d : ℕ) : Matrix (Fin d) (Fin d) (SLCoordRing k d) :=
  (genericMat k d).map (slMk k d).toRingHom

lemma slMat_det (d : ℕ) : (slMat k d).det = 1 := by
  have h1 : (slMat k d).det = slMk k d (genericMat k d).det :=
    (RingHom.map_det (slMk k d).toRingHom (genericMat k d)).symm
  rw [h1]
  exact sub_eq_zero.mp ((Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span rfl))

lemma tmul_one_mul_one_tmul {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (a b : A) :
    a ⊗ₜ[R] b = (a ⊗ₜ[R] (1 : A)) * ((1 : A) ⊗ₜ[R] b) := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- Matrix comultiplication `Δ(X_{ab}) = ∑_c X_{ac} ⊗ X_{cb}` directly on `SLCoordRing k d`. -/
def slComulAlgHom (d : ℕ) : SLCoordRing k d →ₐ[k] SLCoordRing k d ⊗[k] SLCoordRing k d :=
  slLift k
    (MvPolynomial.aeval fun p : Fin d × Fin d =>
      ∑ c : Fin d, slMat k d p.1 c ⊗ₜ[k] slMat k d c p.2)
    (by
      intro x hx
      let f : MatPoly k d →ₐ[k] SLCoordRing k d ⊗[k] SLCoordRing k d :=
        MvPolynomial.aeval fun p : Fin d × Fin d =>
          ∑ c : Fin d, slMat k d p.1 c ⊗ₜ[k] slMat k d c p.2
      change f x = 0
      refine Submodule.span_induction (p := fun x _ => f x = 0)
        (by
          rintro _ rfl
          rw [map_sub, map_one]
          have hdet : f (genericMat k d).det = ((genericMat k d).map f.toRingHom).det :=
            RingHom.map_det f.toRingHom (genericMat k d)
          have hmul : (genericMat k d).map f.toRingHom =
              (slMat k d).map (Algebra.TensorProduct.includeLeft : SLCoordRing k d →ₐ[k] _).toRingHom *
              (slMat k d).map (Algebra.TensorProduct.includeRight : SLCoordRing k d →ₐ[k] _).toRingHom := by
            ext a b
            simp only [Matrix.map_apply, Matrix.mul_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
              Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
              genericMat, Matrix.of_apply, f, MvPolynomial.aeval_X]
            refine Finset.sum_congr rfl fun j _ => ?_
            exact tmul_one_mul_one_tmul (slMat k d a j) (slMat k d j b)
          have hL : ((slMat k d).map (Algebra.TensorProduct.includeLeft : SLCoordRing k d →ₐ[k] SLCoordRing k d ⊗[k] SLCoordRing k d).toRingHom).det = 1 := by
            have h1 : ((slMat k d).map (Algebra.TensorProduct.includeLeft : SLCoordRing k d →ₐ[k] SLCoordRing k d ⊗[k] SLCoordRing k d).toRingHom).det =
                (Algebra.TensorProduct.includeLeft : SLCoordRing k d →ₐ[k] SLCoordRing k d ⊗[k] SLCoordRing k d) (slMat k d).det :=
              (RingHom.map_det _ _).symm
            rw [h1, slMat_det, map_one]
          have hR : ((slMat k d).map (Algebra.TensorProduct.includeRight : SLCoordRing k d →ₐ[k] SLCoordRing k d ⊗[k] SLCoordRing k d).toRingHom).det = 1 := by
            have h1 : ((slMat k d).map (Algebra.TensorProduct.includeRight : SLCoordRing k d →ₐ[k] SLCoordRing k d ⊗[k] SLCoordRing k d).toRingHom).det =
                (Algebra.TensorProduct.includeRight : SLCoordRing k d →ₐ[k] SLCoordRing k d ⊗[k] SLCoordRing k d) (slMat k d).det :=
              (RingHom.map_det _ _).symm
            rw [h1, slMat_det, map_one]
          rw [hdet, hmul, Matrix.det_mul, hL, hR, mul_one, sub_self])
        (map_zero _) (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun c a _ ha => by change f (c * a) = 0; rw [map_mul, ha, mul_zero]) hx)

/-- Matrix counit `ε(X_{ab}) = δ_{ab}` directly on `SLCoordRing k d`. -/
def slCounitAlgHom (d : ℕ) : SLCoordRing k d →ₐ[k] k :=
  slLift k
    (MvPolynomial.aeval fun p : Fin d × Fin d => (1 : Matrix (Fin d) (Fin d) k) p.1 p.2)
    (by
      intro x hx
      let f : MatPoly k d →ₐ[k] k :=
        MvPolynomial.aeval fun p : Fin d × Fin d => (1 : Matrix (Fin d) (Fin d) k) p.1 p.2
      change f x = 0
      refine Submodule.span_induction (p := fun x _ => f x = 0)
        (by
          rintro _ rfl
          rw [map_sub, map_one]
          have hdet : f (genericMat k d).det = ((genericMat k d).map f.toRingHom).det :=
            RingHom.map_det f.toRingHom (genericMat k d)
          have h1 : (genericMat k d).map f.toRingHom = 1 := by ext a b; simp [genericMat, f]
          rw [hdet, h1, Matrix.det_one, sub_self])
        (map_zero _) (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun c a _ ha => by change f (c * a) = 0; rw [map_mul, ha, mul_zero]) hx)

/-- Genuine `Bialgebra k (SLCoordRing k d)` directly via `Bialgebra.ofAlgHom`. -/
instance slCoordRingBialgebra (d : ℕ) : Bialgebra k (SLCoordRing k d) :=
  Bialgebra.ofAlgHom (slComulAlgHom k d) (slCounitAlgHom k d)
    (by
      apply slAlgHom_ext k
      apply MvPolynomial.algHom_ext
      rintro ⟨a, b⟩
      simp only [AlgHom.comp_apply, slComulAlgHom, slLift_slMk, MvPolynomial.aeval_X,
        map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, TensorProduct.sum_tmul,
        TensorProduct.tmul_sum, slMat, genericMat, Matrix.map_apply, Matrix.of_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => rfl)
    (by
      apply slAlgHom_ext k
      apply MvPolynomial.algHom_ext
      rintro ⟨a, b⟩
      simp only [AlgHom.comp_apply, slComulAlgHom, slCounitAlgHom, slLift_slMk,
        MvPolynomial.aeval_X, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        slMat, genericMat, Matrix.map_apply, Matrix.of_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [Finset.sum_eq_single a]
      · simp [Matrix.one_apply]
      · intro c _ hca; simp [Matrix.one_apply, hca.symm]
      · intro ha; exact absurd (Finset.mem_univ a) ha)
    (by
      apply slAlgHom_ext k
      apply MvPolynomial.algHom_ext
      rintro ⟨a, b⟩
      simp only [AlgHom.comp_apply, slComulAlgHom, slCounitAlgHom, slLift_slMk,
        MvPolynomial.aeval_X, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        slMat, genericMat, Matrix.map_apply, Matrix.of_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [Finset.sum_eq_single b]
      · simp [Matrix.one_apply]
      · intro c _ hcb; simp [Matrix.one_apply, hcb]
      · intro hb; exact absurd (Finset.mem_univ b) hb)

/-- Antipode on `SLCoordRing k d`: `X ↦ adjugate(X)`. -/
def slAntipodeAlgHom (d : ℕ) : SLCoordRing k d →ₐ[k] SLCoordRing k d :=
  slLift k
    (MvPolynomial.aeval fun p : Fin d × Fin d => (slMat k d).adjugate p.1 p.2)
    (by
      intro x hx
      let f : MatPoly k d →ₐ[k] SLCoordRing k d :=
        MvPolynomial.aeval fun p : Fin d × Fin d => (slMat k d).adjugate p.1 p.2
      change f x = 0
      refine Submodule.span_induction (p := fun x _ => f x = 0)
        (by
          rintro _ rfl
          rw [map_sub, map_one]
          have hdet : f (genericMat k d).det = ((genericMat k d).map f.toRingHom).det :=
            RingHom.map_det f.toRingHom (genericMat k d)
          have hmap : (genericMat k d).map f.toRingHom = (slMat k d).adjugate := by
            ext a b; simp [genericMat, f]
          have hdet_adj : (slMat k d).adjugate.det = 1 := by
            have hmul : ((slMat k d) * (slMat k d).adjugate).det = 1 := by
              rw [Matrix.mul_adjugate, slMat_det, one_smul, Matrix.det_one]
            rw [Matrix.det_mul, slMat_det, one_mul] at hmul
            exact hmul
          rw [hdet, hmap, hdet_adj, sub_self])
        (map_zero _) (fun a b _ _ ha hb => by rw [map_add, ha, hb, add_zero])
        (fun c a _ ha => by change f (c * a) = 0; rw [map_mul, ha, mul_zero]) hx)

@[simp]
lemma slComulAlgHom_slMat (d : ℕ) (a b : Fin d) :
    slComulAlgHom k d (slMat k d a b) = ∑ c : Fin d, slMat k d a c ⊗ₜ[k] slMat k d c b := by
  change slLift k _ _ (slMk k d (MvPolynomial.X (a, b))) = _
  rw [slLift_slMk, MvPolynomial.aeval_X]

@[simp]
lemma slCounitAlgHom_slMat (d : ℕ) (a b : Fin d) :
    slCounitAlgHom k d (slMat k d a b) = (1 : Matrix (Fin d) (Fin d) k) a b := by
  change slLift k _ _ (slMk k d (MvPolynomial.X (a, b))) = _
  rw [slLift_slMk, MvPolynomial.aeval_X]

@[simp]
lemma slAntipodeAlgHom_slMat (d : ℕ) (a b : Fin d) :
    slAntipodeAlgHom k d (slMat k d a b) = (slMat k d).adjugate a b := by
  change slLift k _ _ (slMk k d (MvPolynomial.X (a, b))) = _
  rw [slLift_slMk, MvPolynomial.aeval_X]

/-- Genuine commutative `HopfAlgebra k (SLCoordRing k d)` via `HopfAlgebra.ofAlgHom`! -/
instance slCoordRingHopfAlgebra (d : ℕ) : HopfAlgebra k (SLCoordRing k d) :=
  HopfAlgebra.ofAlgHom (slAntipodeAlgHom k d)
    (by
      apply slAlgHom_ext k
      apply MvPolynomial.algHom_ext
      rintro ⟨a, b⟩
      change (Algebra.TensorProduct.lift (slAntipodeAlgHom k d) (AlgHom.id k _) fun _ => Commute.all _)
          (slComulAlgHom k d (slMat k d a b)) =
        algebraMap k _ (slCounitAlgHom k d (slMat k d a b))
      rw [slComulAlgHom_slMat, slCounitAlgHom_slMat, map_sum]
      have hmul := congrFun (congrFun (Matrix.adjugate_mul (slMat k d)) a) b
      rw [slMat_det, one_smul] at hmul
      calc ∑ c : Fin d, (Algebra.TensorProduct.lift (slAntipodeAlgHom k d) (AlgHom.id k _) fun _ => Commute.all _)
              (slMat k d a c ⊗ₜ[k] slMat k d c b)
          = ∑ c : Fin d, (slMat k d).adjugate a c * slMat k d c b := by
              refine Finset.sum_congr rfl fun c _ => ?_
              change slAntipodeAlgHom k d (slMat k d a c) * slMat k d c b = _
              rw [slAntipodeAlgHom_slMat]
        _ = (1 : Matrix (Fin d) (Fin d) (SLCoordRing k d)) a b := hmul
        _ = algebraMap k (SLCoordRing k d) ((1 : Matrix (Fin d) (Fin d) k) a b) := by
              by_cases hab : a = b <;> simp [Matrix.one_apply, hab])
    (by
      apply slAlgHom_ext k
      apply MvPolynomial.algHom_ext
      rintro ⟨a, b⟩
      change (Algebra.TensorProduct.lift (AlgHom.id k _) (slAntipodeAlgHom k d) fun _ _ => Commute.all _ _)
          (slComulAlgHom k d (slMat k d a b)) =
        algebraMap k _ (slCounitAlgHom k d (slMat k d a b))
      rw [slComulAlgHom_slMat, slCounitAlgHom_slMat, map_sum]
      have hmul := congrFun (congrFun (Matrix.mul_adjugate (slMat k d)) a) b
      rw [slMat_det, one_smul] at hmul
      calc ∑ c : Fin d, (Algebra.TensorProduct.lift (AlgHom.id k _) (slAntipodeAlgHom k d) fun _ _ => Commute.all _ _)
              (slMat k d a c ⊗ₜ[k] slMat k d c b)
          = ∑ c : Fin d, slMat k d a c * (slMat k d).adjugate c b := by
              refine Finset.sum_congr rfl fun c _ => ?_
              change slMat k d a c * slAntipodeAlgHom k d (slMat k d c b) = _
              rw [slAntipodeAlgHom_slMat]
        _ = (1 : Matrix (Fin d) (Fin d) (SLCoordRing k d)) a b := hmul
        _ = algebraMap k (SLCoordRing k d) ((1 : Matrix (Fin d) (Fin d) k) a b) := by
              by_cases hab : a = b <;> simp [Matrix.one_apply, hab])

/-- **GENUINE AFFINE GROUP SCHEME `SL_d` over `k`** (`AffineGroupScheme k`). -/
def SLGroupScheme (d : ℕ) : AffineGroupScheme k where
  H := SLCoordRing k d
  commRing := inferInstance
  hopf := slCoordRingHopfAlgebra k d

/-- Tautological `d`-dimensional algebraic representation of `SL_d`. -/
def slStdRep (d : ℕ) : AlgebraicRep (SLGroupScheme k d) d where
  mat := slMat k d
  comul_mat a b := slComulAlgHom_slMat k d a b
  counit_mat a b := slCounitAlgHom_slMat k d a b

variable {k}

/-- The special orthogonal ideal `soIdeal Q ◁ 𝒪(SL_N)`. -/
def soIdeal {N : ℕ} (Q : Matrix (Fin N) (Fin N) k) : Ideal (SLGroupScheme k N).H :=
  orthIdeal (slStdRep k N) Q

/-- **Proved Hopf-ideal theorem:** `soIdeal Q` is a Hopf ideal of `𝒪(SL_N)` whenever
`Q` is symmetric and non-degenerate (`IsUnit Q.det`)! -/
theorem soIdeal_isHopfIdeal {N : ℕ} (Q : Matrix (Fin N) (Fin N) k)
    (hSymm : Q.IsSymm) (hNondeg : IsUnit Q.det) :
    Ideal.IsHopfIdeal k (soIdeal Q) :=
  orthIdeal_isHopfIdeal (slStdRep k N) Q hSymm hNondeg

/-- **GENUINE AFFINE SPECIAL ORTHOGONAL GROUP SCHEME `SO(V, Q) : AffineGroupScheme k`**! -/
def SOGroupScheme {N : ℕ} (Q : Matrix (Fin N) (Fin N) k)
    (hSymm : Q.IsSymm) (hNondeg : IsUnit Q.det) : AffineGroupScheme k :=
  letI := soIdeal_isHopfIdeal Q hSymm hNondeg
  ClosedSubgroupScheme (SLGroupScheme k N) (soIdeal Q)

/-- Closed subgroup inclusion `SO(V, Q) ↪ SL_N`. -/
def soToSL {N : ℕ} (Q : Matrix (Fin N) (Fin N) k)
    (hSymm : Q.IsSymm) (hNondeg : IsUnit Q.det) :
    GroupSchemeHom (SOGroupScheme Q hSymm hNondeg) (SLGroupScheme k N) :=
  letI := soIdeal_isHopfIdeal Q hSymm hNondeg
  closedSubgroupIncl (SLGroupScheme k N) (soIdeal Q)

/-- Standard `N`-dimensional vector representation `V` of `SO(V, Q)`. -/
def soVectorRep {N : ℕ} (Q : Matrix (Fin N) (Fin N) k)
    (hSymm : Q.IsSymm) (hNondeg : IsUnit Q.det) :
    AlgebraicRep (SOGroupScheme Q hSymm hNondeg) N :=
  (slStdRep k N).restrict (soToSL Q hSymm hNondeg)

/-- The Spin intertwining ideal inside `𝒪(SL_d × SO(V, Q))`. -/
def spinIntertwineIdeal {N d : ℕ} (Q : Matrix (Fin N) (Fin N) k)
    (hSymm : Q.IsSymm) (hNondeg : IsUnit Q.det)
    (ρ : Fin N → Matrix (Fin d) (Fin d) k) :
    Ideal (ProductGroupScheme (SLGroupScheme k d) (SOGroupScheme Q hSymm hNondeg)).H :=
  intertwineIdeal
    ((slStdRep k d).restrict (productFst _ _))
    ((soVectorRep Q hSymm hNondeg).restrict (productSnd _ _)) ρ

theorem spinIntertwineIdeal_isHopfIdeal {N d : ℕ} (Q : Matrix (Fin N) (Fin N) k)
    (hSymm : Q.IsSymm) (hNondeg : IsUnit Q.det)
    (ρ : Fin N → Matrix (Fin d) (Fin d) k) :
    Ideal.IsHopfIdeal k (spinIntertwineIdeal Q hSymm hNondeg ρ) :=
  intertwineIdeal_isHopfIdeal
    ((slStdRep k d).restrict (productFst _ _))
    ((soVectorRep Q hSymm hNondeg).restrict (productSnd _ _)) ρ

/-- **GENUINE AFFINE SPIN GROUP SCHEME `Spin(V, Q) : AffineGroupScheme k`**! -/
def SpinGroupScheme {N d : ℕ} (Q : Matrix (Fin N) (Fin N) k)
    (hSymm : Q.IsSymm) (hNondeg : IsUnit Q.det)
    (ρ : Fin N → Matrix (Fin d) (Fin d) k) : AffineGroupScheme k :=
  letI := spinIntertwineIdeal_isHopfIdeal Q hSymm hNondeg ρ
  ClosedSubgroupScheme (ProductGroupScheme (SLGroupScheme k d) (SOGroupScheme Q hSymm hNondeg))
    (spinIntertwineIdeal Q hSymm hNondeg ρ)

/-- **Genuine double-cover homomorphism `Ad : Spin(V, Q) ⟶ SO(V, Q)`** (`GroupSchemeHom`)! -/
def spinToSO {N d : ℕ} (Q : Matrix (Fin N) (Fin N) k)
    (hSymm : Q.IsSymm) (hNondeg : IsUnit Q.det)
    (ρ : Fin N → Matrix (Fin d) (Fin d) k) :
    GroupSchemeHom (SpinGroupScheme Q hSymm hNondeg ρ) (SOGroupScheme Q hSymm hNondeg) :=
  letI := spinIntertwineIdeal_isHopfIdeal Q hSymm hNondeg ρ
  (closedSubgroupIncl _ _).comp (productSnd _ _)

/-- **Genuine algebraic spinor representation `S_V` of `Spin(V, Q)`** (`AlgebraicRep`, rank `d`)! -/
def spinorRep {N d : ℕ} (Q : Matrix (Fin N) (Fin N) k)
    (hSymm : Q.IsSymm) (hNondeg : IsUnit Q.det)
    (ρ : Fin N → Matrix (Fin d) (Fin d) k) :
    AlgebraicRep (SpinGroupScheme Q hSymm hNondeg ρ) d :=
  letI := spinIntertwineIdeal_isHopfIdeal Q hSymm hNondeg ρ
  (slStdRep k d).restrict ((closedSubgroupIncl _ _).comp (productFst _ _))

/-- **Genuine algebraic vector representation `V` of `Spin(V, Q)`** (`AlgebraicRep`, rank `N`)! -/
def spinVectorRep {N d : ℕ} (Q : Matrix (Fin N) (Fin N) k)
    (hSymm : Q.IsSymm) (hNondeg : IsUnit Q.det)
    (ρ : Fin N → Matrix (Fin d) (Fin d) k) :
    AlgebraicRep (SpinGroupScheme Q hSymm hNondeg ρ) N :=
  (soVectorRep Q hSymm hNondeg).restrict (spinToSO Q hSymm hNondeg ρ)

/-- Parabolic subgroup ideal in any `G` with an `N`-dimensional rep `W`: stabilizes
`span(e_0, ..., e_{m-1})` (`A_{ij} = 0` for `i ≥ m > j`). -/
def parabolicIdeal {G : AffineGroupScheme k} {N : ℕ} (W : AlgebraicRep G N) (m : ℕ) :
    Ideal G.H :=
  Ideal.span { x | ∃ (i j : Fin N), m ≤ i.1 ∧ j.1 < m ∧ x = W.mat i j }

/-- Levi subgroup ideal in `G`: stabilizes both `span(e_0, ..., e_{m-1})` and its complement
(`A_{ij} = 0` whenever `(i < m) ≠ (j < m)`). -/
def leviIdeal {G : AffineGroupScheme k} {N : ℕ} (W : AlgebraicRep G N) (m : ℕ) :
    Ideal G.H :=
  Ideal.span { x | ∃ (i j : Fin N), (i.1 < m) ≠ (j.1 < m) ∧ x = W.mat i j }

/-- **Associated algebraic spinor bundle `𝒮^{spin}` on any `Spin`-homogeneous quotient `G/P`**
(`HomogeneousQuotient P (SpinGroupScheme ...)`): genuinely locally free of rank `d`! -/
def homogeneousSpinorBundle {N d : ℕ} {Q : Matrix (Fin N) (Fin N) k}
    {hSymm : Q.IsSymm} {hNondeg : IsUnit Q.det}
    {ρ : Fin N → Matrix (Fin d) (Fin d) k}
    {P : AffineGroupScheme k}
    (HQ : HomogeneousQuotient P (SpinGroupScheme Q hSymm hNondeg ρ)) : HQ.X.Modules :=
  homogeneousVectorBundle HQ ((spinorRep Q hSymm hNondeg ρ).restrict HQ.incl)

theorem homogeneousSpinorBundle_locallyFree {N d : ℕ} {Q : Matrix (Fin N) (Fin N) k}
    {hSymm : Q.IsSymm} {hNondeg : IsUnit Q.det}
    {ρ : Fin N → Matrix (Fin d) (Fin d) k}
    {P : AffineGroupScheme k}
    (HQ : HomogeneousQuotient P (SpinGroupScheme Q hSymm hNondeg ρ)) :
    KPOrth.Bundles.IsLocallyFreeOfRank (homogeneousSpinorBundle HQ) d :=
  homogeneousVectorBundle_locallyFree HQ _

end MatrixGroupSchemes2

/-! ### 3. Functor of Points `SpinPoint`, Clifford Spinor Reps, Weight Lattice & KP Blocks -/

section SpinFunctor

variable {k : Type u} [CommRing k] [Invertible (2 : k)]
variable {V : Type v} [AddCommGroup V] [Module k V]

/-- Non-degeneracy of a quadratic form `Q`: its polar bilinear form has trivial radical. -/
def IsNondegenerateQuad (Q : QuadraticForm k V) : Prop :=
  ∀ v : V, (∀ w : V, QuadraticMap.polar Q v w = 0) → v = 0

/-- Functor of points of `Spin(V, Q)` over any commutative `k`-algebra `R`. -/
structure SpinPoint (Q : QuadraticForm k V) (_hNondeg : IsNondegenerateQuad Q)
    (R : Type u) [CommRing R] [Algebra k R] where
  val : CliffordAlgebra (Q.baseChange (A := R))
  mem_even : val ∈ CliffordAlgebra.even (Q.baseChange (A := R))
  spinor_norm : val * CliffordAlgebra.reverse val = 1
  spinor_norm_left : CliffordAlgebra.reverse val * val = 1
  preserves_vec :
    ∀ v : R ⊗[k] V,
      val * ι (Q.baseChange (A := R)) v * CliffordAlgebra.reverse val ∈
        LinearMap.range (ι (Q.baseChange (A := R)))
  preserves_vec_inv :
    ∀ v : R ⊗[k] V,
      CliffordAlgebra.reverse val * ι (Q.baseChange (A := R)) v * val ∈
        LinearMap.range (ι (Q.baseChange (A := R)))

namespace SpinPoint

variable {Q : QuadraticForm k V} {hNondeg : IsNondegenerateQuad Q}
variable {R : Type u} [CommRing R] [Algebra k R]

@[ext]
lemma ext {x y : SpinPoint Q hNondeg R} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

lemma reverse_mem_even {x : CliffordAlgebra (Q.baseChange (A := R))}
    (hx : x ∈ CliffordAlgebra.even (Q.baseChange (A := R))) :
    CliffordAlgebra.reverse x ∈ CliffordAlgebra.even (Q.baseChange (A := R)) :=
  (CliffordAlgebra.reverse_mem_evenOdd_iff (Q := Q.baseChange (A := R)) (n := 0)).mpr hx

instance : Group (SpinPoint Q hNondeg R) where
  one :=
    { val := 1
      mem_even := (CliffordAlgebra.even _).one_mem
      spinor_norm := by simp
      spinor_norm_left := by simp
      preserves_vec := fun v => ⟨v, by simp⟩
      preserves_vec_inv := fun v => ⟨v, by simp⟩ }
  mul x y :=
    { val := x.val * y.val
      mem_even := (CliffordAlgebra.even _).mul_mem x.mem_even y.mem_even
      spinor_norm := by
        rw [CliffordAlgebra.reverse.map_mul, ← mul_assoc, mul_assoc x.val, y.spinor_norm,
          mul_one, x.spinor_norm]
      spinor_norm_left := by
        rw [CliffordAlgebra.reverse.map_mul, ← mul_assoc, mul_assoc (CliffordAlgebra.reverse y.val),
          x.spinor_norm_left, mul_one, y.spinor_norm_left]
      preserves_vec := fun v => by
        obtain ⟨w, hw⟩ := y.preserves_vec v
        obtain ⟨u, hu⟩ := x.preserves_vec w
        refine ⟨u, ?_⟩
        rw [hu, hw, CliffordAlgebra.reverse.map_mul]; noncomm_ring
      preserves_vec_inv := fun v => by
        obtain ⟨w, hw⟩ := x.preserves_vec_inv v
        obtain ⟨u, hu⟩ := y.preserves_vec_inv w
        refine ⟨u, ?_⟩
        rw [hu, hw, CliffordAlgebra.reverse.map_mul]; noncomm_ring }
  inv x :=
    { val := CliffordAlgebra.reverse x.val
      mem_even := reverse_mem_even x.mem_even
      spinor_norm := by rw [CliffordAlgebra.reverse_reverse]; exact x.spinor_norm_left
      spinor_norm_left := by rw [CliffordAlgebra.reverse_reverse]; exact x.spinor_norm
      preserves_vec := fun v => by rw [CliffordAlgebra.reverse_reverse]; exact x.preserves_vec_inv v
      preserves_vec_inv := fun v => by rw [CliffordAlgebra.reverse_reverse]; exact x.preserves_vec v }
  mul_assoc a b c := by ext; exact mul_assoc _ _ _
  one_mul a := by ext; exact one_mul _
  mul_one a := by ext; exact mul_one _
  inv_mul_cancel a := by ext; exact a.spinor_norm_left

/-- The central kernel element `-1 ∈ Spin(V, Q)(R)` generating `ker(Spin → SO) = μ₂`. -/
def negOne : SpinPoint Q hNondeg R where
  val := -1
  mem_even := (CliffordAlgebra.even _).neg_mem (CliffordAlgebra.even _).one_mem
  spinor_norm := by simp
  spinor_norm_left := by simp
  preserves_vec := fun v => ⟨v, by simp⟩
  preserves_vec_inv := fun v => ⟨v, by simp⟩

lemma negOne_sq : (negOne (Q := Q) (hNondeg := hNondeg) (R := R)) * negOne = 1 := by
  ext; change (-1 : CliffordAlgebra _) * (-1) = 1; simp

/-- Maximal parabolic subgroup `P(W₀)(R) ≤ Spin(V, Q)(R)` stabilizing `W₀`. -/
def parabolicSubgroup (W₀ : Submodule R (R ⊗[k] V)) : Subgroup (SpinPoint Q hNondeg R) where
  carrier := { g | ∀ w ∈ W₀,
    g.val * ι (Q.baseChange (A := R)) w * CliffordAlgebra.reverse g.val ∈
      (W₀.map (ι (Q.baseChange (A := R)))) ∧
    CliffordAlgebra.reverse g.val * ι (Q.baseChange (A := R)) w * g.val ∈
      (W₀.map (ι (Q.baseChange (A := R)))) }
  one_mem' w hw := ⟨⟨w, hw, by change ι _ w = 1 * ι _ w * CliffordAlgebra.reverse 1; simp⟩,
    ⟨w, hw, by change ι _ w = CliffordAlgebra.reverse 1 * ι _ w * 1; simp⟩⟩
  mul_mem' {a b} ha hb w hw := by
    constructor
    · obtain ⟨w₁, hw₁, heq₁⟩ := (hb w hw).1
      obtain ⟨w₂, hw₂, heq₂⟩ := (ha w₁ hw₁).1
      refine ⟨w₂, hw₂, ?_⟩
      change _ = a.val * b.val * ι _ w * CliffordAlgebra.reverse (a.val * b.val)
      rw [CliffordAlgebra.reverse.map_mul, heq₂, heq₁]; noncomm_ring
    · obtain ⟨w₁, hw₁, heq₁⟩ := (ha w hw).2
      obtain ⟨w₂, hw₂, heq₂⟩ := (hb w₁ hw₁).2
      refine ⟨w₂, hw₂, ?_⟩
      change _ = CliffordAlgebra.reverse (a.val * b.val) * ι _ w * (a.val * b.val)
      rw [CliffordAlgebra.reverse.map_mul, heq₂, heq₁]; noncomm_ring
  inv_mem' {a} ha w hw := by
    constructor
    · change CliffordAlgebra.reverse a.val * ι _ w * CliffordAlgebra.reverse (CliffordAlgebra.reverse a.val) ∈ _
      rw [CliffordAlgebra.reverse_reverse]; exact (ha w hw).2
    · change CliffordAlgebra.reverse (CliffordAlgebra.reverse a.val) * ι _ w * CliffordAlgebra.reverse a.val ∈ _
      rw [CliffordAlgebra.reverse_reverse]; exact (ha w hw).1

/-- Levi subgroup `L(W₀, W₀*)(R) = P(W₀)(R) ∩ P(W₀*)(R)`. -/
def leviSubgroup (W₀ W₀_dual : Submodule R (R ⊗[k] V)) : Subgroup (SpinPoint Q hNondeg R) :=
  parabolicSubgroup W₀ ⊓ parabolicSubgroup W₀_dual

end SpinPoint

end SpinFunctor

/-! ### 4. Weight Lattice `P_G = ℤ^n ∪ (½ + ℤ)^n` and Kuznetsov–Polishchuk Block Weights -/

def SpinWeight.flip {l : ℕ} (isTypeD : Bool) (μ : SpinWeight l) : SpinWeight l where
  twice i := if isTypeD ∧ i.1 + 1 = l then -μ.twice i else μ.twice i
  isHalf := μ.isHalf
  parity_ok i := by split_ifs <;> [rw [← μ.parity_ok i]; exact μ.parity_ok i]; omega

def SpinWeight.dual {l : ℕ} (isTypeD : Bool) (μ : SpinWeight l) : SpinWeight l :=
  μ.flip (isTypeD && (l % 2 == 1))

theorem SpinWeight.flip_flip {l : ℕ} (isTypeD : Bool) (μ : SpinWeight l) :
    (μ.flip isTypeD).flip isTypeD = μ := by
  ext i
  · simp only [SpinWeight.flip]; split_ifs <;> omega
  · rfl

structure LeviWeight (k l : ℕ) where
  outer : Fin k → ℤ
  inner : SpinWeight l
  outer_parity : ∀ i, (outer i % 2 ≠ 0) ↔ inner.isHalf = true
  outer_antitone : ∀ i j : Fin k, i ≤ j → outer j ≤ outer i

def LeviWeight.IsDominant {k l : ℕ} (isTypeD : Bool) (w : LeviWeight k l) : Prop :=
  if isTypeD then w.inner.IsDominantD else w.inner.IsDominantB

/-- `2 a_t = 2 ⌊(k - t)/2⌋` (the paper §2.4). -/
def kpTwiceAInt (k t : ℕ) : ℕ := 2 * ((k - t) / 2)

/-- `2 a_{t+1/2} = 2 ⌊(k - t - 1)/2⌋ + 1` (the paper §2.4). -/
def kpTwiceAHalf (k t : ℕ) : ℕ := 2 * ((k - t - 1) / 2) + 1

/-- Membership in the integer block `ℬ_t` / enlarged `ℬ̃_t` (`0 ≤ t ≤ k - 1`, eq. (2.5)). -/
def inKPBlockInt (N k l t : ℕ) (isTypeD : Bool) (enlarged : Bool)
    (w : LeviWeight k l) : Prop :=
  t < k ∧ t + k + 2 ≤ N ∧
  w.inner.isHalf = false ∧
  w.IsDominant isTypeD ∧
  (∀ i : Fin k,
    if i.1 < t then
      2 * (t : ℤ) ≤ w.outer i ∧
      w.outer i ≤ 2 * ((t + kpWidth N k t + if enlarged then 1 else 0 : ℕ) : ℤ)
    else
      w.outer i = 2 * (t : ℤ)) ∧
  (∀ i : Fin l, |w.inner.twice i| ≤ (kpTwiceAInt k t : ℤ))

/-- Membership in the half-integer spinor block `ℬ_{t+1/2}` / enlarged `ℬ̃_{t+1/2}` (`0 ≤ t ≤ k - 1`). -/
def inKPBlockHalf (N k l t : ℕ) (isTypeD : Bool) (enlarged : Bool)
    (w : LeviWeight k l) : Prop :=
  t < k ∧ t + k + 2 ≤ N ∧
  w.inner.isHalf = true ∧
  w.IsDominant isTypeD ∧
  (∀ i : Fin k,
    if i.1 < t then
      2 * (t : ℤ) + 1 ≤ w.outer i ∧
      w.outer i ≤ 2 * ((t + kpWidth N k t + if enlarged then 1 else 0 : ℕ) : ℤ) + 1
    else
      w.outer i = 2 * (t : ℤ) + 1) ∧
  (∀ i : Fin l, |w.inner.twice i| ≤ (kpTwiceAHalf k t : ℤ))

/-- Membership in the top tail block `ℬ_t` (`k ≤ t ≤ N - k - 2`, Paper §2.4 above eq. (2.6)):
`N - k - 2 ≥ λ_1 ≥ ... ≥ λ_{k-1} ≥ λ_k = t` and trivial inner weight `0^{n-k}` (so the top
tail blocks `ℬ_k, ℬ_{k+1}, ..., ℬ_{N-k-2}` are pairwise disjoint). -/
def inKPTopTail (N k l t : ℕ) (isTypeD : Bool) (w : LeviWeight k l) : Prop :=
  k ≤ t ∧ t + k + 2 ≤ N ∧
  w.inner.isHalf = false ∧
  w.IsDominant isTypeD ∧
  (∀ i : Fin k, 2 * (t : ℤ) ≤ w.outer i ∧ w.outer i ≤ 2 * ((t + kpWidth N k t : ℕ) : ℤ)) ∧
  (∀ h : 0 < k, w.outer ⟨k - 1, Nat.sub_lt h Nat.one_pos⟩ = 2 * (t : ℤ)) ∧
  (∀ i : Fin l, w.inner.twice i = 0)

/-- The top tail blocks `ℬ_t` (`k ≤ t ≤ N - k - 2`) are pairwise disjoint for `k ≥ 1`. -/
theorem inKPTopTail_disjoint {N k l t₁ t₂ : ℕ} {isTypeD : Bool} {w : LeviWeight k l}
    (hk : 0 < k)
    (h1 : inKPTopTail N k l t₁ isTypeD w) (h2 : inKPTopTail N k l t₂ isTypeD w) :
    t₁ = t₂ := by
  have e1 := h1.2.2.2.2.2.1 hk
  have e2 := h2.2.2.2.2.2.1 hk
  omega

/-- Membership in the enlarged top block `ℬ̃_k` (eq. (2.7)). -/
def inKPTopBig (N k l : ℕ) (isTypeD : Bool) (w : LeviWeight k l) : Prop :=
  2 * k + 2 ≤ N ∧
  w.inner.isHalf = false ∧
  w.IsDominant isTypeD ∧
  (∀ i : Fin k, 2 * (k : ℤ) ≤ w.outer i ∧ w.outer i ≤ 2 * ((N - k - 1 : ℕ) : ℤ)) ∧
  (∀ i : Fin l, w.inner.twice i = 0)

/-! ### 5. Algebraic Clifford Spinor Representations (Type `D_n` & Type `B_n`) -/

section SpinorReps

variable {k : Type u} [CommRing k] {E : Type v} [AddCommGroup E] [Module k E]

def hyperbolicQuadForm : QuadraticForm k (E × Module.Dual k E) where
  toFun p := p.2 p.1
  toFun_smul c p := by simp [mul_assoc]
  exists_companion' :=
    ⟨LinearMap.mk₂ k (fun p q => p.2 q.1 + q.2 p.1)
      (fun p₁ p₂ q => by simp; ring) (fun c p q => by simp; ring)
      (fun p q₁ q₂ => by simp; ring) (fun c p q => by simp; ring),
     fun p q => by simp; ring⟩

def spinorVecAction :
    (E × Module.Dual k E) →ₗ[k] Module.End k (CliffordAlgebra (0 : QuadraticForm k E)) where
  toFun p :=
    LinearMap.mulLeft k (ι (0 : QuadraticForm k E) p.1) +
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm k E)) p.2
  map_add' p q := by ext x; simp [map_add, add_mul]; abel
  map_smul' c p := by ext x; simp [map_smul]

def spinorCliffordRep :
    CliffordAlgebra (hyperbolicQuadForm (k := k) (E := E)) →ₐ[k]
      Module.End k (CliffordAlgebra (0 : QuadraticForm k E)) :=
  CliffordAlgebra.lift (hyperbolicQuadForm (k := k) (E := E))
    ⟨spinorVecAction, fun p => by
      ext x
      simp only [mul_apply_eq_comp, spinorVecAction, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.add_apply, LinearMap.mulLeft_apply, Algebra.algebraMap_eq_smul_one,
        one_apply_eq_self, LinearMap.smul_apply, hyperbolicQuadForm, QuadraticMap.coe_mk]
      have h1 : ι (0 : QuadraticForm k E) p.1 * (ι (0 : QuadraticForm k E) p.1 * x) = 0 := by
        rw [← mul_assoc, CliffordAlgebra.ι_sq_scalar]; simp
      have h2 : CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm k E)) p.2
          (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm k E)) p.2 x) = 0 :=
        CliffordAlgebra.contractLeft_contractLeft p.2 x
      have h3 : CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm k E)) p.2
          (ι (0 : QuadraticForm k E) p.1 * x) =
          p.2 p.1 • x - ι (0 : QuadraticForm k E) p.1 *
            CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm k E)) p.2 x :=
        CliffordAlgebra.contractLeft_ι_mul p.2 p.1 x
      rw [map_add, mul_add, h1, h2, h3]; abel⟩

def oddSplitQuadForm : QuadraticForm k ((E × Module.Dual k E) × k) where
  toFun p := p.1.2 p.1.1 + p.2 * p.2
  toFun_smul c p := by simp; ring
  exists_companion' :=
    ⟨LinearMap.mk₂ k (fun p q => p.1.2 q.1.1 + q.1.2 p.1.1 + 2 * p.2 * q.2)
      (fun p₁ p₂ q => by simp; ring) (fun c p q => by simp; ring)
      (fun p q₁ q₂ => by simp; ring) (fun c p q => by simp; ring),
     fun p q => by simp; ring⟩

lemma involute_contractLeft (f : Module.Dual k E) (x : CliffordAlgebra (0 : QuadraticForm k E)) :
    CliffordAlgebra.involute (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm k E)) f x) =
      -(CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm k E)) f (CliffordAlgebra.involute x)) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    simp [CliffordAlgebra.contractLeft_algebraMap, CliffordAlgebra.involute.commutes]
  | add a b ha hb => simp only [map_add, ha, hb]; abel
  | ι_mul m y hy =>
    rw [CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, map_mul,
      CliffordAlgebra.involute_ι, hy, map_mul, CliffordAlgebra.involute_ι]
    have hL : -(ι (0 : QuadraticForm k E) y) * CliffordAlgebra.involute m =
        -(ι (0 : QuadraticForm k E) y * CliffordAlgebra.involute m) := neg_mul _ _
    rw [hL, map_neg, CliffordAlgebra.contractLeft_ι_mul]
    simp only [mul_neg, neg_mul, neg_neg, neg_sub]

def spinorVecActionB :
    ((E × Module.Dual k E) × k) →ₗ[k] Module.End k (CliffordAlgebra (0 : QuadraticForm k E)) where
  toFun p :=
    spinorVecAction p.1 + p.2 • (CliffordAlgebra.involute (Q := (0 : QuadraticForm k E))).toLinearMap
  map_add' p q := by ext x; simp [map_add, add_smul]; abel
  map_smul' c p := by ext x; simp [map_smul, smul_smul]

def spinorCliffordRepB :
    CliffordAlgebra (oddSplitQuadForm (k := k) (E := E)) →ₐ[k]
      Module.End k (CliffordAlgebra (0 : QuadraticForm k E)) :=
  CliffordAlgebra.lift (oddSplitQuadForm (k := k) (E := E))
    ⟨spinorVecActionB, fun p => by
      ext x
      have hsqD : spinorVecAction p.1 (spinorVecAction p.1 x) = p.1.2 p.1.1 • x := by
        simp only [spinorVecAction, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          LinearMap.mulLeft_apply]
        have h1 : ι (0 : QuadraticForm k E) p.1.1 * (ι (0 : QuadraticForm k E) p.1.1 * x) = 0 := by
          rw [← mul_assoc, CliffordAlgebra.ι_sq_scalar]; simp
        have h2 : CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm k E)) p.1.2
            (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm k E)) p.1.2 x) = 0 :=
          CliffordAlgebra.contractLeft_contractLeft p.1.2 x
        have h3 : CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm k E)) p.1.2
            (ι (0 : QuadraticForm k E) p.1.1 * x) =
            p.1.2 p.1.1 • x - ι (0 : QuadraticForm k E) p.1.1 *
              CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm k E)) p.1.2 x :=
          CliffordAlgebra.contractLeft_ι_mul p.1.2 p.1.1 x
        rw [map_add, mul_add, h1, h2, h3]; abel
      have hanti :
          spinorVecAction p.1 (CliffordAlgebra.involute x) +
            CliffordAlgebra.involute (spinorVecAction p.1 x) = 0 := by
        simp only [spinorVecAction, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          LinearMap.mulLeft_apply, map_add, map_mul, CliffordAlgebra.involute_ι,
          involute_contractLeft, neg_mul]
        abel
      have hinv2 : CliffordAlgebra.involute (CliffordAlgebra.involute x) = x :=
        CliffordAlgebra.involute_involute x
      simp only [mul_apply_eq_comp, spinorVecActionB, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.add_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
        Algebra.algebraMap_eq_smul_one, one_apply_eq_self, oddSplitQuadForm, QuadraticMap.coe_mk,
        map_add, map_smul, hinv2]
      rw [hsqD, smul_add, smul_smul]
      have h1 : p.2 • spinorVecAction p.1 (CliffordAlgebra.involute x) +
          p.2 • CliffordAlgebra.involute (spinorVecAction p.1 x) = 0 := by
        rw [← smul_add, hanti, smul_zero]
      calc p.1.2 p.1.1 • x + p.2 • CliffordAlgebra.involute (spinorVecAction p.1 x) +
            (p.2 • spinorVecAction p.1 (CliffordAlgebra.involute x) + (p.2 * p.2) • x)
          = (p.1.2 p.1.1 • x + (p.2 * p.2) • x) +
            (p.2 • spinorVecAction p.1 (CliffordAlgebra.involute x) +
              p.2 • CliffordAlgebra.involute (spinorVecAction p.1 x)) := by abel
        _ = p.1.2 p.1.1 • x + (p.2 * p.2) • x := by rw [h1, add_zero]⟩

end SpinorReps

/-! ### 6. Concrete Compiled Examples (`Spin(5)`, `D₂` Vacuum, `D₄` Chirality, `OGr(2,7)` Weight, `SO(3)`) -/

def Q5 : QuadraticForm ℚ (Fin 5 → ℚ) :=
  QuadraticMap.weightedSumSquares ℚ (fun _ : Fin 5 => (1 : ℚ))

def e5 (i : Fin 5) : Fin 5 → ℚ := Pi.single i 1

lemma Q5_e5 (i : Fin 5) : Q5 (e5 i) = 1 := by
  fin_cases i <;> simp [Q5, e5, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_five]

lemma Q5_polar_e5 (i j : Fin 5) (hij : i ≠ j) :
    QuadraticMap.polar Q5 (e5 i) (e5 j) = 0 := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | simp [Q5, e5, QuadraticMap.polar, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_five]

lemma Q5_nondeg : IsNondegenerateQuad Q5 := by
  intro v hv
  ext i
  have hi := hv (e5 i)
  have hpol : QuadraticMap.polar Q5 v (e5 i) = 2 * v i := by
    fin_cases i <;>
      simp [Q5, e5, QuadraticMap.polar, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_five] <;>
      ring
  change v i = 0; linarith

def g5 : CliffordAlgebra Q5 :=
  algebraMap ℚ _ (3/5 : ℚ) + (4/5 : ℚ) • (ι Q5 (e5 0) * ι Q5 (e5 1))

lemma ι_e5_sq (i : Fin 5) : ι Q5 (e5 i) * ι Q5 (e5 i) = 1 := by
  rw [CliffordAlgebra.ι_sq_scalar, Q5_e5, map_one]

lemma ι_e5_anticomm (i j : Fin 5) (hij : i ≠ j) :
    ι Q5 (e5 i) * ι Q5 (e5 j) = -(ι Q5 (e5 j) * ι Q5 (e5 i)) := by
  have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := Q5) (e5 i) (e5 j)
  rw [Q5_polar_e5 i j hij, map_zero] at h
  exact eq_neg_of_add_eq_zero_left h

lemma g5_reverse :
    CliffordAlgebra.reverse g5 =
      algebraMap ℚ _ (3/5 : ℚ) - (4/5 : ℚ) • (ι Q5 (e5 0) * ι Q5 (e5 1)) := by
  simp only [g5, map_add, map_smul, CliffordAlgebra.reverse.commutes,
    CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_ι]
  rw [ι_e5_anticomm 1 0 (by decide), smul_neg, sub_eq_add_neg]

theorem g5_spinor_norm : g5 * CliffordAlgebra.reverse g5 = 1 := by
  rw [g5_reverse, g5]
  have hsq : (ι Q5 (e5 0) * ι Q5 (e5 1)) * (ι Q5 (e5 0) * ι Q5 (e5 1)) = -1 := by
    calc (ι Q5 (e5 0) * ι Q5 (e5 1)) * (ι Q5 (e5 0) * ι Q5 (e5 1))
        = ι Q5 (e5 0) * (ι Q5 (e5 1) * ι Q5 (e5 0)) * ι Q5 (e5 1) := by noncomm_ring
      _ = ι Q5 (e5 0) * (-(ι Q5 (e5 0) * ι Q5 (e5 1))) * ι Q5 (e5 1) := by
            rw [ι_e5_anticomm 1 0 (by decide)]
      _ = -((ι Q5 (e5 0) * ι Q5 (e5 0)) * (ι Q5 (e5 1) * ι Q5 (e5 1))) := by noncomm_ring
      _ = -1 := by rw [ι_e5_sq 0, ι_e5_sq 1, mul_one]
  set u := ι Q5 (e5 0) * ι Q5 (e5 1)
  have hcomm : algebraMap ℚ (CliffordAlgebra Q5) (3/5) * u = u * algebraMap ℚ _ (3/5) :=
    Algebra.commutes _ _
  calc (algebraMap ℚ _ (3/5 : ℚ) + (4/5 : ℚ) • u) * (algebraMap ℚ _ (3/5 : ℚ) - (4/5 : ℚ) • u)
      = algebraMap ℚ _ ((3/5 : ℚ) * (3/5 : ℚ)) - ((4/5 : ℚ) * (4/5 : ℚ)) • (u * u) := by
          simp only [mul_sub, add_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
            smul_add, smul_smul, map_mul, hcomm]; abel
    _ = algebraMap ℚ _ (9/25 : ℚ) - (16/25 : ℚ) • (-1 : CliffordAlgebra Q5) := by rw [hsq]; norm_num
    _ = 1 := by rw [smul_neg, sub_neg_eq_add, Algebra.smul_def, mul_one, ← map_add]; norm_num

theorem spinorD2_vacuum_check :
    let e0 : Fin 2 → ℚ := Pi.single 0 1
    let f0 : Module.Dual ℚ (Fin 2 → ℚ) := LinearMap.proj 0
    spinorCliffordRep (ι hyperbolicQuadForm (0, f0) * ι hyperbolicQuadForm (e0, 0)) 1 = 1 ∧
    spinorCliffordRep (ι hyperbolicQuadForm (e0, 0) * ι hyperbolicQuadForm (0, f0)) 1 = 0 := by
  intro e0 f0
  constructor
  · simp [spinorCliffordRep, spinorVecAction, CliffordAlgebra.contractLeft_ι, e0, f0]
  · simp [spinorCliffordRep, spinorVecAction]

def spinorWeight_D4_plus : SpinWeight 4 where
  twice := ![1, 1, 1, 1]
  isHalf := true
  parity_ok i := by fin_cases i <;> decide

def spinorWeight_D4_minus : SpinWeight 4 where
  twice := ![1, 1, 1, -1]
  isHalf := true
  parity_ok i := by fin_cases i <;> decide

theorem spinorWeight_D4_flip :
    spinorWeight_D4_plus.flip true = spinorWeight_D4_minus := by
  ext i
  · fin_cases i <;> decide
  · rfl

def spinorWeight_OGr27 : LeviWeight 2 1 where
  outer := ![1, 1]
  inner :=
    { twice := ![1]
      isHalf := true
      parity_ok i := by fin_cases i; decide }
  outer_parity i := by fin_cases i <;> decide
  outer_antitone i j hij := by fin_cases i <;> fin_cases j <;> simp_all

theorem spinorWeight_OGr27_in_B_half :
    inKPBlockHalf 7 2 1 0 false false spinorWeight_OGr27 := by
  refine ⟨by decide, by decide, rfl, ?_, ?_, ?_⟩
  · constructor
    · intro i j _; fin_cases i; fin_cases j; simp [spinorWeight_OGr27]
    · intro i; fin_cases i; simp [spinorWeight_OGr27]
  · intro i; fin_cases i <;> simp [spinorWeight_OGr27]
  · intro i; fin_cases i; simp [spinorWeight_OGr27, kpTwiceAHalf]

/-- Concrete compiled affine group scheme `SO(ℚ³, I₃) : AffineGroupScheme ℚ` with genuine
`HopfAlgebra` and 3-dimensional vector representation! -/
def SO3_Scheme : AffineGroupScheme ℚ :=
  SOGroupScheme (1 : Matrix (Fin 3) (Fin 3) ℚ) Matrix.isSymm_one (by simp)

/-- Concrete compiled 3-dimensional vector representation of `SO(ℚ³, I₃)`. -/
def SO3_vectorRep : AlgebraicRep SO3_Scheme 3 :=
  soVectorRep (1 : Matrix (Fin 3) (Fin 3) ℚ) Matrix.isSymm_one (by simp)

end KPOrth.Spin

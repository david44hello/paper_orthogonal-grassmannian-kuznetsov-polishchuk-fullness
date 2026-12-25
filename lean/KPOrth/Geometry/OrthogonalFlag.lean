-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Localization.Away.Basic
public import KPOrth.Foundations.GluedVectorBundle
public import KPOrth.Geometry.OrthogonalGrassmannian

@[expose] public section

/-!
# Partial Orthogonal Flag Scheme `OFl(m, r; V)` (`m ≤ r`), Global Projections `p, q`,
# and Relative Tautological Quotient Bundle `𝒰_r / 𝒰_m`

Pure-Mathlib `v4.37.1` formalization of the partial orthogonal flag scheme `OFl(m, r; V)`
(the paper §2.2 & §5 correspondence diagrams):
```
          OFl(m, r; V)
           /        \
        p /          \ q
         v            v
    OGr(m, V)      OGr(r, V)
```
where `q` is the relative Grassmannian `Gr(m, 𝒰_r) → OGr(r, V)` and `p` forgets `W_r` to `W_m`.

## Main definitions and proved theorems

1. **Chart structure (`FlagIndex N m r`):**
   Pairs `(α, ι)` with `α : Fin m ↪o Fin r` and `ι : Fin r ↪o Fin N`.
   Over each standard affine chart `U_ι` of `OGr(r, V)`, the chart of `OFl(m, r; V)` is
   `Spec (MvPolynomial (RelVar α) (ChartRing Q ι))`, carrying the universal `r × N` isotropic
   matrix `M_ι` AND the universal `m × r` row-echelon matrix `R_α` (automatically giving an
   isotropic `m × N` matrix `M_small := R_α * M_ι` with `M_small|_{ι ∘ α} = I_m` and
   `M_small Q M_smallᵀ = 0`!).
2. **Global glued scheme `OFlScheme Q m r hTwo hSymm hNondeg : Scheme`:**
   Complete `Scheme.GlueData` (`OFlGlueData Q m r`) with overlap determinant
   `flagOverlapDet = det(M_ι|_κ) * det((R_α * M_ι|_κ)|_β)`, explicit transition morphisms
   `(M_κ, R_β) ↦ ((M_ι|_κ)⁻¹ M_ι, ((R_α M_ι|_κ)|_β)⁻¹ (R_α M_ι|_κ))`, and proved triple-overlap
   cocycle identity!
3. **Genuine global projection morphisms & relative quotient bundle:**
   - `OFl_to_OGr_large : OFlScheme Q m r ... ⟶ OGrScheme Q r ...` (`q : (W_m, W_r) ↦ W_r`),
   - `OFl_to_OGr_small : OFlScheme Q m r ... ⟶ OGrScheme Q m ...` (`p : (W_m, W_r) ↦ W_m`),
   - `OFl_toBase : OFlScheme Q m r ... ⟶ Spec k`,
   - Pullback bundles `p^*(𝒰_m)` and `q^*(𝒰_r)` on `OFlScheme`, global inclusion
     `flagSubbundleIncl : p^*(𝒰_m) ⟶ q^*(𝒰_r)`, and relative quotient bundle
     `flagRelQuotBundle := cokernel flagSubbundleIncl` (`𝒰_r / 𝒰_m`).
4. **Concrete compiled example `OFl12_7_Scheme` (`OFl(1, 2; ℚ⁷)`):**
   With genuine projections `OFl12_7_p : OFl(1,2;ℚ⁷) ⟶ OGr(1,ℚ⁷)` and
   `OFl12_7_q : OFl(1,2;ℚ⁷) ⟶ OGr(2,ℚ⁷)`, plus an explicit `ℚ`-point `OFl12_7_origin`
   proved to project via `q` to `OGr27_global_origin` (`OFl12_7_origin ≫ OFl12_7_q = OGr27_global_origin`)!
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix MvPolynomial
open KPOrth.OGr

namespace KPOrth.OFl

universe u

variable {k : Type u} [CommRing k] {N m r : ℕ}

/-! ### 1. Standard Affine Charts of `OFl(m, r; V)` -/

/-- Chart index for `OFl(m, r; V)`: a pair `(α, ι)` where `α : Fin m ↪o Fin r` selects the
`m`-subframe inside `W_r` and `ι : Fin r ↪o Fin N` selects the `r`-frame inside `V`. -/
structure FlagIndex (N m r : ℕ) where
  α : Fin m ↪o Fin r
  ι : Fin r ↪o Fin N

/-- The composed order embedding `ι ∘ α : Fin m ↪o Fin N` selecting the `m`-frame inside `V`. -/
def FlagIndex.smallEmb (c : FlagIndex N m r) : Fin m ↪o Fin N :=
  c.α.trans c.ι

/-- Relative Grassmannian variables on chart `α : Fin m ↪o Fin r`: pairs `(a, b)` with
`a : Fin m` and `b ∉ range α`. -/
abbrev RelVar (α : Fin m ↪o Fin r) := Fin m × { b : Fin r // b ∉ Set.range α }

/-- Coordinate ring of chart `c = (α, ι)` of `OFl(m, r; V)`:
`MvPolynomial (RelVar c.α) (ChartRing Q c.ι)` (an affine space `𝔸^{m(r-m)}` over `U_ι`). -/
abbrev FlagChartRing (Q : Matrix (Fin N) (Fin N) k) (c : FlagIndex N m r) :=
  MvPolynomial (RelVar c.α) (ChartRing Q c.ι)

/-- Canonical `k`-algebra structure on `FlagChartRing Q c`. -/
def flagChartRingAlgebra (Q : Matrix (Fin N) (Fin N) k) (c : FlagIndex N m r) :
    Algebra k (FlagChartRing Q c) :=
  ((MvPolynomial.C : ChartRing Q c.ι →+* FlagChartRing Q c).comp
    (algebraMap k (ChartRing Q c.ι))).toAlgebra

attribute [local instance] flagChartRingAlgebra

/-- Universal `m × r` row-echelon relative matrix `R_α` over `FlagChartRing Q c`. -/
def relMatrix (Q : Matrix (Fin N) (Fin N) k) (c : FlagIndex N m r) :
    Matrix (Fin m) (Fin r) (FlagChartRing Q c) :=
  open scoped Classical in
  Matrix.of fun a b =>
    if h : b ∈ Set.range c.α then
      if c.α a = b then 1 else 0
    else
      MvPolynomial.X (a, ⟨b, h⟩)

@[simp]
lemma relMatrix_apply_mem (Q : Matrix (Fin N) (Fin N) k) (c : FlagIndex N m r) (a b : Fin m) :
    relMatrix Q c a (c.α b) = if a = b then 1 else 0 := by
  classical
  simp only [relMatrix, Matrix.of_apply, Set.mem_range_self, ↓reduceDIte, c.α.injective.eq_iff]

@[simp]
lemma relMatrix_apply_not_mem (Q : Matrix (Fin N) (Fin N) k) (c : FlagIndex N m r)
    (a : Fin m) (b : Fin r) (hb : b ∉ Set.range c.α) :
    relMatrix Q c a b = MvPolynomial.X (a, ⟨b, hb⟩) := by
  classical
  simp only [relMatrix, Matrix.of_apply, hb, ↓reduceDIte]

@[simp]
lemma relMatrix_submatrix_self (Q : Matrix (Fin N) (Fin N) k) (c : FlagIndex N m r) :
    (relMatrix Q c).submatrix id c.α = 1 := by
  ext a b
  simp [Matrix.one_apply]

/-- Universal `r × N` matrix `M_ι` pulled back to `FlagChartRing Q c` via `MvPolynomial.C`. -/
def flagLargeMatrix (Q : Matrix (Fin N) (Fin N) k) (c : FlagIndex N m r) :
    Matrix (Fin r) (Fin N) (FlagChartRing Q c) :=
  (univMatrix Q c.ι).map MvPolynomial.C

/-- Universal `m × N` matrix `R_α · M_ι` of the smaller isotropic subspace `W_m ⊂ W_r`. -/
def flagSmallMatrix (Q : Matrix (Fin N) (Fin N) k) (c : FlagIndex N m r) :
    Matrix (Fin m) (Fin N) (FlagChartRing Q c) :=
  relMatrix Q c * flagLargeMatrix Q c

@[simp]
lemma flagLargeMatrix_submatrix_self (Q : Matrix (Fin N) (Fin N) k) (c : FlagIndex N m r) :
    (flagLargeMatrix Q c).submatrix id c.ι = 1 := by
  ext a b
  simp only [flagLargeMatrix, Matrix.submatrix_apply, id_eq, Matrix.map_apply]
  have hs := congrFun (congrFun (univMatrix_submatrix_self Q c.ι) a) b
  simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] at hs ⊢
  rw [hs]; split_ifs <;> simp

lemma flagSmallMatrix_submatrix_self (Q : Matrix (Fin N) (Fin N) k) (c : FlagIndex N m r) :
    (flagSmallMatrix Q c).submatrix id c.smallEmb = 1 := by
  ext a b
  have hsub : (flagSmallMatrix Q c).submatrix id c.smallEmb =
      relMatrix Q c * (flagLargeMatrix Q c).submatrix id c.smallEmb := by
    ext x y; simp [flagSmallMatrix, Matrix.mul_apply]
  have hL : (flagLargeMatrix Q c).submatrix id c.smallEmb =
      ((flagLargeMatrix Q c).submatrix id c.ι).submatrix id c.α := rfl
  rw [hsub, hL, flagLargeMatrix_submatrix_self]
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
  rw [Finset.sum_eq_single (c.α b)]
  · simp [Matrix.one_apply]
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma flagLargeMatrix_isotropic (Q : Matrix (Fin N) (Fin N) k) (c : FlagIndex N m r) :
    flagLargeMatrix Q c * Q.map (algebraMap k (FlagChartRing Q c)) *
      (flagLargeMatrix Q c)ᵀ = 0 := by
  have h0 := congrArg (Matrix.map · (MvPolynomial.C : ChartRing Q c.ι →+* FlagChartRing Q c))
    (univMatrix_isotropic Q c.ι)
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, Matrix.map_zero _ (map_zero _)] at h0
  exact h0

lemma flagSmallMatrix_isotropic (Q : Matrix (Fin N) (Fin N) k) (c : FlagIndex N m r) :
    flagSmallMatrix Q c * Q.map (algebraMap k (FlagChartRing Q c)) *
      (flagSmallMatrix Q c)ᵀ = 0 := by
  calc flagSmallMatrix Q c * Q.map (algebraMap k (FlagChartRing Q c)) * (flagSmallMatrix Q c)ᵀ
      = (relMatrix Q c * flagLargeMatrix Q c) * Q.map (algebraMap k (FlagChartRing Q c)) *
          (relMatrix Q c * flagLargeMatrix Q c)ᵀ := rfl
    _ = relMatrix Q c * (flagLargeMatrix Q c * Q.map (algebraMap k (FlagChartRing Q c)) *
          (flagLargeMatrix Q c)ᵀ) * (relMatrix Q c)ᵀ := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 0 := by rw [flagLargeMatrix_isotropic, Matrix.mul_zero, Matrix.zero_mul]

/-- Universal property of `FlagChartRing Q c`: any ring homomorphism `φ_base : ChartRing Q c.ι →+* R`
and `m × r` matrix `R_mat` over `R` with `R_mat|_α = I_m` induce a unique ring homomorphism
`FlagChartRing Q c →+* R` sending `M_ι ↦ φ_base(M_ι)` and `R_α ↦ R_mat`. -/
def liftFlagChartRing {R : Type*} [CommRing R]
    (Q : Matrix (Fin N) (Fin N) k) (c : FlagIndex N m r)
    (φ_base : ChartRing Q c.ι →+* R)
    (R_mat : Matrix (Fin m) (Fin r) R) :
    FlagChartRing Q c →+* R :=
  MvPolynomial.eval₂Hom φ_base (fun p : RelVar c.α => R_mat p.1 p.2.1)

lemma liftFlagChartRing_comp_C {R : Type*} [CommRing R]
    (Q : Matrix (Fin N) (Fin N) k) (c : FlagIndex N m r)
    (φ_base : ChartRing Q c.ι →+* R)
    (R_mat : Matrix (Fin m) (Fin r) R) :
    (liftFlagChartRing Q c φ_base R_mat).comp MvPolynomial.C = φ_base := by
  refine RingHom.ext fun x => MvPolynomial.eval₂Hom_C _ _ x

lemma liftFlagChartRing_map_relMatrix {R : Type*} [CommRing R]
    (Q : Matrix (Fin N) (Fin N) k) (c : FlagIndex N m r)
    (φ_base : ChartRing Q c.ι →+* R)
    (R_mat : Matrix (Fin m) (Fin r) R)
    (hI : R_mat.submatrix id c.α = 1) :
    (relMatrix Q c).map (liftFlagChartRing Q c φ_base R_mat) = R_mat := by
  ext a b
  by_cases hb : b ∈ Set.range c.α
  · obtain ⟨j, rfl⟩ := hb
    have h := congrFun (congrFun hI a) j
    simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] at h
    rw [Matrix.map_apply, relMatrix_apply_mem, h]
    split_ifs <;> simp
  · simp only [Matrix.map_apply, relMatrix_apply_not_mem Q c a b hb, liftFlagChartRing,
      MvPolynomial.eval₂Hom_X']

lemma liftFlagChartRing_map_flagLargeMatrix {R : Type*} [CommRing R]
    (Q : Matrix (Fin N) (Fin N) k) (c : FlagIndex N m r)
    (φ_base : ChartRing Q c.ι →+* R)
    (R_mat : Matrix (Fin m) (Fin r) R) :
    (flagLargeMatrix Q c).map (liftFlagChartRing Q c φ_base R_mat) =
      (univMatrix Q c.ι).map φ_base := by
  ext a b
  simp [flagLargeMatrix, liftFlagChartRing]

lemma flagChartRing_ringHom_ext {R : Type*} [CommRing R]
    {Q : Matrix (Fin N) (Fin N) k} {c : FlagIndex N m r}
    {f g : FlagChartRing Q c →+* R}
    (hC : f.comp MvPolynomial.C = g.comp MvPolynomial.C)
    (hR : (relMatrix Q c).map f = (relMatrix Q c).map g) : f = g := by
  apply MvPolynomial.ringHom_ext
  · intro x
    exact congrArg (fun φ : ChartRing Q c.ι →+* R => φ x) hC
  · intro p
    have h := congrFun (congrFun hR p.1) p.2.1
    simpa [relMatrix_apply_not_mem Q c p.1 p.2.1 p.2.2] using h

/-! ### 2. Overlap Localizations & Transition Morphisms for `OFl(m, r; V)` -/

/-- Large-frame overlap matrix `A_{c, d} = M_{c.ι}|_{d.ι}` over `FlagChartRing Q c`. -/
def flagLargeOverlap (Q : Matrix (Fin N) (Fin N) k) (c d : FlagIndex N m r) :
    Matrix (Fin r) (Fin r) (FlagChartRing Q c) :=
  (flagLargeMatrix Q c).submatrix id d.ι

/-- Small-frame overlap matrix `B_{c, d} = (R_{c.α} · M_{c.ι})|_{d.ι ∘ d.α}` over `FlagChartRing Q c`. -/
def flagSmallOverlap (Q : Matrix (Fin N) (Fin N) k) (c d : FlagIndex N m r) :
    Matrix (Fin m) (Fin m) (FlagChartRing Q c) :=
  (flagSmallMatrix Q c).submatrix id d.smallEmb

/-- Single overlap determinant `det(A_{c, d}) * det(B_{c, d})` cutting out `U_c ∩ U_d`. -/
abbrev flagOverlapDet (Q : Matrix (Fin N) (Fin N) k) (c d : FlagIndex N m r) :
    FlagChartRing Q c :=
  (flagLargeOverlap Q c d).det * (flagSmallOverlap Q c d).det

@[simp]
lemma flagLargeOverlap_self (Q : Matrix (Fin N) (Fin N) k) (c : FlagIndex N m r) :
    flagLargeOverlap Q c c = 1 :=
  flagLargeMatrix_submatrix_self Q c

@[simp]
lemma flagSmallOverlap_self (Q : Matrix (Fin N) (Fin N) k) (c : FlagIndex N m r) :
    flagSmallOverlap Q c c = 1 :=
  flagSmallMatrix_submatrix_self Q c

@[simp]
lemma flagOverlapDet_self (Q : Matrix (Fin N) (Fin N) k) (c : FlagIndex N m r) :
    flagOverlapDet Q c c = 1 := by
  simp [flagOverlapDet]

/-- Overlap localization ring `Localization.Away (flagOverlapDet Q c d)`. -/
abbrev FlagOverlapRing (Q : Matrix (Fin N) (Fin N) k) (c d : FlagIndex N m r) :=
  Localization.Away (flagOverlapDet Q c d)

lemma det_map_comp {s : ℕ} {R₁ R₂ R₃ : Type*} [CommRing R₁] [CommRing R₂] [CommRing R₃]
    (M : Matrix (Fin s) (Fin s) R₁) (g : R₁ →+* R₂) (f : R₂ →+* R₃) :
    (M.map (f.comp g)).det = f (M.map g).det := by
  have h : M.map (f.comp g) = (M.map g).map f := by ext a b; rfl
  rw [h]
  exact (RingHom.map_det f (M.map g)).symm

lemma isUnit_away_mul_left {R : Type*} [CommRing R] (a b : R) :
    IsUnit (algebraMap R (Localization.Away (a * b)) a) := by
  have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (a * b)) (a * b)
  rw [map_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

lemma isUnit_away_mul_right {R : Type*} [CommRing R] (a b : R) :
    IsUnit (algebraMap R (Localization.Away (a * b)) b) := by
  have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (a * b)) (a * b)
  rw [map_mul] at hu
  exact isUnit_of_mul_isUnit_right hu

lemma isUnit_map_det_away_left {R : Type*} [CommRing R] {s₁ s₂ : ℕ}
    (A : Matrix (Fin s₁) (Fin s₁) R) (B : Matrix (Fin s₂) (Fin s₂) R) :
    IsUnit (A.map (algebraMap R (Localization.Away (A.det * B.det)))).det := by
  have hd : (A.map (algebraMap R (Localization.Away (A.det * B.det)))).det =
      algebraMap R (Localization.Away (A.det * B.det)) A.det :=
    (RingHom.map_det _ _).symm
  rw [hd]
  exact isUnit_away_mul_left A.det B.det

lemma isUnit_map_det_away_right {R : Type*} [CommRing R] {s₁ s₂ : ℕ}
    (A : Matrix (Fin s₁) (Fin s₁) R) (B : Matrix (Fin s₂) (Fin s₂) R) :
    IsUnit (B.map (algebraMap R (Localization.Away (A.det * B.det)))).det := by
  have hd : (B.map (algebraMap R (Localization.Away (A.det * B.det)))).det =
      algebraMap R (Localization.Away (A.det * B.det)) B.det :=
    (RingHom.map_det _ _).symm
  rw [hd]
  exact isUnit_away_mul_right A.det B.det

lemma isUnit_flagLargeOverlap_loc (Q : Matrix (Fin N) (Fin N) k) (c d : FlagIndex N m r) :
    IsUnit ((flagLargeOverlap Q c d).map
      (algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c d))).det :=
  isUnit_map_det_away_left (flagLargeOverlap Q c d) (flagSmallOverlap Q c d)

lemma isUnit_flagSmallOverlap_loc (Q : Matrix (Fin N) (Fin N) k) (c d : FlagIndex N m r) :
    IsUnit ((flagSmallOverlap Q c d).map
      (algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c d))).det :=
  isUnit_map_det_away_right (flagLargeOverlap Q c d) (flagSmallOverlap Q c d)

/-- Canonical localization map `OverlapRing Q c.ι d.ι →+* FlagOverlapRing Q c d`. -/
def baseOverlapToFlagOverlap (Q : Matrix (Fin N) (Fin N) k) (c d : FlagIndex N m r) :
    OverlapRing Q c.ι d.ι →+* FlagOverlapRing Q c d :=
  IsLocalization.Away.lift (x := overlapDet Q c.ι d.ι) (S := OverlapRing Q c.ι d.ι)
    (g := (algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c d)).comp MvPolynomial.C)
    (by
      have h := isUnit_flagLargeOverlap_loc Q c d
      have hd : (algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c d)).comp MvPolynomial.C
          (overlapDet Q c.ι d.ι) =
          ((flagLargeOverlap Q c d).map
            (algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c d))).det := by
        simp only [overlapDet, RingHom.map_det]
        rfl
      rw [hd]; exact h)

lemma baseOverlapToFlagOverlap_algebraMap (Q : Matrix (Fin N) (Fin N) k) (c d : FlagIndex N m r)
    (x : ChartRing Q c.ι) :
    baseOverlapToFlagOverlap Q c d (algebraMap (ChartRing Q c.ι) (OverlapRing Q c.ι d.ι) x) =
      algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c d) (MvPolynomial.C x) :=
  IsLocalization.Away.lift_eq (x := overlapDet Q c.ι d.ι) (S := OverlapRing Q c.ι d.ι) _ x

/-- Transformed relative matrix `B_{c, d}⁻¹ * (R_{c.α} * A_{c, d})` over `FlagOverlapRing Q c d`. -/
def flagTransformedRel (Q : Matrix (Fin N) (Fin N) k) (c d : FlagIndex N m r) :
    Matrix (Fin m) (Fin r) (FlagOverlapRing Q c d) :=
  let f := algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c d)
  ((flagSmallOverlap Q c d).map f)⁻¹ *
    ((relMatrix Q c).map f * (flagLargeOverlap Q c d).map f)

lemma flagTransformedRel_submatrix (Q : Matrix (Fin N) (Fin N) k) (c d : FlagIndex N m r) :
    (flagTransformedRel Q c d).submatrix id d.α = 1 := by
  let f := algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c d)
  have hRA : ((relMatrix Q c).map f * (flagLargeOverlap Q c d).map f).submatrix id d.α =
      (flagSmallOverlap Q c d).map f := by
    ext a b
    change ∑ x : Fin r, f (relMatrix Q c a x) * f (flagLargeMatrix Q c x (d.ι (d.α b))) =
      f (∑ x : Fin r, relMatrix Q c a x * flagLargeMatrix Q c x (d.ι (d.α b)))
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _ => (map_mul f _ _).symm
  have hsub : (flagTransformedRel Q c d).submatrix id d.α =
      ((flagSmallOverlap Q c d).map f)⁻¹ *
        ((relMatrix Q c).map f * (flagLargeOverlap Q c d).map f).submatrix id d.α := by
    ext a b; rfl
  rw [hsub, hRA, Matrix.nonsing_inv_mul _ (isUnit_flagSmallOverlap_loc Q c d)]

/-- Transition ring homomorphism `FlagChartRing Q d →+* FlagOverlapRing Q c d`. -/
def flagChartToOverlap (Q : Matrix (Fin N) (Fin N) k) (c d : FlagIndex N m r) :
    FlagChartRing Q d →+* FlagOverlapRing Q c d :=
  liftFlagChartRing Q d
    ((baseOverlapToFlagOverlap Q c d).comp (chartToOverlap Q c.ι d.ι).toRingHom)
    (flagTransformedRel Q c d)

lemma flagChartToOverlap_map_large (Q : Matrix (Fin N) (Fin N) k) (c d : FlagIndex N m r) :
    (flagLargeMatrix Q d).map (flagChartToOverlap Q c d) =
      ((flagLargeOverlap Q c d).map (algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c d)))⁻¹ *
        (flagLargeMatrix Q c).map (algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c d)) := by
  let f := algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c d)
  rw [flagChartToOverlap, liftFlagChartRing_map_flagLargeMatrix]
  have hM := liftChartRing_map_univMatrix Q d.ι (transformedMatrix Q c.ι d.ι)
    (transformedMatrix_submatrix Q c.ι d.ι) (transformedMatrix_isotropic Q c.ι d.ι)
  have h1 : (univMatrix Q d.ι).map ((baseOverlapToFlagOverlap Q c d).comp (chartToOverlap Q c.ι d.ι).toRingHom) =
      (transformedMatrix Q c.ι d.ι).map (baseOverlapToFlagOverlap Q c d) := by
    ext a b
    have h := congrFun (congrFun hM a) b
    simpa [Matrix.map_apply, chartToOverlap] using congrArg (baseOverlapToFlagOverlap Q c d) h
  rw [h1, transformedMatrix, Matrix.map_mul,
    ringHom_map_nonsing_inv (baseOverlapToFlagOverlap Q c d) _ (isUnit_det_overlapMatrix_loc Q c.ι d.ι)]
  have hcomp : ∀ x : ChartRing Q c.ι,
      baseOverlapToFlagOverlap Q c d (algebraMap (ChartRing Q c.ι) (OverlapRing Q c.ι d.ι) x) =
        f (MvPolynomial.C x) := fun x =>
    IsLocalization.Away.lift_eq (x := overlapDet Q c.ι d.ι) (S := OverlapRing Q c.ι d.ι) _ x
  congr 1
  · congr 1; ext a b; exact hcomp _
  · ext a b; exact hcomp _

lemma flagChartToOverlap_map_small (Q : Matrix (Fin N) (Fin N) k) (c d : FlagIndex N m r) :
    (flagSmallMatrix Q d).map (flagChartToOverlap Q c d) =
      ((flagSmallOverlap Q c d).map (algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c d)))⁻¹ *
        (flagSmallMatrix Q c).map (algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c d)) := by
  let f := algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c d)
  rw [flagSmallMatrix, Matrix.map_mul, flagChartToOverlap,
    liftFlagChartRing_map_relMatrix _ _ _ _ (flagTransformedRel_submatrix Q c d),
    ← flagChartToOverlap, flagChartToOverlap_map_large, flagTransformedRel]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc ((flagLargeOverlap Q c d).map f),
    Matrix.mul_nonsing_inv _ (isUnit_flagLargeOverlap_loc Q c d), Matrix.one_mul, ← Matrix.map_mul]
  rfl

lemma flagChartToOverlap_det_isUnit (Q : Matrix (Fin N) (Fin N) k) (c d : FlagIndex N m r) :
    IsUnit (flagChartToOverlap Q c d (flagOverlapDet Q d c)) := by
  let f := algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c d)
  change IsUnit (flagChartToOverlap Q c d ((flagLargeOverlap Q d c).det * (flagSmallOverlap Q d c).det))
  rw [map_mul]
  apply IsUnit.mul
  · have hsub : (flagLargeOverlap Q d c).map (flagChartToOverlap Q c d) =
        ((flagLargeOverlap Q c d).map f)⁻¹ := by
      ext a b
      have h := congrFun (congrFun (flagChartToOverlap_map_large Q c d) a) (c.ι b)
      have hself : ((flagLargeMatrix Q c).map f).submatrix id c.ι = 1 := by
        ext x y
        have hs := congrFun (congrFun (flagLargeMatrix_submatrix_self Q c) x) y
        simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] at hs ⊢
        rw [Matrix.map_apply, hs]; split_ifs <;> simp
      calc ((flagLargeOverlap Q d c).map (flagChartToOverlap Q c d)) a b
          = (((flagLargeOverlap Q c d).map f)⁻¹ * (flagLargeMatrix Q c).map f) a (c.ι b) := h
        _ = (((flagLargeOverlap Q c d).map f)⁻¹ * ((flagLargeMatrix Q c).map f).submatrix id c.ι) a b := by
              simp [Matrix.mul_apply]
        _ = ((flagLargeOverlap Q c d).map f)⁻¹ a b := by rw [hself, Matrix.mul_one]
    have hdet : flagChartToOverlap Q c d (flagLargeOverlap Q d c).det =
        ((flagLargeOverlap Q d c).map (flagChartToOverlap Q c d)).det :=
      RingHom.map_det (flagChartToOverlap Q c d) (flagLargeOverlap Q d c)
    rw [hdet, hsub, Matrix.det_nonsing_inv]
    exact (isUnit_flagLargeOverlap_loc Q c d).ringInverse
  · have hsub : (flagSmallOverlap Q d c).map (flagChartToOverlap Q c d) =
        ((flagSmallOverlap Q c d).map f)⁻¹ := by
      ext a b
      have h := congrFun (congrFun (flagChartToOverlap_map_small Q c d) a) (c.smallEmb b)
      have hself : ((flagSmallMatrix Q c).map f).submatrix id c.smallEmb = 1 := by
        ext x y
        have hs := congrFun (congrFun (flagSmallMatrix_submatrix_self Q c) x) y
        simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] at hs ⊢
        rw [Matrix.map_apply, hs]; split_ifs <;> simp
      calc ((flagSmallOverlap Q d c).map (flagChartToOverlap Q c d)) a b
          = (((flagSmallOverlap Q c d).map f)⁻¹ * (flagSmallMatrix Q c).map f) a (c.smallEmb b) := h
        _ = (((flagSmallOverlap Q c d).map f)⁻¹ * ((flagSmallMatrix Q c).map f).submatrix id c.smallEmb) a b := by
              simp [Matrix.mul_apply]
        _ = ((flagSmallOverlap Q c d).map f)⁻¹ a b := by rw [hself, Matrix.mul_one]
    have hdet : flagChartToOverlap Q c d (flagSmallOverlap Q d c).det =
        ((flagSmallOverlap Q d c).map (flagChartToOverlap Q c d)).det :=
      RingHom.map_det (flagChartToOverlap Q c d) (flagSmallOverlap Q d c)
    rw [hdet, hsub, Matrix.det_nonsing_inv]
    exact (isUnit_flagSmallOverlap_loc Q c d).ringInverse

/-- Transition ring homomorphism `FlagOverlapRing Q d c →+* FlagOverlapRing Q c d`. -/
def flagOverlapTransition (Q : Matrix (Fin N) (Fin N) k) (c d : FlagIndex N m r) :
    FlagOverlapRing Q d c →+* FlagOverlapRing Q c d :=
  IsLocalization.Away.lift (x := flagOverlapDet Q d c) (S := FlagOverlapRing Q d c)
    (g := flagChartToOverlap Q c d) (flagChartToOverlap_det_isUnit Q c d)

lemma flagOverlapTransition_comp_algebraMap (Q : Matrix (Fin N) (Fin N) k) (c d : FlagIndex N m r) :
    (flagOverlapTransition Q c d).comp (algebraMap (FlagChartRing Q d) (FlagOverlapRing Q d c)) =
      flagChartToOverlap Q c d := by
  refine RingHom.ext fun x => ?_
  exact IsLocalization.Away.lift_eq (x := flagOverlapDet Q d c) (S := FlagOverlapRing Q d c)
    (flagChartToOverlap_det_isUnit Q c d) x

lemma flagOverlapTransition_self (Q : Matrix (Fin N) (Fin N) k) (c : FlagIndex N m r) :
    flagOverlapTransition Q c c = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (flagOverlapDet Q c c))
  rw [flagOverlapTransition_comp_algebraMap, RingHom.id_comp]
  apply flagChartRing_ringHom_ext
  · rw [flagChartToOverlap, liftFlagChartRing_comp_C]
    have hM := flagChartToOverlap_map_large Q c c
    rw [flagChartToOverlap, liftFlagChartRing_map_flagLargeMatrix] at hM
    have hinv1 : (1 : Matrix (Fin r) (Fin r) (FlagOverlapRing Q c c))⁻¹ = 1 := by
      rw [← Matrix.mul_one (1 : Matrix (Fin r) (Fin r) (FlagOverlapRing Q c c))⁻¹,
        Matrix.nonsing_inv_mul _ (by simp)]
    rw [flagLargeOverlap_self, Matrix.map_one _ (map_zero _) (map_one _), hinv1,
      Matrix.one_mul] at hM
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro a
      change baseOverlapToFlagOverlap Q c c (chartToOverlap Q c.ι c.ι (algebraMap k _ a)) =
        algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c c) (MvPolynomial.C (algebraMap k _ a))
      rw [AlgHom.commutes]
      exact IsLocalization.Away.lift_eq (x := overlapDet Q c.ι c.ι) (S := OverlapRing Q c.ι c.ι) _ _
    · intro p
      have hp := congrFun (congrFun hM p.1) p.2.1
      simpa [flagLargeMatrix, univMatrix, chartMatrix_apply_not_mem _ _ _ p.2.2] using hp
  · rw [flagChartToOverlap, liftFlagChartRing_map_relMatrix _ _ _ _ (flagTransformedRel_submatrix Q c c)]
    simp [flagTransformedRel, flagSmallOverlap_self, flagLargeOverlap_self, Matrix.map_one]

/-! ### 3. Affine Charts, Overlap Morphisms, and Global Glued Scheme `OFlScheme` -/

abbrev flagChartScheme (Q : Matrix (Fin N) (Fin N) k) (c : FlagIndex N m r) : Scheme.{u} :=
  Spec (.of (FlagChartRing Q c))

abbrev flagOverlapScheme (Q : Matrix (Fin N) (Fin N) k) (c d : FlagIndex N m r) : Scheme.{u} :=
  Spec (.of (FlagOverlapRing Q c d))

def flagOverlapInclusion (Q : Matrix (Fin N) (Fin N) k) (c d : FlagIndex N m r) :
    flagOverlapScheme Q c d ⟶ flagChartScheme Q c :=
  Spec.map (CommRingCat.ofHom (algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c d)))

instance flagOverlapInclusion_isOpenImmersion (Q : Matrix (Fin N) (Fin N) k)
    (c d : FlagIndex N m r) : IsOpenImmersion (flagOverlapInclusion Q c d) := by
  unfold flagOverlapInclusion flagOverlapScheme flagChartScheme
  let U : (Spec (.of (FlagChartRing Q c))).Opens := PrimeSpectrum.basicOpen (flagOverlapDet Q c d)
  let e := AlgebraicGeometry.basicOpenIsoSpecAway (R := .of (FlagChartRing Q c)) (flagOverlapDet Q c d)
  have h : Spec.map (CommRingCat.ofHom (algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c d))) =
      e.inv ≫ U.ι := by
    rw [Iso.eq_inv_comp]
    exact AlgebraicGeometry.basicOpenIsoSpecAway_hom_SpecMap (R := .of (FlagChartRing Q c)) (flagOverlapDet Q c d)
  rw [h]; infer_instance

instance flagOverlapInclusion_self_isIso (Q : Matrix (Fin N) (Fin N) k) (c : FlagIndex N m r) :
    IsIso (flagOverlapInclusion Q c c) := by
  have heq : flagOverlapDet Q c c = 1 := flagOverlapDet_self Q c
  have : IsLocalization.Away (1 : FlagChartRing Q c) (FlagOverlapRing Q c c) := by
    rw [← heq]; infer_instance
  let eRing : FlagChartRing Q c ≃+* FlagOverlapRing Q c c :=
    (IsLocalization.atUnits (FlagChartRing Q c) (Submonoid.powers (1 : FlagChartRing Q c))
      (S := FlagOverlapRing Q c c) (by rintro _ ⟨n, rfl⟩; simp)).toRingEquiv
  let eCat : CommRingCat.of (FlagChartRing Q c) ≅ CommRingCat.of (FlagOverlapRing Q c c) :=
    eRing.toCommRingCatIso
  have hhom : CommRingCat.ofHom (algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c c)) = eCat.hom := rfl
  unfold flagOverlapInclusion flagOverlapScheme flagChartScheme
  rw [hhom]; exact Functor.map_isIso Scheme.Spec eCat.hom.op

def flagOverlapTransitionMor (Q : Matrix (Fin N) (Fin N) k) (c d : FlagIndex N m r) :
    flagOverlapScheme Q c d ⟶ flagOverlapScheme Q d c :=
  Spec.map (CommRingCat.ofHom (flagOverlapTransition Q c d))

lemma flagOverlapTransitionMor_self (Q : Matrix (Fin N) (Fin N) k) (c : FlagIndex N m r) :
    flagOverlapTransitionMor Q c c = 𝟙 _ := by
  unfold flagOverlapTransitionMor flagOverlapScheme
  simp [flagOverlapTransition_self]

def flagChartGlobalHom {S : Scheme.{u}} {Q : Matrix (Fin N) (Fin N) k} {c : FlagIndex N m r}
    (g : S ⟶ flagChartScheme Q c) : FlagChartRing Q c →+* Γ(S, ⊤) :=
  ((Scheme.ΓSpecIso (.of (FlagChartRing Q c))).inv ≫ g.appTop).hom

def flagOverlapGlobalHom {S : Scheme.{u}} {Q : Matrix (Fin N) (Fin N) k} {c d : FlagIndex N m r}
    (g : S ⟶ flagOverlapScheme Q c d) : FlagOverlapRing Q c d →+* Γ(S, ⊤) :=
  ((Scheme.ΓSpecIso (.of (FlagOverlapRing Q c d))).inv ≫ g.appTop).hom

lemma flagChartGlobalHom_of_overlap {S : Scheme.{u}} {Q : Matrix (Fin N) (Fin N) k}
    {c d : FlagIndex N m r} (g : S ⟶ flagOverlapScheme Q c d) :
    flagChartGlobalHom (g ≫ flagOverlapInclusion Q c d) =
      (flagOverlapGlobalHom g).comp (algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c d)) := by
  refine RingHom.ext fun x => ?_
  have hnat := Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (R := CommRingCat.of (FlagChartRing Q c))
      (S := CommRingCat.of (FlagOverlapRing Q c d))
      (algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c d)))
  have hcomp : (Scheme.ΓSpecIso (.of (FlagChartRing Q c))).inv ≫ (g ≫ flagOverlapInclusion Q c d).appTop =
      CommRingCat.ofHom (R := CommRingCat.of (FlagChartRing Q c))
        (S := CommRingCat.of (FlagOverlapRing Q c d))
        (algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c d)) ≫
        (Scheme.ΓSpecIso (.of (FlagOverlapRing Q c d))).inv ≫ g.appTop := by
    rw [Scheme.Hom.comp_appTop, ← Category.assoc]
    simpa only [flagOverlapInclusion, Category.assoc] using congrArg (· ≫ g.appTop) hnat.symm
  exact congrArg (fun f : CommRingCat.of (FlagChartRing Q c) ⟶ Γ(S, ⊤) => f.hom x) hcomp

lemma flagOverlapGlobalHom_comp_transition {S : Scheme.{u}} {Q : Matrix (Fin N) (Fin N) k}
    {c d : FlagIndex N m r} (g : S ⟶ flagOverlapScheme Q c d) :
    flagOverlapGlobalHom (g ≫ flagOverlapTransitionMor Q c d) =
      (flagOverlapGlobalHom g).comp (flagOverlapTransition Q c d) := by
  refine RingHom.ext fun x => ?_
  have hnat := Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (flagOverlapTransition Q c d))
  have hcomp : (Scheme.ΓSpecIso (.of (FlagOverlapRing Q d c))).inv ≫
        (g ≫ flagOverlapTransitionMor Q c d).appTop =
      CommRingCat.ofHom (flagOverlapTransition Q c d) ≫
        (Scheme.ΓSpecIso (.of (FlagOverlapRing Q c d))).inv ≫ g.appTop := by
    rw [Scheme.Hom.comp_appTop, ← Category.assoc]
    simpa only [flagOverlapTransitionMor, Category.assoc] using congrArg (· ≫ g.appTop) hnat.symm
  exact congrArg (fun f : CommRingCat.of (FlagOverlapRing Q d c) ⟶ Γ(S, ⊤) => f.hom x) hcomp

lemma flagChartGlobalHom_comp_transition_incl {S : Scheme.{u}} {Q : Matrix (Fin N) (Fin N) k}
    {c d : FlagIndex N m r} (g : S ⟶ flagOverlapScheme Q c d) :
    flagChartGlobalHom (g ≫ flagOverlapTransitionMor Q c d ≫ flagOverlapInclusion Q d c) =
      (flagOverlapGlobalHom g).comp (flagChartToOverlap Q c d) := by
  rw [← Category.assoc, flagChartGlobalHom_of_overlap, flagOverlapGlobalHom_comp_transition,
    RingHom.comp_assoc, flagOverlapTransition_comp_algebraMap]

lemma flagChartGlobalHom_injective {S : Scheme.{u}} {Q : Matrix (Fin N) (Fin N) k}
    {c : FlagIndex N m r} {g₁ g₂ : S ⟶ flagChartScheme Q c}
    (h : flagChartGlobalHom g₁ = flagChartGlobalHom g₂) : g₁ = g₂ := by
  apply (ΓSpec.adjunction.homEquiv S (.op (.of (FlagChartRing Q c)))).symm.injective
  apply Opposite.unop_injective
  apply CommRingCat.hom_ext
  exact h

lemma flagChartGlobalHom_transition_matrices {S : Scheme.{u}} {Q : Matrix (Fin N) (Fin N) k}
    {c d : FlagIndex N m r} (g : S ⟶ flagOverlapScheme Q c d) :
    (flagLargeMatrix Q d).map
        (flagChartGlobalHom (g ≫ flagOverlapTransitionMor Q c d ≫ flagOverlapInclusion Q d c)) =
      ((flagLargeOverlap Q c d).map (flagChartGlobalHom (g ≫ flagOverlapInclusion Q c d)))⁻¹ *
        (flagLargeMatrix Q c).map (flagChartGlobalHom (g ≫ flagOverlapInclusion Q c d)) ∧
    (flagSmallMatrix Q d).map
        (flagChartGlobalHom (g ≫ flagOverlapTransitionMor Q c d ≫ flagOverlapInclusion Q d c)) =
      ((flagSmallOverlap Q c d).map (flagChartGlobalHom (g ≫ flagOverlapInclusion Q c d)))⁻¹ *
        (flagSmallMatrix Q c).map (flagChartGlobalHom (g ≫ flagOverlapInclusion Q c d)) := by
  rw [flagChartGlobalHom_comp_transition_incl, flagChartGlobalHom_of_overlap]
  constructor
  · have hL := congrArg (Matrix.map · (flagOverlapGlobalHom g)) (flagChartToOverlap_map_large Q c d)
    rw [Matrix.map_mul, ringHom_map_nonsing_inv _ _ (isUnit_flagLargeOverlap_loc Q c d)] at hL
    simpa [Matrix.map_map] using hL
  · have hS := congrArg (Matrix.map · (flagOverlapGlobalHom g)) (flagChartToOverlap_map_small Q c d)
    rw [Matrix.map_mul, ringHom_map_nonsing_inv _ _ (isUnit_flagSmallOverlap_loc Q c d)] at hS
    simpa [Matrix.map_map] using hS

lemma isUnit_triple_flagOverlapDet (Q : Matrix (Fin N) (Fin N) k) (c d e : FlagIndex N m r) :
    IsUnit (flagChartGlobalHom
      (pullback.fst (flagOverlapInclusion Q c d) (flagOverlapInclusion Q c e) ≫
        flagOverlapTransitionMor Q c d ≫ flagOverlapInclusion Q d c)
      (flagOverlapDet Q d e)) := by
  set p₁ := pullback.fst (flagOverlapInclusion Q c d) (flagOverlapInclusion Q c e)
  set p₂ := pullback.snd (flagOverlapInclusion Q c d) (flagOverlapInclusion Q c e)
  set φ_c := flagChartGlobalHom (p₁ ≫ flagOverlapInclusion Q c d)
  set φ_d := flagChartGlobalHom (p₁ ≫ flagOverlapTransitionMor Q c d ≫ flagOverlapInclusion Q d c)
  have hφ_c_eq : φ_c = (flagOverlapGlobalHom p₂).comp (algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c e)) := by
    have hcond : p₁ ≫ flagOverlapInclusion Q c d = p₂ ≫ flagOverlapInclusion Q c e := pullback.condition
    rw [show φ_c = flagChartGlobalHom (p₂ ≫ flagOverlapInclusion Q c e) from congrArg flagChartGlobalHom hcond]
    exact flagChartGlobalHom_of_overlap p₂
  have ⟨hL, hS⟩ := flagChartGlobalHom_transition_matrices p₁
  have huL_cd : IsUnit ((flagLargeOverlap Q c d).map φ_c).det := by
    have hd : ((flagLargeOverlap Q c d).map φ_c).det =
        flagOverlapGlobalHom p₁ ((flagLargeOverlap Q c d).map
          (algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c d))).det := by
      rw [show φ_c = (flagOverlapGlobalHom p₁).comp (algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c d))
        from flagChartGlobalHom_of_overlap p₁]
      exact det_map_comp (flagLargeOverlap Q c d) _ _
    rw [hd]; exact (isUnit_flagLargeOverlap_loc Q c d).map _
  have huS_cd : IsUnit ((flagSmallOverlap Q c d).map φ_c).det := by
    have hd : ((flagSmallOverlap Q c d).map φ_c).det =
        flagOverlapGlobalHom p₁ ((flagSmallOverlap Q c d).map
          (algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c d))).det := by
      rw [show φ_c = (flagOverlapGlobalHom p₁).comp (algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c d))
        from flagChartGlobalHom_of_overlap p₁]
      exact det_map_comp (flagSmallOverlap Q c d) _ _
    rw [hd]; exact (isUnit_flagSmallOverlap_loc Q c d).map _
  have huL_ce : IsUnit ((flagLargeOverlap Q c e).map φ_c).det := by
    have hd : ((flagLargeOverlap Q c e).map φ_c).det =
        flagOverlapGlobalHom p₂ ((flagLargeOverlap Q c e).map
          (algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c e))).det := by
      rw [hφ_c_eq]
      exact det_map_comp (flagLargeOverlap Q c e) _ _
    rw [hd]; exact (isUnit_flagLargeOverlap_loc Q c e).map _
  have huS_ce : IsUnit ((flagSmallOverlap Q c e).map φ_c).det := by
    have hd : ((flagSmallOverlap Q c e).map φ_c).det =
        flagOverlapGlobalHom p₂ ((flagSmallOverlap Q c e).map
          (algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c e))).det := by
      rw [hφ_c_eq]
      exact det_map_comp (flagSmallOverlap Q c e) _ _
    rw [hd]; exact (isUnit_flagSmallOverlap_loc Q c e).map _
  change IsUnit (φ_d ((flagLargeOverlap Q d e).det * (flagSmallOverlap Q d e).det))
  rw [map_mul]
  apply IsUnit.mul
  · have hdet : φ_d (flagLargeOverlap Q d e).det = ((flagLargeOverlap Q d e).map φ_d).det :=
      RingHom.map_det φ_d (flagLargeOverlap Q d e)
    rw [hdet]
    have hsub : (flagLargeOverlap Q d e).map φ_d =
        ((flagLargeOverlap Q c d).map φ_c)⁻¹ * (flagLargeOverlap Q c e).map φ_c := by
      ext a b
      have h := congrFun (congrFun hL a) (e.ι b)
      simpa [flagLargeOverlap, Matrix.mul_apply] using h
    rw [hsub, Matrix.det_mul, Matrix.det_nonsing_inv]
    exact huL_cd.ringInverse.mul huL_ce
  · have hdet : φ_d (flagSmallOverlap Q d e).det = ((flagSmallOverlap Q d e).map φ_d).det :=
      RingHom.map_det φ_d (flagSmallOverlap Q d e)
    rw [hdet]
    have hsub : (flagSmallOverlap Q d e).map φ_d =
        ((flagSmallOverlap Q c d).map φ_c)⁻¹ * (flagSmallOverlap Q c e).map φ_c := by
      ext a b
      have h := congrFun (congrFun hS a) (e.smallEmb b)
      simpa [flagSmallOverlap, Matrix.mul_apply] using h
    rw [hsub, Matrix.det_mul, Matrix.det_nonsing_inv]
    exact huS_cd.ringInverse.mul huS_ce

def flagOverlapTripleMor (Q : Matrix (Fin N) (Fin N) k) (c d e : FlagIndex N m r) :
    pullback (flagOverlapInclusion Q c d) (flagOverlapInclusion Q c e) ⟶
      pullback (flagOverlapInclusion Q d e) (flagOverlapInclusion Q d c) :=
  let P := pullback (flagOverlapInclusion Q c d) (flagOverlapInclusion Q c e)
  let p₁ := pullback.fst (flagOverlapInclusion Q c d) (flagOverlapInclusion Q c e)
  let φ_d := flagChartGlobalHom (p₁ ≫ flagOverlapTransitionMor Q c d ≫ flagOverlapInclusion Q d c)
  let ψ_de : FlagOverlapRing Q d e →+* Γ(P, ⊤) :=
    IsLocalization.Away.lift (x := flagOverlapDet Q d e) (S := FlagOverlapRing Q d e)
      (g := φ_d) (isUnit_triple_flagOverlapDet Q c d e)
  let q₁ : P ⟶ flagOverlapScheme Q d e :=
    ΓSpec.adjunction.homEquiv P (.op (.of (FlagOverlapRing Q d e))) (CommRingCat.ofHom ψ_de).op
  pullback.lift q₁ (p₁ ≫ flagOverlapTransitionMor Q c d) (by
    apply flagChartGlobalHom_injective
    rw [flagChartGlobalHom_of_overlap]
    have hq₁ : flagOverlapGlobalHom q₁ = ψ_de := by
      refine RingHom.ext fun x => ?_
      have h := ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (X := P) (CommRingCat.ofHom ψ_de)
      exact congrArg (fun f : CommRingCat.of (FlagOverlapRing Q d e) ⟶ Γ(P, ⊤) => f.hom x) h
    rw [hq₁]
    refine RingHom.ext fun x => ?_
    exact IsLocalization.Away.lift_eq (x := flagOverlapDet Q d e) (S := FlagOverlapRing Q d e)
      (isUnit_triple_flagOverlapDet Q c d e) x)

lemma flagOverlapTripleMor_snd (Q : Matrix (Fin N) (Fin N) k) (c d e : FlagIndex N m r) :
    flagOverlapTripleMor Q c d e ≫ pullback.snd (flagOverlapInclusion Q d e) (flagOverlapInclusion Q d c) =
      pullback.fst (flagOverlapInclusion Q c d) (flagOverlapInclusion Q c e) ≫ flagOverlapTransitionMor Q c d :=
  pullback.lift_snd _ _ _

/-- Triple-overlap cocycle identity for `OFl(m, r; V)`: proved identically to `OGrScheme`,
tracking BOTH `M_ι` (`r × N`) and `R_α · M_ι` (`m × N`) simultaneously! -/
theorem flagOverlapTripleMor_cocycle (Q : Matrix (Fin N) (Fin N) k) (c d e : FlagIndex N m r) :
    flagOverlapTripleMor Q c d e ≫ flagOverlapTripleMor Q d e c ≫ flagOverlapTripleMor Q e c d = 𝟙 _ := by
  set p₁ := pullback.fst (flagOverlapInclusion Q c d) (flagOverlapInclusion Q c e)
  set p₂ := pullback.snd (flagOverlapInclusion Q c d) (flagOverlapInclusion Q c e)
  set f₁ := flagOverlapTripleMor Q c d e
  set f₂ := flagOverlapTripleMor Q d e c
  set f₃ := flagOverlapTripleMor Q e c d
  have hbase : (f₁ ≫ f₂ ≫ f₃) ≫ p₁ ≫ flagOverlapInclusion Q c d = p₁ ≫ flagOverlapInclusion Q c d := by
    have hstep1 :
        (f₁ ≫ pullback.fst (flagOverlapInclusion Q d e) (flagOverlapInclusion Q d c)) ≫
          flagOverlapInclusion Q d e =
          p₁ ≫ flagOverlapTransitionMor Q c d ≫ flagOverlapInclusion Q d c := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, flagOverlapTripleMor_snd, Category.assoc]
    have hstep2 :
        ((f₁ ≫ f₂) ≫ pullback.fst (flagOverlapInclusion Q e c) (flagOverlapInclusion Q e d)) ≫
          flagOverlapInclusion Q e c =
          (f₁ ≫ pullback.fst (flagOverlapInclusion Q d e) (flagOverlapInclusion Q d c)) ≫
            flagOverlapTransitionMor Q d e ≫ flagOverlapInclusion Q e d := by
      calc ((f₁ ≫ f₂) ≫ pullback.fst (flagOverlapInclusion Q e c) (flagOverlapInclusion Q e d)) ≫
            flagOverlapInclusion Q e c
          = (f₁ ≫ f₂) ≫ pullback.snd (flagOverlapInclusion Q e c) (flagOverlapInclusion Q e d) ≫
            flagOverlapInclusion Q e d := by rw [Category.assoc, pullback.condition]
        _ = f₁ ≫ (f₂ ≫ pullback.snd (flagOverlapInclusion Q e c) (flagOverlapInclusion Q e d)) ≫
            flagOverlapInclusion Q e d := by simp only [Category.assoc]
        _ = (f₁ ≫ pullback.fst (flagOverlapInclusion Q d e) (flagOverlapInclusion Q d c)) ≫
            flagOverlapTransitionMor Q d e ≫ flagOverlapInclusion Q e d := by
              rw [flagOverlapTripleMor_snd]; simp only [Category.assoc]
    have hstep3 :
        (f₁ ≫ f₂ ≫ f₃) ≫ p₁ ≫ flagOverlapInclusion Q c d =
          ((f₁ ≫ f₂) ≫ pullback.fst (flagOverlapInclusion Q e c) (flagOverlapInclusion Q e d)) ≫
            flagOverlapTransitionMor Q e c ≫ flagOverlapInclusion Q c e := by
      calc (f₁ ≫ f₂ ≫ f₃) ≫ p₁ ≫ flagOverlapInclusion Q c d
          = (f₁ ≫ f₂ ≫ f₃) ≫ p₂ ≫ flagOverlapInclusion Q c e := by rw [pullback.condition]
        _ = (f₁ ≫ f₂) ≫ (f₃ ≫ p₂) ≫ flagOverlapInclusion Q c e := by simp only [Category.assoc]
        _ = ((f₁ ≫ f₂) ≫ pullback.fst (flagOverlapInclusion Q e c) (flagOverlapInclusion Q e d)) ≫
            flagOverlapTransitionMor Q e c ≫ flagOverlapInclusion Q c e := by
              rw [flagOverlapTripleMor_snd]; simp only [Category.assoc]
    apply flagChartGlobalHom_injective
    set g₂ := f₁ ≫ pullback.fst (flagOverlapInclusion Q d e) (flagOverlapInclusion Q d c)
    set g₃ := (f₁ ≫ f₂) ≫ pullback.fst (flagOverlapInclusion Q e c) (flagOverlapInclusion Q e d)
    set φ_c := flagChartGlobalHom (p₁ ≫ flagOverlapInclusion Q c d)
    set φ_d := flagChartGlobalHom (p₁ ≫ flagOverlapTransitionMor Q c d ≫ flagOverlapInclusion Q d c)
    set φ_e := flagChartGlobalHom (g₂ ≫ flagOverlapTransitionMor Q d e ≫ flagOverlapInclusion Q e d)
    set φ_c' := flagChartGlobalHom ((f₁ ≫ f₂ ≫ f₃) ≫ p₁ ≫ flagOverlapInclusion Q c d)
    have ⟨hML_d, hMS_d⟩ := flagChartGlobalHom_transition_matrices p₁
    have ⟨hML_e, hMS_e⟩ :
        (flagLargeMatrix Q e).map φ_e = ((flagLargeOverlap Q d e).map φ_d)⁻¹ * (flagLargeMatrix Q d).map φ_d ∧
        (flagSmallMatrix Q e).map φ_e = ((flagSmallOverlap Q d e).map φ_d)⁻¹ * (flagSmallMatrix Q d).map φ_d := by
      have h := flagChartGlobalHom_transition_matrices g₂
      rwa [hstep1] at h
    have ⟨hML_c', hMS_c'⟩ :
        (flagLargeMatrix Q c).map φ_c' = ((flagLargeOverlap Q e c).map φ_e)⁻¹ * (flagLargeMatrix Q e).map φ_e ∧
        (flagSmallMatrix Q c).map φ_c' = ((flagSmallOverlap Q e c).map φ_e)⁻¹ * (flagSmallMatrix Q e).map φ_e := by
      have h := flagChartGlobalHom_transition_matrices g₃
      rwa [hstep2, ← hstep3] at h
    have hinv_cancel : ∀ {s : ℕ} {R : Type u} [CommRing R] (A B : Matrix (Fin s) (Fin s) R)
        (M : Matrix (Fin s) (Fin N) R) (hA : IsUnit A.det) (hB : IsUnit B.det),
        (A⁻¹ * B)⁻¹ * (A⁻¹ * M) = B⁻¹ * M := by
      intro s R _ A B M hA hB
      have hprod : (A⁻¹ * B)⁻¹ = B⁻¹ * A := by
        have hu : IsUnit (A⁻¹ * B).det := by
          rw [Matrix.det_mul, Matrix.det_nonsing_inv]; exact hA.ringInverse.mul hB
        have hmul : (A⁻¹ * B) * (B⁻¹ * A) = 1 := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, Matrix.mul_nonsing_inv _ hB,
            Matrix.one_mul, Matrix.nonsing_inv_mul _ hA]
        calc (A⁻¹ * B)⁻¹ = (A⁻¹ * B)⁻¹ * 1 := (Matrix.mul_one _).symm
          _ = (A⁻¹ * B)⁻¹ * ((A⁻¹ * B) * (B⁻¹ * A)) := by rw [hmul]
          _ = ((A⁻¹ * B)⁻¹ * (A⁻¹ * B)) * (B⁻¹ * A) := (Matrix.mul_assoc _ _ _).symm
          _ = B⁻¹ * A := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
      rw [hprod, Matrix.mul_assoc, ← Matrix.mul_assoc A, Matrix.mul_nonsing_inv _ hA, Matrix.one_mul]
    have hφ_c_p2 : φ_c = (flagOverlapGlobalHom p₂).comp (algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c e)) := by
      have hcond : p₁ ≫ flagOverlapInclusion Q c d = p₂ ≫ flagOverlapInclusion Q c e := pullback.condition
      rw [show φ_c = flagChartGlobalHom (p₂ ≫ flagOverlapInclusion Q c e) from congrArg flagChartGlobalHom hcond]
      exact flagChartGlobalHom_of_overlap p₂
    have huL_cd : IsUnit ((flagLargeOverlap Q c d).map φ_c).det := by
      have hd : ((flagLargeOverlap Q c d).map φ_c).det =
          flagOverlapGlobalHom p₁ ((flagLargeOverlap Q c d).map
            (algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c d))).det := by
        rw [show φ_c = (flagOverlapGlobalHom p₁).comp (algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c d))
          from flagChartGlobalHom_of_overlap p₁]
        exact det_map_comp (flagLargeOverlap Q c d) _ _
      rw [hd]; exact (isUnit_flagLargeOverlap_loc Q c d).map _
    have huL_ce : IsUnit ((flagLargeOverlap Q c e).map φ_c).det := by
      have hd : ((flagLargeOverlap Q c e).map φ_c).det =
          flagOverlapGlobalHom p₂ ((flagLargeOverlap Q c e).map
            (algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c e))).det := by
        rw [hφ_c_p2]
        exact det_map_comp (flagLargeOverlap Q c e) _ _
      rw [hd]; exact (isUnit_flagLargeOverlap_loc Q c e).map _
    have huS_cd : IsUnit ((flagSmallOverlap Q c d).map φ_c).det := by
      have hd : ((flagSmallOverlap Q c d).map φ_c).det =
          flagOverlapGlobalHom p₁ ((flagSmallOverlap Q c d).map
            (algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c d))).det := by
        rw [show φ_c = (flagOverlapGlobalHom p₁).comp (algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c d))
          from flagChartGlobalHom_of_overlap p₁]
        exact det_map_comp (flagSmallOverlap Q c d) _ _
      rw [hd]; exact (isUnit_flagSmallOverlap_loc Q c d).map _
    have huS_ce : IsUnit ((flagSmallOverlap Q c e).map φ_c).det := by
      have hd : ((flagSmallOverlap Q c e).map φ_c).det =
          flagOverlapGlobalHom p₂ ((flagSmallOverlap Q c e).map
            (algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c e))).det := by
        rw [hφ_c_p2]
        exact det_map_comp (flagSmallOverlap Q c e) _ _
      rw [hd]; exact (isUnit_flagSmallOverlap_loc Q c e).map _
    have hML_eq : (flagLargeMatrix Q c).map φ_c' = (flagLargeMatrix Q c).map φ_c := by
      have hsub_de : (flagLargeOverlap Q d e).map φ_d =
          ((flagLargeOverlap Q c d).map φ_c)⁻¹ * (flagLargeOverlap Q c e).map φ_c := by
        ext a b; simpa [flagLargeOverlap, Matrix.mul_apply] using congrFun (congrFun hML_d a) (e.ι b)
      have hMe : (flagLargeMatrix Q e).map φ_e =
          ((flagLargeOverlap Q c e).map φ_c)⁻¹ * (flagLargeMatrix Q c).map φ_c := by
        rw [hML_e, hsub_de, hML_d]; exact hinv_cancel _ _ _ huL_cd huL_ce
      have hsub_ec : (flagLargeOverlap Q e c).map φ_e = ((flagLargeOverlap Q c e).map φ_c)⁻¹ := by
        ext a b
        have h := congrFun (congrFun hMe a) (c.ι b)
        have hself : ((flagLargeMatrix Q c).map φ_c).submatrix id c.ι = 1 := by
          ext x y
          have hs := congrFun (congrFun (flagLargeMatrix_submatrix_self Q c) x) y
          simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] at hs ⊢
          rw [Matrix.map_apply, hs]; split_ifs <;> simp
        calc ((flagLargeOverlap Q e c).map φ_e) a b
            = (((flagLargeOverlap Q c e).map φ_c)⁻¹ * (flagLargeMatrix Q c).map φ_c) a (c.ι b) := h
          _ = (((flagLargeOverlap Q c e).map φ_c)⁻¹ * ((flagLargeMatrix Q c).map φ_c).submatrix id c.ι) a b := by
                simp [Matrix.mul_apply]
          _ = ((flagLargeOverlap Q c e).map φ_c)⁻¹ a b := by rw [hself, Matrix.mul_one]
      rw [hML_c', hsub_ec, hMe, Matrix.nonsing_inv_nonsing_inv _ huL_ce,
        ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ huL_ce, Matrix.one_mul]
    have hMS_eq : (flagSmallMatrix Q c).map φ_c' = (flagSmallMatrix Q c).map φ_c := by
      have hsub_de : (flagSmallOverlap Q d e).map φ_d =
          ((flagSmallOverlap Q c d).map φ_c)⁻¹ * (flagSmallOverlap Q c e).map φ_c := by
        ext a b; simpa [flagSmallOverlap, Matrix.mul_apply] using congrFun (congrFun hMS_d a) (e.smallEmb b)
      have hMe : (flagSmallMatrix Q e).map φ_e =
          ((flagSmallOverlap Q c e).map φ_c)⁻¹ * (flagSmallMatrix Q c).map φ_c := by
        rw [hMS_e, hsub_de, hMS_d]; exact hinv_cancel _ _ _ huS_cd huS_ce
      have hsub_ec : (flagSmallOverlap Q e c).map φ_e = ((flagSmallOverlap Q c e).map φ_c)⁻¹ := by
        ext a b
        have h := congrFun (congrFun hMe a) (c.smallEmb b)
        have hself : ((flagSmallMatrix Q c).map φ_c).submatrix id c.smallEmb = 1 := by
          ext x y
          have hs := congrFun (congrFun (flagSmallMatrix_submatrix_self Q c) x) y
          simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] at hs ⊢
          rw [Matrix.map_apply, hs]; split_ifs <;> simp
        calc ((flagSmallOverlap Q e c).map φ_e) a b
            = (((flagSmallOverlap Q c e).map φ_c)⁻¹ * (flagSmallMatrix Q c).map φ_c) a (c.smallEmb b) := h
          _ = (((flagSmallOverlap Q c e).map φ_c)⁻¹ * ((flagSmallMatrix Q c).map φ_c).submatrix id c.smallEmb) a b := by
                simp [Matrix.mul_apply]
          _ = ((flagSmallOverlap Q c e).map φ_c)⁻¹ a b := by rw [hself, Matrix.mul_one]
      rw [hMS_c', hsub_ec, hMe, Matrix.nonsing_inv_nonsing_inv _ huS_ce,
        ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ huS_ce, Matrix.one_mul]
    have hconst_step : ∀ {S : Scheme.{u}} {x y : FlagIndex N m r}
        (g : S ⟶ flagOverlapScheme Q x y) (a : k),
        flagChartGlobalHom (g ≫ flagOverlapTransitionMor Q x y ≫ flagOverlapInclusion Q y x)
          (MvPolynomial.C (algebraMap k (ChartRing Q y.ι) a)) =
        flagChartGlobalHom (g ≫ flagOverlapInclusion Q x y)
          (MvPolynomial.C (algebraMap k (ChartRing Q x.ι) a)) := by
      intro S x y g a
      rw [flagChartGlobalHom_comp_transition_incl, flagChartGlobalHom_of_overlap]
      simp only [RingHom.comp_apply, flagChartToOverlap, liftFlagChartRing, MvPolynomial.eval₂Hom_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
      exact congrArg (flagOverlapGlobalHom g)
        (IsLocalization.Away.lift_eq (x := overlapDet Q x.ι y.ι) (S := OverlapRing Q x.ι y.ι) _ _)
    apply flagChartRing_ringHom_ext
    · apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext
      · intro a
        have h1 := hconst_step p₁ a
        have h2 := hconst_step g₂ a
        have h3 := hconst_step g₃ a
        rw [hstep1] at h2
        rw [hstep2, ← hstep3] at h3
        exact h3.trans (h2.trans h1)
      · intro p
        have hp := congrFun (congrFun hML_eq p.1) p.2.1
        simpa [flagLargeMatrix, univMatrix, chartMatrix_apply_not_mem _ _ _ p.2.2] using hp
    · -- Recover `R_α` directly as `(R_α * M_ι)|_ι` since `M_ι|_ι = 1`!
      ext a b
      have hS := congrFun (congrFun hMS_eq a) (c.ι b)
      have hself : ∀ (ψ : FlagChartRing Q c →+* Γ(pullback (flagOverlapInclusion Q c d) (flagOverlapInclusion Q c e), ⊤)),
          ((flagSmallMatrix Q c).map ψ) a (c.ι b) = ((relMatrix Q c).map ψ) a b := by
        intro ψ
        rw [flagSmallMatrix, Matrix.map_mul]
        have h1 : ((flagLargeMatrix Q c).map ψ).submatrix id c.ι = 1 := by
          ext x y
          have hs := congrFun (congrFun (flagLargeMatrix_submatrix_self Q c) x) y
          simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] at hs ⊢
          rw [Matrix.map_apply, hs]; split_ifs <;> simp
        calc (((relMatrix Q c).map ψ) * ((flagLargeMatrix Q c).map ψ)) a (c.ι b)
            = (((relMatrix Q c).map ψ) * ((flagLargeMatrix Q c).map ψ).submatrix id c.ι) a b := by
                simp [Matrix.mul_apply]
          _ = ((relMatrix Q c).map ψ) a b := by rw [h1, Matrix.mul_one]
      rw [hself φ_c', hself φ_c] at hS
      exact hS
  apply pullback.hom_ext
  · rw [Category.id_comp]
    exact (cancel_mono (flagOverlapInclusion Q c d)).mp (by simpa [Category.assoc] using hbase)
  · rw [Category.id_comp]
    apply (cancel_mono (flagOverlapInclusion Q c e)).mp
    have hcond : p₁ ≫ flagOverlapInclusion Q c d = p₂ ≫ flagOverlapInclusion Q c e := pullback.condition
    have hbase2 : ((f₁ ≫ f₂ ≫ f₃) ≫ p₂) ≫ flagOverlapInclusion Q c e = p₂ ≫ flagOverlapInclusion Q c e := by
      rw [Category.assoc, ← hcond, hbase, hcond]
    exact hbase2

/-- Complete `Scheme.GlueData` gluing the partial orthogonal flag scheme `OFl(m, r; V)`. -/
def OFlGlueData (Q : Matrix (Fin N) (Fin N) k) (m r : ℕ) : Scheme.GlueData.{u} where
  J := ULift.{u} (FlagIndex N m r)
  U c := flagChartScheme Q c.down
  V p := flagOverlapScheme Q p.1.down p.2.down
  f c d := flagOverlapInclusion Q c.down d.down
  f_open c d := flagOverlapInclusion_isOpenImmersion Q c.down d.down
  f_id c := flagOverlapInclusion_self_isIso Q c.down
  t c d := flagOverlapTransitionMor Q c.down d.down
  t_id c := flagOverlapTransitionMor_self Q c.down
  t' c d e := flagOverlapTripleMor Q c.down d.down e.down
  t_fac c d e := flagOverlapTripleMor_snd Q c.down d.down e.down
  cocycle c d e := flagOverlapTripleMor_cocycle Q c.down d.down e.down

/-- **THE GLOBAL PARTIAL ORTHOGONAL FLAG SCHEME `OFl(m, r; V) : Scheme`** over `k`. -/
abbrev OFlScheme (Q : Matrix (Fin N) (Fin N) k) (m r : ℕ)
    (_hTwo : IsUnit (2 : k)) (_hSymm : Q.IsSymm) (_hNondeg : IsUnit Q.det) : Scheme.{u} :=
  (OFlGlueData Q m r).glued

/-! ### 4. Global Projections `q : OFl(m, r; V) ⟶ OGr(r, V)` and `p : OFl(m, r; V) ⟶ OGr(m, V)` -/

/-- **Genuine global projection `q : OFl(m, r; V) ⟶ OGr(r, V)`** sending `(W_m, W_r) ↦ W_r`. -/
def OFl_to_OGr_large (Q : Matrix (Fin N) (Fin N) k) (m r : ℕ)
    (hTwo : IsUnit (2 : k)) (hSymm : Q.IsSymm) (hNondeg : IsUnit Q.det) :
    OFlScheme Q m r hTwo hSymm hNondeg ⟶ OGrScheme Q r hTwo hSymm hNondeg :=
  Multicoequalizer.desc (OFlGlueData Q m r).toGlueData.diagram (OGrGlueData Q r).glued
    (fun c =>
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : ChartRing Q c.down.ι →+* FlagChartRing Q c.down)) ≫
        (OGrGlueData Q r).ι ⟨c.down.ι⟩)
    (by
      rintro ⟨c, d⟩
      let c' := c.down
      let d' := d.down
      have hcomm :
          flagOverlapInclusion Q c' d' ≫
            Spec.map (CommRingCat.ofHom (MvPolynomial.C : ChartRing Q c'.ι →+* FlagChartRing Q c')) =
          Spec.map (CommRingCat.ofHom (baseOverlapToFlagOverlap Q c' d')) ≫
            overlapInclusion Q c'.ι d'.ι := by
        simp only [flagOverlapInclusion, overlapInclusion, ← Spec.map_comp]
        congr 1; apply CommRingCat.hom_ext
        refine RingHom.ext fun x => (baseOverlapToFlagOverlap_algebraMap Q c' d' x).symm
      have hcomm2 :
          (flagOverlapTransitionMor Q c' d' ≫ flagOverlapInclusion Q d' c') ≫
            Spec.map (CommRingCat.ofHom (MvPolynomial.C : ChartRing Q d'.ι →+* FlagChartRing Q d')) =
          Spec.map (CommRingCat.ofHom (baseOverlapToFlagOverlap Q c' d')) ≫
            overlapTransitionMor Q c'.ι d'.ι ≫ overlapInclusion Q d'.ι c'.ι := by
        simp only [flagOverlapTransitionMor, flagOverlapInclusion, overlapTransitionMor,
          overlapInclusion, Category.assoc, ← Spec.map_comp]
        congr 1; apply CommRingCat.hom_ext
        refine RingHom.ext fun x => ?_
        have hL : flagOverlapTransition Q c' d'
            (algebraMap (FlagChartRing Q d') (FlagOverlapRing Q d' c') (MvPolynomial.C x)) =
            baseOverlapToFlagOverlap Q c' d' ((chartToOverlap Q c'.ι d'.ι).toRingHom x) := by
          have h1 := congrArg (fun φ : FlagChartRing Q d' →+* FlagOverlapRing Q c' d' => φ (MvPolynomial.C x))
            (flagOverlapTransition_comp_algebraMap Q c' d')
          simpa [flagChartToOverlap, liftFlagChartRing] using h1
        have hR : baseOverlapToFlagOverlap Q c' d'
            (overlapTransition Q c'.ι d'.ι (algebraMap (ChartRing Q d'.ι) (OverlapRing Q d'.ι c'.ι) x)) =
            baseOverlapToFlagOverlap Q c' d' ((chartToOverlap Q c'.ι d'.ι).toRingHom x) := by
          have h2 := congrArg (fun φ : ChartRing Q d'.ι →+* OverlapRing Q c'.ι d'.ι => φ x)
            (overlapTransition_comp_algebraMap Q c'.ι d'.ι)
          exact congrArg (baseOverlapToFlagOverlap Q c' d') h2
        exact hL.trans hR.symm
      change (flagOverlapInclusion Q c' d' ≫
          Spec.map (CommRingCat.ofHom (MvPolynomial.C : ChartRing Q c'.ι →+* FlagChartRing Q c'))) ≫
            (OGrGlueData Q r).ι ⟨c'.ι⟩ =
        ((flagOverlapTransitionMor Q c' d' ≫ flagOverlapInclusion Q d' c') ≫
          Spec.map (CommRingCat.ofHom (MvPolynomial.C : ChartRing Q d'.ι →+* FlagChartRing Q d'))) ≫
            (OGrGlueData Q r).ι ⟨d'.ι⟩
      rw [hcomm, hcomm2]
      calc (Spec.map (CommRingCat.ofHom (baseOverlapToFlagOverlap Q c' d')) ≫ overlapInclusion Q c'.ι d'.ι) ≫
            (OGrGlueData Q r).ι ⟨c'.ι⟩
          = Spec.map (CommRingCat.ofHom (baseOverlapToFlagOverlap Q c' d')) ≫
              (overlapInclusion Q c'.ι d'.ι ≫ (OGrGlueData Q r).ι ⟨c'.ι⟩) := Category.assoc _ _ _
        _ = Spec.map (CommRingCat.ofHom (baseOverlapToFlagOverlap Q c' d')) ≫
              ((overlapTransitionMor Q c'.ι d'.ι ≫ overlapInclusion Q d'.ι c'.ι) ≫ (OGrGlueData Q r).ι ⟨d'.ι⟩) := by
                congr 1; exact ((OGrGlueData Q r).glue_condition ⟨c'.ι⟩ ⟨d'.ι⟩).symm
        _ = (Spec.map (CommRingCat.ofHom (baseOverlapToFlagOverlap Q c' d')) ≫
              overlapTransitionMor Q c'.ι d'.ι ≫ overlapInclusion Q d'.ι c'.ι) ≫
              (OGrGlueData Q r).ι ⟨d'.ι⟩ :=
                (Category.assoc _ _ _).symm )

/-- Chart-level ring hom `ChartRing Q (c.smallEmb) →+* FlagChartRing Q c` sending `M_{ι∘α} ↦ R_α M_ι`
(constructed directly via `Ideal.Quotient.lift` + `MvPolynomial.eval₂Hom` to avoid `whnf` overhead). -/
def smallChartToFlagChart (Q : Matrix (Fin N) (Fin N) k) (c : FlagIndex N m r) :
    ChartRing Q c.smallEmb →+* FlagChartRing Q c :=
  let φ0 : k →+* FlagChartRing Q c :=
    (MvPolynomial.C : ChartRing Q c.ι →+* FlagChartRing Q c).comp (algebraMap k (ChartRing Q c.ι))
  let ev : ChartPoly k c.smallEmb →+* FlagChartRing Q c :=
    MvPolynomial.eval₂Hom φ0 (fun p : ChartVar c.smallEmb => flagSmallMatrix Q c p.1 p.2.1)
  Ideal.Quotient.lift (isotropyIdeal Q c.smallEmb) ev (by
    intro f hf
    have hmap : (chartMatrix k c.smallEmb).map ev = flagSmallMatrix Q c := by
      ext a j
      by_cases hj : j ∈ Set.range c.smallEmb
      · obtain ⟨b, rfl⟩ := hj
        have hself := congrFun (congrFun (flagSmallMatrix_submatrix_self Q c) a) b
        simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] at hself
        rw [Matrix.map_apply, chartMatrix_apply_mem, hself]
        split_ifs <;> simp
      · simp only [Matrix.map_apply, chartMatrix_apply_not_mem _ _ _ hj, ev, MvPolynomial.eval₂Hom_X']
    refine Submodule.span_induction (p := fun x _ => ev x = 0) ?_ (map_zero _)
      (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
      (fun a x _ hx => by change ev (a * x) = 0; rw [map_mul, hx, mul_zero]) hf
    rintro _ ⟨⟨a, b⟩, rfl⟩
    have h1 : (chartQuadMatrix Q c.smallEmb).map ev =
        flagSmallMatrix Q c * Q.map φ0 * (flagSmallMatrix Q c)ᵀ := by
      rw [chartQuadMatrix, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hmap]
      congr 2; ext x y; simp [ev]
    have hval := congrFun (congrFun h1 a) b
    rw [Matrix.map_apply] at hval
    have hiso : flagSmallMatrix Q c * Q.map φ0 * (flagSmallMatrix Q c)ᵀ = 0 :=
      flagSmallMatrix_isotropic Q c
    rw [hiso] at hval
    exact hval)

lemma smallChartToFlagChart_map_univMatrix (Q : Matrix (Fin N) (Fin N) k) (c : FlagIndex N m r) :
    (univMatrix Q c.smallEmb).map (smallChartToFlagChart Q c) = flagSmallMatrix Q c := by
  ext a j
  by_cases hj : j ∈ Set.range c.smallEmb
  · obtain ⟨b, rfl⟩ := hj
    have hself := congrFun (congrFun (flagSmallMatrix_submatrix_self Q c) a) b
    simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] at hself
    rw [Matrix.map_apply, univMatrix, Matrix.map_apply, chartMatrix_apply_mem, hself]
    split_ifs <;> simp
  · simp only [Matrix.map_apply, univMatrix, chartMatrix_apply_not_mem _ _ _ hj,
      smallChartToFlagChart, Ideal.Quotient.lift_mk, MvPolynomial.eval₂Hom_X']

lemma smallChartToFlagChart_algebraMap (Q : Matrix (Fin N) (Fin N) k) (c : FlagIndex N m r) (a : k) :
    smallChartToFlagChart Q c (algebraMap k (ChartRing Q c.smallEmb) a) =
      MvPolynomial.C (algebraMap k (ChartRing Q c.ι) a) := by
  unfold smallChartToFlagChart
  change Ideal.Quotient.lift (isotropyIdeal Q c.smallEmb) _ _
    (Ideal.Quotient.mk (isotropyIdeal Q c.smallEmb) (MvPolynomial.C a)) = _
  rw [Ideal.Quotient.lift_mk]
  exact MvPolynomial.eval₂Hom_C _ _ a

/-- Overlap-level ring hom `OverlapRing Q c.smallEmb d.smallEmb →+* FlagOverlapRing Q c d`. -/
def smallOverlapToFlagOverlap (Q : Matrix (Fin N) (Fin N) k) (c d : FlagIndex N m r) :
    OverlapRing Q c.smallEmb d.smallEmb →+* FlagOverlapRing Q c d :=
  IsLocalization.Away.lift (x := overlapDet Q c.smallEmb d.smallEmb)
    (S := OverlapRing Q c.smallEmb d.smallEmb)
    (g := (algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c d)).comp (smallChartToFlagChart Q c))
    (by
      have h := isUnit_flagSmallOverlap_loc Q c d
      have hd : (algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c d)).comp (smallChartToFlagChart Q c)
          (overlapDet Q c.smallEmb d.smallEmb) =
          ((flagSmallOverlap Q c d).map
            (algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c d))).det := by
        have hdet1 : (algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c d)).comp (smallChartToFlagChart Q c)
            (overlapMatrix Q c.smallEmb d.smallEmb).det =
            ((overlapMatrix Q c.smallEmb d.smallEmb).map
              ((algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c d)).comp (smallChartToFlagChart Q c))).det :=
          RingHom.map_det _ _
        rw [overlapDet, hdet1]
        congr 1
        have hM := smallChartToFlagChart_map_univMatrix Q c
        ext a b
        have hv := congrFun (congrFun hM a) (d.smallEmb b)
        simpa [overlapMatrix, flagSmallOverlap, Matrix.map_apply] using
          congrArg (algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c d)) hv
      rw [hd]; exact h)

lemma smallOverlapToFlagOverlap_algebraMap (Q : Matrix (Fin N) (Fin N) k) (c d : FlagIndex N m r)
    (x : ChartRing Q c.smallEmb) :
    smallOverlapToFlagOverlap Q c d (algebraMap (ChartRing Q c.smallEmb) (OverlapRing Q c.smallEmb d.smallEmb) x) =
      algebraMap (FlagChartRing Q c) (FlagOverlapRing Q c d) (smallChartToFlagChart Q c x) :=
  IsLocalization.Away.lift_eq (x := overlapDet Q c.smallEmb d.smallEmb)
    (S := OverlapRing Q c.smallEmb d.smallEmb) _ x

/-- **Genuine global projection `p : OFl(m, r; V) ⟶ OGr(m, V)`** sending `(W_m, W_r) ↦ W_m`! -/
def OFl_to_OGr_small (Q : Matrix (Fin N) (Fin N) k) (m r : ℕ)
    (hTwo : IsUnit (2 : k)) (hSymm : Q.IsSymm) (hNondeg : IsUnit Q.det) :
    OFlScheme Q m r hTwo hSymm hNondeg ⟶ OGrScheme Q m hTwo hSymm hNondeg :=
  Multicoequalizer.desc (OFlGlueData Q m r).toGlueData.diagram (OGrGlueData Q m).glued
    (fun c =>
      Spec.map (CommRingCat.ofHom (smallChartToFlagChart Q c.down)) ≫
        (OGrGlueData Q m).ι ⟨c.down.smallEmb⟩)
    (by
      rintro ⟨c, d⟩
      let c' := c.down
      let d' := d.down
      have hcomm :
          flagOverlapInclusion Q c' d' ≫ Spec.map (CommRingCat.ofHom (smallChartToFlagChart Q c')) =
          Spec.map (CommRingCat.ofHom (smallOverlapToFlagOverlap Q c' d')) ≫
            overlapInclusion Q c'.smallEmb d'.smallEmb := by
        simp only [flagOverlapInclusion, overlapInclusion, ← Spec.map_comp]
        congr 1; apply CommRingCat.hom_ext
        refine RingHom.ext fun x => (smallOverlapToFlagOverlap_algebraMap Q c' d' x).symm
      have hcomm2 :
          (flagOverlapTransitionMor Q c' d' ≫ flagOverlapInclusion Q d' c') ≫
            Spec.map (CommRingCat.ofHom (smallChartToFlagChart Q d')) =
          Spec.map (CommRingCat.ofHom (smallOverlapToFlagOverlap Q c' d')) ≫
            overlapTransitionMor Q c'.smallEmb d'.smallEmb ≫ overlapInclusion Q d'.smallEmb c'.smallEmb := by
        simp only [flagOverlapTransitionMor, flagOverlapInclusion, overlapTransitionMor,
          overlapInclusion, Category.assoc, ← Spec.map_comp]
        congr 1; apply CommRingCat.hom_ext
        have hEq :
            (flagOverlapTransition Q c' d').comp
              ((algebraMap (FlagChartRing Q d') (FlagOverlapRing Q d' c')).comp (smallChartToFlagChart Q d')) =
            (smallOverlapToFlagOverlap Q c' d').comp
              ((overlapTransition Q c'.smallEmb d'.smallEmb).comp
                (algebraMap (ChartRing Q d'.smallEmb) (OverlapRing Q d'.smallEmb c'.smallEmb))) := by
          rw [← RingHom.comp_assoc, flagOverlapTransition_comp_algebraMap,
            overlapTransition_comp_algebraMap]
          apply Ideal.Quotient.ringHom_ext
          apply MvPolynomial.ringHom_ext
          · intro a
            have hL : flagChartToOverlap Q c' d' (smallChartToFlagChart Q d' (algebraMap k _ a)) =
                algebraMap (FlagChartRing Q c') (FlagOverlapRing Q c' d') (MvPolynomial.C (algebraMap k _ a)) := by
              rw [smallChartToFlagChart_algebraMap]
              simp only [flagChartToOverlap, liftFlagChartRing, MvPolynomial.eval₂Hom_C,
                RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
              exact baseOverlapToFlagOverlap_algebraMap Q c' d' _
            have hR : smallOverlapToFlagOverlap Q c' d' ((chartToOverlap Q c'.smallEmb d'.smallEmb).toRingHom (algebraMap k _ a)) =
                algebraMap (FlagChartRing Q c') (FlagOverlapRing Q c' d') (MvPolynomial.C (algebraMap k _ a)) := by
              simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
              change smallOverlapToFlagOverlap Q c' d'
                (algebraMap (ChartRing Q c'.smallEmb) (OverlapRing Q c'.smallEmb d'.smallEmb)
                  (algebraMap k (ChartRing Q c'.smallEmb) a)) = _
              rw [smallOverlapToFlagOverlap_algebraMap, smallChartToFlagChart_algebraMap]
            exact hL.trans hR.symm
          · intro p
            have hL : (univMatrix Q d'.smallEmb).map
                ((flagChartToOverlap Q c' d').comp (smallChartToFlagChart Q d')) =
                ((flagSmallOverlap Q c' d').map (algebraMap (FlagChartRing Q c') (FlagOverlapRing Q c' d')))⁻¹ *
                  (flagSmallMatrix Q c').map (algebraMap (FlagChartRing Q c') (FlagOverlapRing Q c' d')) := by
              have hM := smallChartToFlagChart_map_univMatrix Q d'
              have h1 : (univMatrix Q d'.smallEmb).map
                  ((flagChartToOverlap Q c' d').comp (smallChartToFlagChart Q d')) =
                  (flagSmallMatrix Q d').map (flagChartToOverlap Q c' d') := by
                ext x y; exact congrArg (flagChartToOverlap Q c' d') (congrFun (congrFun hM x) y)
              rw [h1, flagChartToOverlap_map_small]
            have hR : (univMatrix Q d'.smallEmb).map
                ((smallOverlapToFlagOverlap Q c' d').comp (chartToOverlap Q c'.smallEmb d'.smallEmb).toRingHom) =
                ((flagSmallOverlap Q c' d').map (algebraMap (FlagChartRing Q c') (FlagOverlapRing Q c' d')))⁻¹ *
                  (flagSmallMatrix Q c').map (algebraMap (FlagChartRing Q c') (FlagOverlapRing Q c' d')) := by
              have hM := liftChartRing_map_univMatrix Q d'.smallEmb (transformedMatrix Q c'.smallEmb d'.smallEmb)
                (transformedMatrix_submatrix Q c'.smallEmb d'.smallEmb)
                (transformedMatrix_isotropic Q c'.smallEmb d'.smallEmb)
              have h1 : (univMatrix Q d'.smallEmb).map
                  ((smallOverlapToFlagOverlap Q c' d').comp (chartToOverlap Q c'.smallEmb d'.smallEmb).toRingHom) =
                  (transformedMatrix Q c'.smallEmb d'.smallEmb).map (smallOverlapToFlagOverlap Q c' d') := by
                ext x y; exact congrArg (smallOverlapToFlagOverlap Q c' d') (congrFun (congrFun hM x) y)
              rw [h1, transformedMatrix, Matrix.map_mul,
                ringHom_map_nonsing_inv _ _ (isUnit_det_overlapMatrix_loc Q c'.smallEmb d'.smallEmb)]
              have hM2 := smallChartToFlagChart_map_univMatrix Q c'
              have hstep : ∀ x : ChartRing Q c'.smallEmb,
                  smallOverlapToFlagOverlap Q c' d' (algebraMap (ChartRing Q c'.smallEmb) (OverlapRing Q c'.smallEmb d'.smallEmb) x) =
                    algebraMap (FlagChartRing Q c') (FlagOverlapRing Q c' d') (smallChartToFlagChart Q c' x) :=
                fun x => smallOverlapToFlagOverlap_algebraMap Q c' d' x
              congr 1
              · congr 1; ext x y
                change smallOverlapToFlagOverlap Q c' d' (algebraMap _ _ (univMatrix Q c'.smallEmb x (d'.smallEmb y))) = _
                rw [hstep]
                exact congrArg (algebraMap (FlagChartRing Q c') (FlagOverlapRing Q c' d'))
                  (congrFun (congrFun hM2 x) (d'.smallEmb y))
              · ext x y
                change smallOverlapToFlagOverlap Q c' d' (algebraMap _ _ (univMatrix Q c'.smallEmb x y)) = _
                rw [hstep]
                exact congrArg (algebraMap (FlagChartRing Q c') (FlagOverlapRing Q c' d'))
                  (congrFun (congrFun hM2 x) y)
            have hp := congrFun (congrFun (hL.trans hR.symm) p.1) p.2.1
            simpa [univMatrix, chartMatrix_apply_not_mem _ _ _ p.2.2] using hp
        exact hEq
      change (flagOverlapInclusion Q c' d' ≫ Spec.map (CommRingCat.ofHom (smallChartToFlagChart Q c'))) ≫
          (OGrGlueData Q m).ι ⟨c'.smallEmb⟩ =
        ((flagOverlapTransitionMor Q c' d' ≫ flagOverlapInclusion Q d' c') ≫
          Spec.map (CommRingCat.ofHom (smallChartToFlagChart Q d'))) ≫
          (OGrGlueData Q m).ι ⟨d'.smallEmb⟩
      rw [hcomm, hcomm2]
      calc (Spec.map (CommRingCat.ofHom (smallOverlapToFlagOverlap Q c' d')) ≫
              overlapInclusion Q c'.smallEmb d'.smallEmb) ≫ (OGrGlueData Q m).ι ⟨c'.smallEmb⟩
          = Spec.map (CommRingCat.ofHom (smallOverlapToFlagOverlap Q c' d')) ≫
              (overlapInclusion Q c'.smallEmb d'.smallEmb ≫ (OGrGlueData Q m).ι ⟨c'.smallEmb⟩) :=
                Category.assoc _ _ _
        _ = Spec.map (CommRingCat.ofHom (smallOverlapToFlagOverlap Q c' d')) ≫
              ((overlapTransitionMor Q c'.smallEmb d'.smallEmb ≫ overlapInclusion Q d'.smallEmb c'.smallEmb) ≫
                (OGrGlueData Q m).ι ⟨d'.smallEmb⟩) := by
                congr 1; exact ((OGrGlueData Q m).glue_condition ⟨c'.smallEmb⟩ ⟨d'.smallEmb⟩).symm
        _ = (Spec.map (CommRingCat.ofHom (smallOverlapToFlagOverlap Q c' d')) ≫
              overlapTransitionMor Q c'.smallEmb d'.smallEmb ≫ overlapInclusion Q d'.smallEmb c'.smallEmb) ≫
              (OGrGlueData Q m).ι ⟨d'.smallEmb⟩ :=
                (Category.assoc _ _ _).symm )

/-- Structure morphism `OFl(m, r; V) ⟶ Spec k`. -/
def OFl_toBase (Q : Matrix (Fin N) (Fin N) k) (m r : ℕ)
    (hTwo : IsUnit (2 : k)) (hSymm : Q.IsSymm) (hNondeg : IsUnit Q.det) :
    OFlScheme Q m r hTwo hSymm hNondeg ⟶ Spec (.of k) :=
  OFl_to_OGr_large Q m r hTwo hSymm hNondeg ≫ OGrScheme_toBase Q r hTwo hSymm hNondeg

/-! ### 5. Pulled-Back Tautological Bundles on `OFl(m, r; V)` -/

/-- Pulled-back small tautological subbundle `p^* 𝒰_m` on `OFl(m, r; V)` (locally free of rank `m`). -/
def flagPullbackSmallBundle (Q : Matrix (Fin N) (Fin N) k) (m r : ℕ)
    (hTwo : IsUnit (2 : k)) (hSymm : Q.IsSymm) (hNondeg : IsUnit Q.det) :
    (OFlScheme Q m r hTwo hSymm hNondeg).Modules :=
  ((tautSubbundleCocycle Q m).pullback (OFl_to_OGr_small Q m r hTwo hSymm hNondeg)).gluedVectorBundle

/-- Pulled-back large tautological subbundle `q^* 𝒰_r` on `OFl(m, r; V)` (locally free of rank `r`). -/
def flagPullbackLargeBundle (Q : Matrix (Fin N) (Fin N) k) (m r : ℕ)
    (hTwo : IsUnit (2 : k)) (hSymm : Q.IsSymm) (hNondeg : IsUnit Q.det) :
    (OFlScheme Q m r hTwo hSymm hNondeg).Modules :=
  ((tautSubbundleCocycle Q r).pullback (OFl_to_OGr_large Q m r hTwo hSymm hNondeg)).gluedVectorBundle

theorem flagPullbackSmallBundle_locallyFree (Q : Matrix (Fin N) (Fin N) k) (m r : ℕ)
    (hTwo : IsUnit (2 : k)) (hSymm : Q.IsSymm) (hNondeg : IsUnit Q.det) :
    KPOrth.Bundles.IsLocallyFreeOfRank (flagPullbackSmallBundle Q m r hTwo hSymm hNondeg) m :=
  ((tautSubbundleCocycle Q m).pullback _).gluedVectorBundle_locallyFree

theorem flagPullbackLargeBundle_locallyFree (Q : Matrix (Fin N) (Fin N) k) (m r : ℕ)
    (hTwo : IsUnit (2 : k)) (hSymm : Q.IsSymm) (hNondeg : IsUnit Q.det) :
    KPOrth.Bundles.IsLocallyFreeOfRank (flagPullbackLargeBundle Q m r hTwo hSymm hNondeg) r :=
  ((tautSubbundleCocycle Q r).pullback _).gluedVectorBundle_locallyFree

/-! ### 6. Concrete Compiled Example: `OFl(1, 2; ℚ⁷)` Lifting `OGr(2, 7)` -/

/-- Concrete global partial orthogonal flag scheme `OFl(1, 2; ℚ⁷)` over `ℚ`! -/
abbrev OFl12_7_Scheme : Scheme.{0} :=
  OFlScheme Q7 1 2 two_isUnit_rat Q7_isSymm Q7_det_isUnit

/-- Genuine global projection `p : OFl(1, 2; ℚ⁷) ⟶ OGr(1, ℚ⁷)`. -/
def OFl12_7_p : OFl12_7_Scheme ⟶ OGrScheme Q7 1 two_isUnit_rat Q7_isSymm Q7_det_isUnit :=
  OFl_to_OGr_small Q7 1 2 two_isUnit_rat Q7_isSymm Q7_det_isUnit

/-- Genuine global projection `q : OFl(1, 2; ℚ⁷) ⟶ OGr(2, ℚ⁷)`. -/
def OFl12_7_q : OFl12_7_Scheme ⟶ OGr27_Scheme :=
  OFl_to_OGr_large Q7 1 2 two_isUnit_rat Q7_isSymm Q7_det_isUnit

/-- Standard order embedding `α₀ : Fin 1 ↪o Fin 2` selecting `{0}`. -/
def α0_2 : Fin 1 ↪o Fin 2 :=
  OrderEmbedding.ofStrictMono (fun _ => (0 : Fin 2)) (fun a b h => by fin_cases a; fin_cases b; exact absurd h (lt_irrefl _))

/-- Concrete chart index `(α₀, ι₀₁)` of `OFl(1, 2; ℚ⁷)`. -/
def c012 : FlagIndex 7 1 2 := ⟨α0_2, ι01⟩

/-- Concrete `ℚ`-point of `OFl(1, 2; ℚ⁷)` representing the isotropic flag
`span(e₀) ⊂ span(e₀, e₁) ⊂ ℚ⁷`. -/
def OFl12_7_origin_ringHom : FlagChartRing Q7 c012 →+* ℚ :=
  liftFlagChartRing Q7 c012 OGr27_origin_point.toRingHom !![1, 0]

def OFl12_7_origin : Spec (.of ℚ) ⟶ OFl12_7_Scheme :=
  Spec.map (CommRingCat.ofHom OFl12_7_origin_ringHom) ≫ (OFlGlueData Q7 1 2).ι ⟨c012⟩

lemma OFl_to_OGr_large_chart (Q : Matrix (Fin N) (Fin N) k) (m r : ℕ)
    (hTwo : IsUnit (2 : k)) (hSymm : Q.IsSymm) (hNondeg : IsUnit Q.det) (c : FlagIndex N m r) :
    (OFlGlueData Q m r).ι ⟨c⟩ ≫ OFl_to_OGr_large Q m r hTwo hSymm hNondeg =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : ChartRing Q c.ι →+* FlagChartRing Q c)) ≫
        (OGrGlueData Q r).ι ⟨c.ι⟩ :=
  Multicoequalizer.π_desc (OFlGlueData Q m r).toGlueData.diagram (OGrGlueData Q r).glued _ _ ⟨c⟩

theorem OFl_chart_point_proj_large {S : Scheme.{u}} (Q : Matrix (Fin N) (Fin N) k) (m r : ℕ)
    (hTwo : IsUnit (2 : k)) (hSymm : Q.IsSymm) (hNondeg : IsUnit Q.det)
    (c : FlagIndex N m r)
    (pt : S ⟶ flagChartScheme Q c) (pt_base : S ⟶ chartScheme Q c.ι)
    (hpt : pt ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : ChartRing Q c.ι →+* FlagChartRing Q c)) = pt_base) :
    (pt ≫ (OFlGlueData Q m r).ι ⟨c⟩) ≫ OFl_to_OGr_large Q m r hTwo hSymm hNondeg =
    pt_base ≫ (OGrGlueData Q r).ι ⟨c.ι⟩ := by
  calc (pt ≫ (OFlGlueData Q m r).ι ⟨c⟩) ≫ OFl_to_OGr_large Q m r hTwo hSymm hNondeg
      = pt ≫ ((OFlGlueData Q m r).ι ⟨c⟩ ≫ OFl_to_OGr_large Q m r hTwo hSymm hNondeg) :=
        Category.assoc _ _ _
    _ = pt ≫ (Spec.map (CommRingCat.ofHom (MvPolynomial.C : ChartRing Q c.ι →+* FlagChartRing Q c)) ≫
          (OGrGlueData Q r).ι ⟨c.ι⟩) :=
        congrArg (pt ≫ ·) (OFl_to_OGr_large_chart Q m r hTwo hSymm hNondeg c)
    _ = (pt ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.C : ChartRing Q c.ι →+* FlagChartRing Q c))) ≫
          (OGrGlueData Q r).ι ⟨c.ι⟩ :=
        (Category.assoc _ _ _).symm
    _ = pt_base ≫ (OGrGlueData Q r).ι ⟨c.ι⟩ :=
        congrArg (· ≫ (OGrGlueData Q r).ι ⟨c.ι⟩) hpt

/-- **PROVED COMPATIBILITY:** the concrete flag `span(e₀) ⊂ span(e₀, e₁)` projects via
`q : OFl(1, 2; ℚ⁷) ⟶ OGr(2, ℚ⁷)` directly to `OGr27_global_origin`! -/
theorem OFl12_7_origin_proj_large :
    OFl12_7_origin ≫ OFl12_7_q = OGr27_global_origin :=
  OFl_chart_point_proj_large Q7 1 2 two_isUnit_rat Q7_isSymm Q7_det_isUnit c012
    (Spec.map (CommRingCat.ofHom OFl12_7_origin_ringHom))
    (Spec.map (CommRingCat.ofHom OGr27_origin_point.toRingHom))
    (by
      rw [← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      exact liftFlagChartRing_comp_C Q7 c012 OGr27_origin_point.toRingHom !![1, 0])

end KPOrth.OFl

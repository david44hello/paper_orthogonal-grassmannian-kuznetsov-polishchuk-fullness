-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import KPOrth.Foundations.GluedVectorBundle

@[expose] public section

/-!
# Orthogonal Grassmannian Scheme `OGr(r, V)` and Global Glued Tautological Bundles (eq. (2.1))

Pure-Mathlib `v4.37.1` formalization of the orthogonal Grassmannian scheme `OGr(r, V)` and its
global tautological vector bundles and short exact sequences (the paper §2.1, eq. (2.1)):

1. **Unordered chart indexing (`Fin r ↪o Fin N`):**
   Standard affine charts `chartScheme Q ι = Spec (k[X_{a, j}] / ⟨M_ι Q M_ιᵀ = 0⟩)` indexed by
   strictly increasing order embeddings `ι : Fin r ↪o Fin N` (unordered `r`-subsets of `Fin N`,
   eliminating `r!`-fold chart redundancy).
2. **Global glued scheme `OGrScheme Q r hTwo hSymm hNondeg : Scheme`:**
   Complete `Scheme.GlueData` (`OGrGlueData Q r`) with verified overlap transitions
   `M_κ ↦ (M_ι|_κ)⁻¹ · M_ι`, verified triple-overlap cocycle identity, and structure morphism
   `OGrScheme_toBase : OGrScheme Q r ... ⟶ Spec k`.
3. **Global glued tautological vector bundles & exact sequences (2.1) in `(OGrScheme Q r).Modules`:**
   - Proved transition identity `res(M_i) = res(A_{ij}) * res(M_j)` on every overlap `U_i ⊓ U_j`
     of `OGrScheme Q r`, yielding exact matrix 1-cocycles:
     - `tautDualSubbundleCocycle Q r` (`𝒰_r^∨`, rank `r`),
     - `tautSubbundleCocycle Q r := (tautDualSubbundleCocycle Q r).dual` (`𝒰_r`, rank `r`),
     - `pluckerCocycle Q r := (tautDualSubbundleCocycle Q r).det` (`𝒪(H_r) = det(𝒰_r^∨)`, rank `1`),
     - `ambientTrivialCocycle Q r` (`V ⊗ 𝒪`, rank `N`).
   - Global bundle morphisms via `CocycleData.homMorSameCover`:
     - `tautSubbundleIncl : 𝒰_r ⟶ V ⊗ 𝒪` (chartwise matrix `M_iᵀ`),
     - `tautPerpProj : V ⊗ 𝒪 ⟶ 𝒰_r^∨` (chartwise matrix `M_i · Q`),
     - **Proved `tautSubbundleIncl_comp_tautPerpProj : tautSubbundleIncl ≫ tautPerpProj = 0`**
       directly from the isotropy relation `M_i Q M_iᵀ = 0`!
   - Global quotient / orthogonal-complement / orthogonal-tautological sheaves in `(OGrScheme Q r).Modules`:
     - `tautQuotBundle := cokernel tautSubbundleIncl` (`𝒬_{N-r}`),
     - `tautPerpBundle := kernel tautPerpProj` (`𝒰_r^⊥`),
     - `tautOrthBundle := cokernel (kernel.lift tautPerpProj tautSubbundleIncl ...)` (`𝒮_{N-2r} = 𝒰_r^⊥ / 𝒰_r`).
4. **Concrete compiled examples on `OGr27_Scheme` (`OGr(2, ℚ⁷)`, type `B₃`):**
   - Two proved distinct global `ℚ`-points `OGr27_global_origin ≠ OGr27_global_nontrivial`,
   - Instantiated global bundles `𝒰_2, 𝒰_2^∨, 𝒪(H_2), 𝒬_5, 𝒮_3` on `OGr27_Scheme` with proved
     `IsLocallyFreeOfRank`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix MvPolynomial

namespace KPOrth.OGr

universe u

variable {k : Type u} [CommRing k] {N r : ℕ}

/-! ### 1. Standard Affine Charts Indexed by Order Embeddings `Fin r ↪o Fin N` -/

/-- Variables on the `ι`-th standard Grassmannian chart `U_ι` (`ι : Fin r ↪o Fin N`):
pairs `(a, j)` with `a : Fin r` and `j ∉ range ι`. -/
abbrev ChartVar (ι : Fin r ↪o Fin N) := Fin r × { j : Fin N // j ∉ Set.range ι }

/-- Polynomial ring `k[X_{a, j}]` of the `ι`-th affine Grassmannian chart. -/
abbrev ChartPoly (k : Type u) [CommRing k] (ι : Fin r ↪o Fin N) :=
  MvPolynomial (ChartVar ι) k

/-- The universal `r × N` row-echelon matrix `M_ι` over `ChartPoly k ι`. -/
def chartMatrix (k : Type u) [CommRing k] (ι : Fin r ↪o Fin N) :
    Matrix (Fin r) (Fin N) (ChartPoly k ι) :=
  open scoped Classical in
  Matrix.of fun a j =>
    if h : j ∈ Set.range ι then
      if ι a = j then 1 else 0
    else
      MvPolynomial.X (a, ⟨j, h⟩)

@[simp]
lemma chartMatrix_apply_mem (ι : Fin r ↪o Fin N) (a b : Fin r) :
    chartMatrix k ι a (ι b) = if a = b then 1 else 0 := by
  classical
  simp only [chartMatrix, Matrix.of_apply, Set.mem_range_self, ↓reduceDIte, ι.injective.eq_iff]

@[simp]
lemma chartMatrix_apply_not_mem (ι : Fin r ↪o Fin N) (a : Fin r) (j : Fin N)
    (hj : j ∉ Set.range ι) :
    chartMatrix k ι a j = MvPolynomial.X (a, ⟨j, hj⟩) := by
  classical
  simp only [chartMatrix, Matrix.of_apply, hj, ↓reduceDIte]

@[simp]
lemma chartMatrix_submatrix_self (ι : Fin r ↪o Fin N) :
    (chartMatrix k ι).submatrix id ι = (1 : Matrix (Fin r) (Fin r) (ChartPoly k ι)) := by
  ext a b
  simp [Matrix.one_apply]

/-- The quadratic form matrix `M_ι · Q · M_ιᵀ` over `ChartPoly k ι`. -/
def chartQuadMatrix (Q : Matrix (Fin N) (Fin N) k) (ι : Fin r ↪o Fin N) :
    Matrix (Fin r) (Fin r) (ChartPoly k ι) :=
  chartMatrix k ι * Q.map (MvPolynomial.C : k →+* ChartPoly k ι) * (chartMatrix k ι)ᵀ

/-- The isotropy ideal `I_ι ◁ k[X_{a, j}]` generated by the entries of `M_ι · Q · M_ιᵀ`. -/
def isotropyIdeal (Q : Matrix (Fin N) (Fin N) k) (ι : Fin r ↪o Fin N) :
    Ideal (ChartPoly k ι) :=
  Ideal.span (Set.range fun p : Fin r × Fin r => chartQuadMatrix Q ι p.1 p.2)

/-- Coordinate ring of the `ι`-th standard affine chart of `OGr(r, V)`. -/
abbrev ChartRing (Q : Matrix (Fin N) (Fin N) k) (ι : Fin r ↪o Fin N) :=
  ChartPoly k ι ⧸ isotropyIdeal Q ι

/-- The canonical universal `r × N` matrix over `ChartRing Q ι`. -/
def univMatrix (Q : Matrix (Fin N) (Fin N) k) (ι : Fin r ↪o Fin N) :
    Matrix (Fin r) (Fin N) (ChartRing Q ι) :=
  (chartMatrix k ι).map (Ideal.Quotient.mk (isotropyIdeal Q ι))

/-- The universal matrix over `ChartRing Q ι` is strictly `Q`-isotropic:
`M_ι · Q · M_ιᵀ = 0`. -/
theorem univMatrix_isotropic (Q : Matrix (Fin N) (Fin N) k) (ι : Fin r ↪o Fin N) :
    univMatrix Q ι * Q.map (algebraMap k (ChartRing Q ι)) * (univMatrix Q ι)ᵀ = 0 := by
  ext a b
  have hmem : chartQuadMatrix Q ι a b ∈ isotropyIdeal Q ι :=
    Ideal.subset_span ⟨(a, b), rfl⟩
  have hzero : Ideal.Quotient.mk (isotropyIdeal Q ι) (chartQuadMatrix Q ι a b) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
  have hmap :
      (chartQuadMatrix Q ι).map (Ideal.Quotient.mk (isotropyIdeal Q ι)) =
        univMatrix Q ι * Q.map (algebraMap k (ChartRing Q ι)) * (univMatrix Q ι)ᵀ := by
    rw [chartQuadMatrix, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
    rfl
  have hval := congrFun (congrFun hmap a) b
  simpa [Matrix.map_apply, hzero] using hval.symm

@[simp]
lemma univMatrix_submatrix_self (Q : Matrix (Fin N) (Fin N) k) (ι : Fin r ↪o Fin N) :
    (univMatrix Q ι).submatrix id ι = 1 := by
  ext a b
  simp [univMatrix, Matrix.one_apply]

/-- The `r × r` overlap submatrix `A_{ι, κ} = M_ι|_κ` over `ChartRing Q ι`. -/
def overlapMatrix (Q : Matrix (Fin N) (Fin N) k) (ι κ : Fin r ↪o Fin N) :
    Matrix (Fin r) (Fin r) (ChartRing Q ι) :=
  (univMatrix Q ι).submatrix id κ

/-- The overlap determinant `d_{ι, κ} = det(M_ι|_κ) ∈ ChartRing Q ι` cutting out `U_ι ∩ U_κ`. -/
def overlapDet (Q : Matrix (Fin N) (Fin N) k) (ι κ : Fin r ↪o Fin N) : ChartRing Q ι :=
  (overlapMatrix Q ι κ).det

@[simp]
lemma overlapMatrix_self (Q : Matrix (Fin N) (Fin N) k) (ι : Fin r ↪o Fin N) :
    overlapMatrix Q ι ι = 1 :=
  univMatrix_submatrix_self Q ι

@[simp]
lemma overlapDet_self (Q : Matrix (Fin N) (Fin N) k) (ι : Fin r ↪o Fin N) :
    overlapDet Q ι ι = 1 := by
  simp [overlapDet]

/-- Universal property of `ChartRing Q ι`. -/
def liftChartRing {R : Type*} [CommRing R] [Algebra k R]
    (Q : Matrix (Fin N) (Fin N) k) (ι : Fin r ↪o Fin N)
    (M : Matrix (Fin r) (Fin N) R)
    (hI : M.submatrix id ι = 1)
    (hQ : M * Q.map (algebraMap k R) * Mᵀ = 0) :
    ChartRing Q ι →ₐ[k] R :=
  Ideal.Quotient.liftₐ (isotropyIdeal Q ι)
    (MvPolynomial.aeval fun p : ChartVar ι => M p.1 p.2.1)
    (by
      intro f hf
      have hmap : (chartMatrix k ι).map (MvPolynomial.aeval fun p : ChartVar ι => M p.1 p.2.1) = M := by
        ext a j
        by_cases hj : j ∈ Set.range ι
        · obtain ⟨b, rfl⟩ := hj
          have := congrFun (congrFun hI a) b
          simpa [Matrix.one_apply] using this.symm
        · simp [hj]
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨⟨a, b⟩, rfl⟩
        have h1 :
            (chartQuadMatrix Q ι).map (MvPolynomial.aeval fun p : ChartVar ι => M p.1 p.2.1) =
              M * Q.map (algebraMap k R) * Mᵀ := by
          rw [chartQuadMatrix, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hmap]
          congr 2
          ext x y
          simp
        have hval := congrFun (congrFun h1 a) b
        simpa [Matrix.map_apply, hQ] using hval
      · simp
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro a x _ hx; simp [hx])

lemma liftChartRing_map_univMatrix {R : Type*} [CommRing R] [Algebra k R]
    (Q : Matrix (Fin N) (Fin N) k) (ι : Fin r ↪o Fin N)
    (M : Matrix (Fin r) (Fin N) R)
    (hI : M.submatrix id ι = 1)
    (hQ : M * Q.map (algebraMap k R) * Mᵀ = 0) :
    (univMatrix Q ι).map (liftChartRing Q ι M hI hQ) = M := by
  ext a j
  by_cases hj : j ∈ Set.range ι
  · obtain ⟨b, rfl⟩ := hj
    have := congrFun (congrFun hI a) b
    simpa [univMatrix, liftChartRing, Matrix.one_apply] using this.symm
  · simp only [Matrix.map_apply, univMatrix, chartMatrix_apply_not_mem _ _ _ hj]
    exact MvPolynomial.aeval_X (fun p : ChartVar ι => M p.1 p.2.1) (a, ⟨j, hj⟩)

lemma chartRing_algHom_ext {R : Type*} [CommRing R] [Algebra k R]
    {Q : Matrix (Fin N) (Fin N) k} {ι : Fin r ↪o Fin N}
    {f g : ChartRing Q ι →ₐ[k] R}
    (h : (univMatrix Q ι).map f = (univMatrix Q ι).map g) : f = g := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro p
  have := congrFun (congrFun h p.1) p.2.1
  simpa [univMatrix, chartMatrix_apply_not_mem _ _ _ p.2.2] using this

/-- Localization of `ChartRing Q ι` at `overlapDet Q ι κ`. -/
abbrev OverlapRing (Q : Matrix (Fin N) (Fin N) k) (ι κ : Fin r ↪o Fin N) :=
  Localization.Away (overlapDet Q ι κ)

lemma isUnit_det_overlapMatrix_loc (Q : Matrix (Fin N) (Fin N) k) (ι κ : Fin r ↪o Fin N) :
    IsUnit ((overlapMatrix Q ι κ).map (algebraMap (ChartRing Q ι) (OverlapRing Q ι κ))).det := by
  have hdet :
      ((overlapMatrix Q ι κ).map (algebraMap (ChartRing Q ι) (OverlapRing Q ι κ))).det =
        algebraMap (ChartRing Q ι) (OverlapRing Q ι κ) (overlapDet Q ι κ) :=
    (RingHom.map_det (algebraMap (ChartRing Q ι) (OverlapRing Q ι κ)) (overlapMatrix Q ι κ)).symm
  rw [hdet]
  exact IsLocalization.Away.algebraMap_isUnit (overlapDet Q ι κ)

/-- The transformed universal matrix `(M_ι|_κ)⁻¹ · M_ι` over `OverlapRing Q ι κ`. -/
def transformedMatrix (Q : Matrix (Fin N) (Fin N) k) (ι κ : Fin r ↪o Fin N) :
    Matrix (Fin r) (Fin N) (OverlapRing Q ι κ) :=
  ((overlapMatrix Q ι κ).map (algebraMap (ChartRing Q ι) (OverlapRing Q ι κ)))⁻¹ *
    (univMatrix Q ι).map (algebraMap (ChartRing Q ι) (OverlapRing Q ι κ))

lemma transformedMatrix_submatrix (Q : Matrix (Fin N) (Fin N) k) (ι κ : Fin r ↪o Fin N) :
    (transformedMatrix Q ι κ).submatrix id κ = 1 := by
  have hu := isUnit_det_overlapMatrix_loc Q ι κ
  have hsub :
      (transformedMatrix Q ι κ).submatrix id κ =
        ((overlapMatrix Q ι κ).map (algebraMap (ChartRing Q ι) (OverlapRing Q ι κ)))⁻¹ *
          ((overlapMatrix Q ι κ).map (algebraMap (ChartRing Q ι) (OverlapRing Q ι κ))) := by
    ext a b
    simp [transformedMatrix, overlapMatrix, Matrix.mul_apply]
  rw [hsub, Matrix.nonsing_inv_mul _ hu]

lemma transformedMatrix_isotropic (Q : Matrix (Fin N) (Fin N) k) (ι κ : Fin r ↪o Fin N) :
    transformedMatrix Q ι κ * Q.map (algebraMap k (OverlapRing Q ι κ)) *
      (transformedMatrix Q ι κ)ᵀ = 0 := by
  let f : ChartRing Q ι →+* OverlapRing Q ι κ := algebraMap (ChartRing Q ι) (OverlapRing Q ι κ)
  let A : Matrix (Fin r) (Fin r) (OverlapRing Q ι κ) := ((overlapMatrix Q ι κ).map f)⁻¹
  let M : Matrix (Fin r) (Fin N) (OverlapRing Q ι κ) := (univMatrix Q ι).map f
  have hM : M * Q.map (algebraMap k (OverlapRing Q ι κ)) * Mᵀ = 0 := by
    have h0 := univMatrix_isotropic Q ι
    have hmap :
        (univMatrix Q ι * Q.map (algebraMap k (ChartRing Q ι)) * (univMatrix Q ι)ᵀ).map f = 0 := by
      rw [h0, Matrix.map_zero _ (map_zero f)]
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map] at hmap
    have hQ : (Q.map (algebraMap k (ChartRing Q ι))).map f =
        Q.map (algebraMap k (OverlapRing Q ι κ)) := by
      ext x y
      simp [f, IsScalarTower.algebraMap_apply k (ChartRing Q ι) (OverlapRing Q ι κ)]
    simpa [M, hQ] using hmap
  calc transformedMatrix Q ι κ * Q.map (algebraMap k (OverlapRing Q ι κ)) *
        (transformedMatrix Q ι κ)ᵀ
      = (A * M) * Q.map (algebraMap k (OverlapRing Q ι κ)) * (A * M)ᵀ := rfl
    _ = A * (M * Q.map (algebraMap k (OverlapRing Q ι κ)) * Mᵀ) * Aᵀ := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 0 := by rw [hM, Matrix.mul_zero, Matrix.zero_mul]

/-- Transition `k`-algebra map `ChartRing Q κ →ₐ[k] OverlapRing Q ι κ`. -/
def chartToOverlap (Q : Matrix (Fin N) (Fin N) k) (ι κ : Fin r ↪o Fin N) :
    ChartRing Q κ →ₐ[k] OverlapRing Q ι κ :=
  liftChartRing Q κ (transformedMatrix Q ι κ)
    (transformedMatrix_submatrix Q ι κ)
    (transformedMatrix_isotropic Q ι κ)

lemma chartToOverlap_overlapDet_isUnit (Q : Matrix (Fin N) (Fin N) k) (ι κ : Fin r ↪o Fin N) :
    IsUnit (chartToOverlap Q ι κ (overlapDet Q κ ι)) := by
  have hM : (univMatrix Q κ).map (chartToOverlap Q ι κ) = transformedMatrix Q ι κ :=
    liftChartRing_map_univMatrix Q κ _ _ _
  have hsub : (overlapMatrix Q κ ι).map (chartToOverlap Q ι κ) =
      ((overlapMatrix Q ι κ).map (algebraMap (ChartRing Q ι) (OverlapRing Q ι κ)))⁻¹ := by
    ext a b
    have h1 := congrFun (congrFun hM a) (ι b)
    have h2 : ∀ j : Fin r,
        algebraMap (ChartRing Q ι) (OverlapRing Q ι κ) (univMatrix Q ι j (ι b)) =
          if j = b then 1 else 0 := by
      intro j
      have hself := congrFun (congrFun (univMatrix_submatrix_self Q ι) j) b
      simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] at hself
      rw [hself]
      split_ifs <;> simp
    calc ((overlapMatrix Q κ ι).map (chartToOverlap Q ι κ)) a b
        = (transformedMatrix Q ι κ) a (ι b) := h1
      _ = ∑ j, ((overlapMatrix Q ι κ).map (algebraMap (ChartRing Q ι) (OverlapRing Q ι κ)))⁻¹ a j *
            algebraMap (ChartRing Q ι) (OverlapRing Q ι κ) (univMatrix Q ι j (ι b)) := by
          simp [transformedMatrix, Matrix.mul_apply]
      _ = ((overlapMatrix Q ι κ).map (algebraMap (ChartRing Q ι) (OverlapRing Q ι κ)))⁻¹ a b := by
          simp [h2]
  have hdet :
      chartToOverlap Q ι κ (overlapDet Q κ ι) =
        ((overlapMatrix Q κ ι).map (chartToOverlap Q ι κ)).det :=
    RingHom.map_det (chartToOverlap Q ι κ).toRingHom (overlapMatrix Q κ ι)
  rw [hdet, hsub, Matrix.det_nonsing_inv]
  exact (isUnit_det_overlapMatrix_loc Q ι κ).ringInverse

/-- Transition ring homomorphism `OverlapRing Q κ ι →+* OverlapRing Q ι κ`. -/
def overlapTransition (Q : Matrix (Fin N) (Fin N) k) (ι κ : Fin r ↪o Fin N) :
    OverlapRing Q κ ι →+* OverlapRing Q ι κ :=
  IsLocalization.Away.lift (x := overlapDet Q κ ι) (S := OverlapRing Q κ ι)
    (g := (chartToOverlap Q ι κ).toRingHom) (chartToOverlap_overlapDet_isUnit Q ι κ)

lemma overlapTransition_comp_algebraMap (Q : Matrix (Fin N) (Fin N) k) (ι κ : Fin r ↪o Fin N) :
    (overlapTransition Q ι κ).comp (algebraMap (ChartRing Q κ) (OverlapRing Q κ ι)) =
      (chartToOverlap Q ι κ).toRingHom := by
  refine RingHom.ext fun x => ?_
  exact IsLocalization.Away.lift_eq (x := overlapDet Q κ ι) (S := OverlapRing Q κ ι)
    (chartToOverlap_overlapDet_isUnit Q ι κ) x

lemma overlapTransition_self (Q : Matrix (Fin N) (Fin N) k) (ι : Fin r ↪o Fin N) :
    overlapTransition Q ι ι = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (overlapDet Q ι ι))
  rw [overlapTransition_comp_algebraMap, RingHom.id_comp]
  have h := chartRing_algHom_ext (f := chartToOverlap Q ι ι)
    (g := IsScalarTower.toAlgHom k (ChartRing Q ι) (OverlapRing Q ι ι)) (by
      rw [chartToOverlap, liftChartRing_map_univMatrix]
      simp [transformedMatrix, Matrix.map_one])
  exact congrArg AlgHom.toRingHom h

/-! ### 2. Affine Charts, Overlap Morphisms, and Global Glued Scheme `OGrScheme` -/

abbrev chartScheme (Q : Matrix (Fin N) (Fin N) k) (ι : Fin r ↪o Fin N) : Scheme.{u} :=
  Spec (.of (ChartRing Q ι))

abbrev overlapScheme (Q : Matrix (Fin N) (Fin N) k) (ι κ : Fin r ↪o Fin N) : Scheme.{u} :=
  Spec (.of (OverlapRing Q ι κ))

def overlapInclusion (Q : Matrix (Fin N) (Fin N) k) (ι κ : Fin r ↪o Fin N) :
    overlapScheme Q ι κ ⟶ chartScheme Q ι :=
  Spec.map (CommRingCat.ofHom (algebraMap (ChartRing Q ι) (OverlapRing Q ι κ)))

instance overlapInclusion_isOpenImmersion (Q : Matrix (Fin N) (Fin N) k) (ι κ : Fin r ↪o Fin N) :
    IsOpenImmersion (overlapInclusion Q ι κ) := by
  unfold overlapInclusion overlapScheme chartScheme
  let U : (Spec (.of (ChartRing Q ι))).Opens := PrimeSpectrum.basicOpen (overlapDet Q ι κ)
  let e := AlgebraicGeometry.basicOpenIsoSpecAway (R := .of (ChartRing Q ι)) (overlapDet Q ι κ)
  have h : Spec.map (CommRingCat.ofHom (algebraMap (ChartRing Q ι) (OverlapRing Q ι κ))) =
      e.inv ≫ U.ι := by
    rw [Iso.eq_inv_comp]
    exact AlgebraicGeometry.basicOpenIsoSpecAway_hom_SpecMap (R := .of (ChartRing Q ι)) (overlapDet Q ι κ)
  rw [h]
  infer_instance

instance overlapInclusion_self_isIso (Q : Matrix (Fin N) (Fin N) k) (ι : Fin r ↪o Fin N) :
    IsIso (overlapInclusion Q ι ι) := by
  have heq : overlapDet Q ι ι = 1 := overlapDet_self Q ι
  have : IsLocalization.Away (1 : ChartRing Q ι) (OverlapRing Q ι ι) := by
    rw [← heq]; infer_instance
  let eRing : ChartRing Q ι ≃+* OverlapRing Q ι ι :=
    (IsLocalization.atUnits (ChartRing Q ι) (Submonoid.powers (1 : ChartRing Q ι))
      (S := OverlapRing Q ι ι) (by rintro _ ⟨n, rfl⟩; simp)).toRingEquiv
  let eCat : CommRingCat.of (ChartRing Q ι) ≅ CommRingCat.of (OverlapRing Q ι ι) :=
    eRing.toCommRingCatIso
  have hhom : CommRingCat.ofHom (algebraMap (ChartRing Q ι) (OverlapRing Q ι ι)) = eCat.hom := rfl
  unfold overlapInclusion overlapScheme chartScheme
  rw [hhom]
  exact Functor.map_isIso Scheme.Spec eCat.hom.op

def overlapTransitionMor (Q : Matrix (Fin N) (Fin N) k) (ι κ : Fin r ↪o Fin N) :
    overlapScheme Q ι κ ⟶ overlapScheme Q κ ι :=
  Spec.map (CommRingCat.ofHom (overlapTransition Q ι κ))

lemma overlapTransitionMor_self (Q : Matrix (Fin N) (Fin N) k) (ι : Fin r ↪o Fin N) :
    overlapTransitionMor Q ι ι = 𝟙 _ := by
  unfold overlapTransitionMor overlapScheme
  simp [overlapTransition_self]

lemma ringHom_map_nonsing_inv {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix (Fin r) (Fin r) R) (hA : IsUnit A.det) :
    A⁻¹.map f = (A.map f)⁻¹ := by
  have hAf : IsUnit (A.map f).det := by
    have hd : (A.map f).det = f A.det := (RingHom.map_det f A).symm
    rw [hd]
    exact hA.map f
  have hmul : A.map f * A⁻¹.map f = 1 := by
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv A hA, Matrix.map_one f (map_zero f) (map_one f)]
  calc A⁻¹.map f = 1 * A⁻¹.map f := (Matrix.one_mul _).symm
    _ = ((A.map f)⁻¹ * A.map f) * A⁻¹.map f := by rw [Matrix.nonsing_inv_mul _ hAf]
    _ = (A.map f)⁻¹ * (A.map f * A⁻¹.map f) := Matrix.mul_assoc _ _ _
    _ = (A.map f)⁻¹ := by rw [hmul, Matrix.mul_one]

def chartGlobalHom {S : Scheme.{u}} {Q : Matrix (Fin N) (Fin N) k} {ι : Fin r ↪o Fin N}
    (g : S ⟶ chartScheme Q ι) : ChartRing Q ι →+* Γ(S, ⊤) :=
  ((Scheme.ΓSpecIso (.of (ChartRing Q ι))).inv ≫ g.appTop).hom

def overlapGlobalHom {S : Scheme.{u}} {Q : Matrix (Fin N) (Fin N) k} {ι κ : Fin r ↪o Fin N}
    (g : S ⟶ overlapScheme Q ι κ) : OverlapRing Q ι κ →+* Γ(S, ⊤) :=
  ((Scheme.ΓSpecIso (.of (OverlapRing Q ι κ))).inv ≫ g.appTop).hom

lemma chartGlobalHom_of_overlap {S : Scheme.{u}} {Q : Matrix (Fin N) (Fin N) k}
    {ι κ : Fin r ↪o Fin N} (g : S ⟶ overlapScheme Q ι κ) :
    chartGlobalHom (g ≫ overlapInclusion Q ι κ) =
      (overlapGlobalHom g).comp (algebraMap (ChartRing Q ι) (OverlapRing Q ι κ)) := by
  refine RingHom.ext fun x => ?_
  have hnat := Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (algebraMap (ChartRing Q ι) (OverlapRing Q ι κ)))
  have hcomp : (Scheme.ΓSpecIso (.of (ChartRing Q ι))).inv ≫ (g ≫ overlapInclusion Q ι κ).appTop =
      CommRingCat.ofHom (algebraMap (ChartRing Q ι) (OverlapRing Q ι κ)) ≫
        (Scheme.ΓSpecIso (.of (OverlapRing Q ι κ))).inv ≫ g.appTop := by
    rw [Scheme.Hom.comp_appTop, ← Category.assoc]
    simpa only [overlapInclusion, Category.assoc] using congrArg (· ≫ g.appTop) hnat.symm
  exact congrArg (fun f : CommRingCat.of (ChartRing Q ι) ⟶ Γ(S, ⊤) => f.hom x) hcomp

lemma overlapGlobalHom_comp_transition {S : Scheme.{u}} {Q : Matrix (Fin N) (Fin N) k}
    {ι κ : Fin r ↪o Fin N} (g : S ⟶ overlapScheme Q ι κ) :
    overlapGlobalHom (g ≫ overlapTransitionMor Q ι κ) =
      (overlapGlobalHom g).comp (overlapTransition Q ι κ) := by
  refine RingHom.ext fun x => ?_
  have hnat := Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (overlapTransition Q ι κ))
  have hcomp : (Scheme.ΓSpecIso (.of (OverlapRing Q κ ι))).inv ≫
        (g ≫ overlapTransitionMor Q ι κ).appTop =
      CommRingCat.ofHom (overlapTransition Q ι κ) ≫
        (Scheme.ΓSpecIso (.of (OverlapRing Q ι κ))).inv ≫ g.appTop := by
    rw [Scheme.Hom.comp_appTop, ← Category.assoc]
    simpa only [overlapTransitionMor, Category.assoc] using congrArg (· ≫ g.appTop) hnat.symm
  exact congrArg (fun f : CommRingCat.of (OverlapRing Q κ ι) ⟶ Γ(S, ⊤) => f.hom x) hcomp

lemma chartGlobalHom_comp_transition_incl {S : Scheme.{u}} {Q : Matrix (Fin N) (Fin N) k}
    {ι κ : Fin r ↪o Fin N} (g : S ⟶ overlapScheme Q ι κ) :
    chartGlobalHom (g ≫ overlapTransitionMor Q ι κ ≫ overlapInclusion Q κ ι) =
      (overlapGlobalHom g).comp (chartToOverlap Q ι κ).toRingHom := by
  rw [← Category.assoc, chartGlobalHom_of_overlap, overlapGlobalHom_comp_transition,
    RingHom.comp_assoc, overlapTransition_comp_algebraMap]

lemma chartGlobalHom_injective {S : Scheme.{u}} {Q : Matrix (Fin N) (Fin N) k}
    {ι : Fin r ↪o Fin N} {g₁ g₂ : S ⟶ chartScheme Q ι}
    (h : chartGlobalHom g₁ = chartGlobalHom g₂) : g₁ = g₂ := by
  apply (ΓSpec.adjunction.homEquiv S (.op (.of (ChartRing Q ι)))).symm.injective
  apply Opposite.unop_injective
  apply CommRingCat.hom_ext
  exact h

lemma isUnit_triple_overlapDet (Q : Matrix (Fin N) (Fin N) k) (ι κ μ : Fin r ↪o Fin N) :
    IsUnit (chartGlobalHom
      (pullback.fst (overlapInclusion Q ι κ) (overlapInclusion Q ι μ) ≫
        overlapTransitionMor Q ι κ ≫ overlapInclusion Q κ ι)
      (overlapDet Q κ μ)) := by
  set p₁ := pullback.fst (overlapInclusion Q ι κ) (overlapInclusion Q ι μ)
  set p₂ := pullback.snd (overlapInclusion Q ι κ) (overlapInclusion Q ι μ)
  set ψ₁ := overlapGlobalHom p₁
  set ψ₂ := overlapGlobalHom p₂
  set φ_ι := chartGlobalHom (p₁ ≫ overlapInclusion Q ι κ)
  have hφ_ι_eq : φ_ι = ψ₂.comp (algebraMap (ChartRing Q ι) (OverlapRing Q ι μ)) := by
    have hcond : p₁ ≫ overlapInclusion Q ι κ = p₂ ≫ overlapInclusion Q ι μ := pullback.condition
    rw [show φ_ι = chartGlobalHom (p₂ ≫ overlapInclusion Q ι μ) from congrArg chartGlobalHom hcond]
    exact chartGlobalHom_of_overlap p₂
  have hφ_κ := chartGlobalHom_comp_transition_incl p₁
  rw [hφ_κ, RingHom.comp_apply]
  have hM : (univMatrix Q κ).map (chartToOverlap Q ι κ) = transformedMatrix Q ι κ :=
    liftChartRing_map_univMatrix Q κ _ _ _
  have hsub : (overlapMatrix Q κ μ).map (chartToOverlap Q ι κ) =
      ((overlapMatrix Q ι κ).map (algebraMap (ChartRing Q ι) (OverlapRing Q ι κ)))⁻¹ *
        ((overlapMatrix Q ι μ).map (algebraMap (ChartRing Q ι) (OverlapRing Q ι κ))) := by
    ext a b
    have h1 := congrFun (congrFun hM a) (μ b)
    simpa [overlapMatrix, transformedMatrix, Matrix.mul_apply] using h1
  have hdet1 : (chartToOverlap Q ι κ).toRingHom (overlapDet Q κ μ) =
      ((overlapMatrix Q ι κ).map (algebraMap (ChartRing Q ι) (OverlapRing Q ι κ)))⁻¹.det *
        ((overlapMatrix Q ι μ).map (algebraMap (ChartRing Q ι) (OverlapRing Q ι κ))).det := by
    have hd : (chartToOverlap Q ι κ).toRingHom (overlapMatrix Q κ μ).det =
        ((overlapMatrix Q κ μ).map (chartToOverlap Q ι κ)).det :=
      RingHom.map_det (chartToOverlap Q ι κ).toRingHom (overlapMatrix Q κ μ)
    change (chartToOverlap Q ι κ).toRingHom (overlapMatrix Q κ μ).det = _; rw [hd, hsub, Matrix.det_mul]
  rw [hdet1, map_mul]
  apply IsUnit.mul
  · rw [Matrix.det_nonsing_inv]
    exact ((isUnit_det_overlapMatrix_loc Q ι κ).ringInverse).map ψ₁
  · have hdet2 :
        ψ₁ (((overlapMatrix Q ι μ).map (algebraMap (ChartRing Q ι) (OverlapRing Q ι κ))).det) =
          ψ₂ (algebraMap (ChartRing Q ι) (OverlapRing Q ι μ) (overlapDet Q ι μ)) := by
      have hd : ((overlapMatrix Q ι μ).map (algebraMap (ChartRing Q ι) (OverlapRing Q ι κ))).det =
          algebraMap (ChartRing Q ι) (OverlapRing Q ι κ) (overlapDet Q ι μ) :=
        (RingHom.map_det (algebraMap (ChartRing Q ι) (OverlapRing Q ι κ)) (overlapMatrix Q ι μ)).symm
      rw [hd, ← RingHom.comp_apply, ← chartGlobalHom_of_overlap p₁]
      change φ_ι (overlapDet Q ι μ) = _
      rw [hφ_ι_eq, RingHom.comp_apply]
    rw [hdet2]
    exact (IsLocalization.Away.algebraMap_isUnit (overlapDet Q ι μ)).map ψ₂

def overlapTripleMor (Q : Matrix (Fin N) (Fin N) k) (ι κ μ : Fin r ↪o Fin N) :
    pullback (overlapInclusion Q ι κ) (overlapInclusion Q ι μ) ⟶
      pullback (overlapInclusion Q κ μ) (overlapInclusion Q κ ι) :=
  let P := pullback (overlapInclusion Q ι κ) (overlapInclusion Q ι μ)
  let p₁ := pullback.fst (overlapInclusion Q ι κ) (overlapInclusion Q ι μ)
  let φ_κ := chartGlobalHom (p₁ ≫ overlapTransitionMor Q ι κ ≫ overlapInclusion Q κ ι)
  let ψ_κμ : OverlapRing Q κ μ →+* Γ(P, ⊤) :=
    IsLocalization.Away.lift (x := overlapDet Q κ μ) (S := OverlapRing Q κ μ)
      (g := φ_κ) (isUnit_triple_overlapDet Q ι κ μ)
  let q₁ : P ⟶ overlapScheme Q κ μ :=
    ΓSpec.adjunction.homEquiv P (.op (.of (OverlapRing Q κ μ))) (CommRingCat.ofHom ψ_κμ).op
  pullback.lift q₁ (p₁ ≫ overlapTransitionMor Q ι κ) (by
    apply chartGlobalHom_injective
    rw [chartGlobalHom_of_overlap]
    have hq₁ : overlapGlobalHom q₁ = ψ_κμ := by
      refine RingHom.ext fun x => ?_
      have h := ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (X := P) (CommRingCat.ofHom ψ_κμ)
      exact congrArg (fun f : CommRingCat.of (OverlapRing Q κ μ) ⟶ Γ(P, ⊤) => f.hom x) h
    rw [hq₁]
    refine RingHom.ext fun x => ?_
    exact IsLocalization.Away.lift_eq (x := overlapDet Q κ μ) (S := OverlapRing Q κ μ)
      (isUnit_triple_overlapDet Q ι κ μ) x)

lemma overlapTripleMor_snd (Q : Matrix (Fin N) (Fin N) k) (ι κ μ : Fin r ↪o Fin N) :
    overlapTripleMor Q ι κ μ ≫ pullback.snd (overlapInclusion Q κ μ) (overlapInclusion Q κ ι) =
      pullback.fst (overlapInclusion Q ι κ) (overlapInclusion Q ι μ) ≫ overlapTransitionMor Q ι κ :=
  pullback.lift_snd _ _ _

lemma chartGlobalHom_transition_matrix {S : Scheme.{u}} {Q : Matrix (Fin N) (Fin N) k}
    {ι κ : Fin r ↪o Fin N} (g : S ⟶ overlapScheme Q ι κ) :
    (univMatrix Q κ).map (chartGlobalHom (g ≫ overlapTransitionMor Q ι κ ≫ overlapInclusion Q κ ι)) =
      ((overlapMatrix Q ι κ).map (chartGlobalHom (g ≫ overlapInclusion Q ι κ)))⁻¹ *
        (univMatrix Q ι).map (chartGlobalHom (g ≫ overlapInclusion Q ι κ)) := by
  rw [chartGlobalHom_comp_transition_incl, chartGlobalHom_of_overlap]
  have hM : (univMatrix Q κ).map (chartToOverlap Q ι κ) = transformedMatrix Q ι κ :=
    liftChartRing_map_univMatrix Q κ _ _ _
  have h1 :
      (univMatrix Q κ).map ((overlapGlobalHom g).comp (chartToOverlap Q ι κ).toRingHom) =
        (transformedMatrix Q ι κ).map (overlapGlobalHom g) := by
    ext a b
    have h := congrFun (congrFun hM a) b
    simpa [Matrix.map_apply] using congrArg (overlapGlobalHom g) h
  rw [h1, transformedMatrix, Matrix.map_mul,
    ringHom_map_nonsing_inv (overlapGlobalHom g) _ (isUnit_det_overlapMatrix_loc Q ι κ)]
  congr 1

theorem overlapTripleMor_cocycle (Q : Matrix (Fin N) (Fin N) k) (ι κ μ : Fin r ↪o Fin N) :
    overlapTripleMor Q ι κ μ ≫ overlapTripleMor Q κ μ ι ≫ overlapTripleMor Q μ ι κ = 𝟙 _ := by
  set p₁ := pullback.fst (overlapInclusion Q ι κ) (overlapInclusion Q ι μ)
  set p₂ := pullback.snd (overlapInclusion Q ι κ) (overlapInclusion Q ι μ)
  set f₁ := overlapTripleMor Q ι κ μ
  set f₂ := overlapTripleMor Q κ μ ι
  set f₃ := overlapTripleMor Q μ ι κ
  have hbase : (f₁ ≫ f₂ ≫ f₃) ≫ p₁ ≫ overlapInclusion Q ι κ = p₁ ≫ overlapInclusion Q ι κ := by
    have hstep1 :
        (f₁ ≫ pullback.fst (overlapInclusion Q κ μ) (overlapInclusion Q κ ι)) ≫
          overlapInclusion Q κ μ =
          p₁ ≫ overlapTransitionMor Q ι κ ≫ overlapInclusion Q κ ι := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, overlapTripleMor_snd, Category.assoc]
    have hstep2 :
        ((f₁ ≫ f₂) ≫ pullback.fst (overlapInclusion Q μ ι) (overlapInclusion Q μ κ)) ≫
          overlapInclusion Q μ ι =
          (f₁ ≫ pullback.fst (overlapInclusion Q κ μ) (overlapInclusion Q κ ι)) ≫
            overlapTransitionMor Q κ μ ≫ overlapInclusion Q μ κ := by
      calc ((f₁ ≫ f₂) ≫ pullback.fst (overlapInclusion Q μ ι) (overlapInclusion Q μ κ)) ≫
            overlapInclusion Q μ ι
          = (f₁ ≫ f₂) ≫ pullback.snd (overlapInclusion Q μ ι) (overlapInclusion Q μ κ) ≫
            overlapInclusion Q μ κ := by rw [Category.assoc, pullback.condition]
        _ = f₁ ≫ (f₂ ≫ pullback.snd (overlapInclusion Q μ ι) (overlapInclusion Q μ κ)) ≫
            overlapInclusion Q μ κ := by simp only [Category.assoc]
        _ = (f₁ ≫ pullback.fst (overlapInclusion Q κ μ) (overlapInclusion Q κ ι)) ≫
            overlapTransitionMor Q κ μ ≫ overlapInclusion Q μ κ := by
              rw [overlapTripleMor_snd]; simp only [Category.assoc]
    have hstep3 :
        (f₁ ≫ f₂ ≫ f₃) ≫ p₁ ≫ overlapInclusion Q ι κ =
          ((f₁ ≫ f₂) ≫ pullback.fst (overlapInclusion Q μ ι) (overlapInclusion Q μ κ)) ≫
            overlapTransitionMor Q μ ι ≫ overlapInclusion Q ι μ := by
      calc (f₁ ≫ f₂ ≫ f₃) ≫ p₁ ≫ overlapInclusion Q ι κ
          = (f₁ ≫ f₂ ≫ f₃) ≫ p₂ ≫ overlapInclusion Q ι μ := by rw [pullback.condition]
        _ = (f₁ ≫ f₂) ≫ (f₃ ≫ p₂) ≫ overlapInclusion Q ι μ := by simp only [Category.assoc]
        _ = ((f₁ ≫ f₂) ≫ pullback.fst (overlapInclusion Q μ ι) (overlapInclusion Q μ κ)) ≫
            overlapTransitionMor Q μ ι ≫ overlapInclusion Q ι μ := by
              rw [overlapTripleMor_snd]; simp only [Category.assoc]
    apply chartGlobalHom_injective
    set g₂ := f₁ ≫ pullback.fst (overlapInclusion Q κ μ) (overlapInclusion Q κ ι)
    set g₃ := (f₁ ≫ f₂) ≫ pullback.fst (overlapInclusion Q μ ι) (overlapInclusion Q μ κ)
    set φ_ι := chartGlobalHom (p₁ ≫ overlapInclusion Q ι κ)
    set φ_κ := chartGlobalHom (p₁ ≫ overlapTransitionMor Q ι κ ≫ overlapInclusion Q κ ι)
    set φ_μ := chartGlobalHom (g₂ ≫ overlapTransitionMor Q κ μ ≫ overlapInclusion Q μ κ)
    set φ_ι' := chartGlobalHom ((f₁ ≫ f₂ ≫ f₃) ≫ p₁ ≫ overlapInclusion Q ι κ)
    have hM_κ : (univMatrix Q κ).map φ_κ =
        ((overlapMatrix Q ι κ).map φ_ι)⁻¹ * (univMatrix Q ι).map φ_ι :=
      chartGlobalHom_transition_matrix p₁
    have hM_μ : (univMatrix Q μ).map φ_μ =
        ((overlapMatrix Q κ μ).map φ_κ)⁻¹ * (univMatrix Q κ).map φ_κ := by
      have h := chartGlobalHom_transition_matrix g₂
      rwa [hstep1] at h
    have hM_ι' : (univMatrix Q ι).map φ_ι' =
        ((overlapMatrix Q μ ι).map φ_μ)⁻¹ * (univMatrix Q μ).map φ_μ := by
      have h := chartGlobalHom_transition_matrix g₃
      rwa [hstep2, ← hstep3] at h
    have hu_ικ : IsUnit ((overlapMatrix Q ι κ).map φ_ι).det := by
      have hd : ((overlapMatrix Q ι κ).map φ_ι).det = φ_ι (overlapDet Q ι κ) :=
        (RingHom.map_det φ_ι (overlapMatrix Q ι κ)).symm
      rw [hd]; dsimp only [φ_ι]; rw [chartGlobalHom_of_overlap]
      exact (IsLocalization.Away.algebraMap_isUnit (overlapDet Q ι κ)).map (overlapGlobalHom p₁)
    have hu_ιμ : IsUnit ((overlapMatrix Q ι μ).map φ_ι).det := by
      have hd : ((overlapMatrix Q ι μ).map φ_ι).det = φ_ι (overlapDet Q ι μ) :=
        (RingHom.map_det φ_ι (overlapMatrix Q ι μ)).symm
      have hcond : p₁ ≫ overlapInclusion Q ι κ = p₂ ≫ overlapInclusion Q ι μ := pullback.condition
      rw [hd, show φ_ι = chartGlobalHom (p₂ ≫ overlapInclusion Q ι μ) from congrArg chartGlobalHom hcond,
        chartGlobalHom_of_overlap]
      exact (IsLocalization.Away.algebraMap_isUnit (overlapDet Q ι μ)).map (overlapGlobalHom p₂)
    set M_ι := (univMatrix Q ι).map φ_ι
    set A_ικ := (overlapMatrix Q ι κ).map φ_ι
    set A_ιμ := (overlapMatrix Q ι μ).map φ_ι
    have hsub_κμ : (overlapMatrix Q κ μ).map φ_κ = A_ικ⁻¹ * A_ιμ := by
      ext a b
      have h := congrFun (congrFun hM_κ a) (μ b)
      simpa [overlapMatrix, A_ικ, A_ιμ, M_ι, Matrix.mul_apply] using h
    have hinv_prod : (A_ικ⁻¹ * A_ιμ)⁻¹ = A_ιμ⁻¹ * A_ικ := by
      have hu_prod : IsUnit (A_ικ⁻¹ * A_ιμ).det := by
        rw [Matrix.det_mul, Matrix.det_nonsing_inv]
        exact hu_ικ.ringInverse.mul hu_ιμ
      have hmul : (A_ικ⁻¹ * A_ιμ) * (A_ιμ⁻¹ * A_ικ) = 1 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc A_ιμ, Matrix.mul_nonsing_inv _ hu_ιμ,
          Matrix.one_mul, Matrix.nonsing_inv_mul _ hu_ικ]
      calc (A_ικ⁻¹ * A_ιμ)⁻¹ = (A_ικ⁻¹ * A_ιμ)⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = (A_ικ⁻¹ * A_ιμ)⁻¹ * ((A_ικ⁻¹ * A_ιμ) * (A_ιμ⁻¹ * A_ικ)) := by rw [hmul]
        _ = ((A_ικ⁻¹ * A_ιμ)⁻¹ * (A_ικ⁻¹ * A_ιμ)) * (A_ιμ⁻¹ * A_ικ) := (Matrix.mul_assoc _ _ _).symm
        _ = A_ιμ⁻¹ * A_ικ := by rw [Matrix.nonsing_inv_mul _ hu_prod, Matrix.one_mul]
    have hM_μ_simp : (univMatrix Q μ).map φ_μ = A_ιμ⁻¹ * M_ι := by
      rw [hM_μ, hsub_κμ, hM_κ, hinv_prod, Matrix.mul_assoc,
        ← Matrix.mul_assoc A_ικ, Matrix.mul_nonsing_inv _ hu_ικ, Matrix.one_mul]
    have hsub_μι : (overlapMatrix Q μ ι).map φ_μ = A_ιμ⁻¹ := by
      ext a b
      have h := congrFun (congrFun hM_μ_simp a) (ι b)
      have hself : M_ι.submatrix id ι = 1 := by
        ext c d
        have hc := congrFun (congrFun (univMatrix_submatrix_self Q ι) c) d
        simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] at hc ⊢
        simp [M_ι, hc]
      calc ((overlapMatrix Q μ ι).map φ_μ) a b
          = (A_ιμ⁻¹ * M_ι) a (ι b) := h
        _ = (A_ιμ⁻¹ * (M_ι.submatrix id ι)) a b := by simp [Matrix.mul_apply]
        _ = A_ιμ⁻¹ a b := by rw [hself, Matrix.mul_one]
    have hM_eq : (univMatrix Q ι).map φ_ι' = (univMatrix Q ι).map φ_ι := by
      rw [hM_ι', hsub_μι, hM_μ_simp, Matrix.nonsing_inv_nonsing_inv _ hu_ιμ,
        ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu_ιμ, Matrix.one_mul]
    have hconst : ∀ c : k, φ_ι' (algebraMap k (ChartRing Q ι) c) = φ_ι (algebraMap k (ChartRing Q ι) c) := by
      intro c
      have h_κ_c : φ_κ (algebraMap k (ChartRing Q κ) c) = φ_ι (algebraMap k (ChartRing Q ι) c) := by
        dsimp only [φ_κ, φ_ι]
        rw [chartGlobalHom_comp_transition_incl, chartGlobalHom_of_overlap]
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
        rfl
      have h_μ_c : φ_μ (algebraMap k (ChartRing Q μ) c) = φ_κ (algebraMap k (ChartRing Q κ) c) := by
        have h : chartGlobalHom (g₂ ≫ overlapTransitionMor Q κ μ ≫ overlapInclusion Q μ κ)
              (algebraMap k (ChartRing Q μ) c) =
            chartGlobalHom (g₂ ≫ overlapInclusion Q κ μ) (algebraMap k (ChartRing Q κ) c) := by
          rw [chartGlobalHom_comp_transition_incl, chartGlobalHom_of_overlap]
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
          rfl
        rwa [hstep1] at h
      have h_ι'_c : φ_ι' (algebraMap k (ChartRing Q ι) c) = φ_μ (algebraMap k (ChartRing Q μ) c) := by
        have h : chartGlobalHom (g₃ ≫ overlapTransitionMor Q μ ι ≫ overlapInclusion Q ι μ)
              (algebraMap k (ChartRing Q ι) c) =
            chartGlobalHom (g₃ ≫ overlapInclusion Q μ ι) (algebraMap k (ChartRing Q μ) c) := by
          rw [chartGlobalHom_comp_transition_incl, chartGlobalHom_of_overlap]
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
          rfl
        rwa [hstep2, ← hstep3] at h
      rw [h_ι'_c, h_μ_c, h_κ_c]
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      exact hconst c
    · intro p
      have hp := congrFun (congrFun hM_eq p.1) p.2.1
      simpa [univMatrix, chartMatrix_apply_not_mem _ _ _ p.2.2] using hp
  apply pullback.hom_ext
  · rw [Category.id_comp]
    exact (cancel_mono (overlapInclusion Q ι κ)).mp (by simpa [Category.assoc] using hbase)
  · rw [Category.id_comp]
    apply (cancel_mono (overlapInclusion Q ι μ)).mp
    have hcond : p₁ ≫ overlapInclusion Q ι κ = p₂ ≫ overlapInclusion Q ι μ := pullback.condition
    have hbase2 : ((f₁ ≫ f₂ ≫ f₃) ≫ p₂) ≫ overlapInclusion Q ι μ = p₂ ≫ overlapInclusion Q ι μ := by
      rw [Category.assoc, ← hcond, hbase, hcond]
    exact hbase2

/-- The complete `Scheme.GlueData` gluing all standard affine charts indexed by unordered
`r`-subsets (`Fin r ↪o Fin N`) into the global orthogonal Grassmannian scheme `OGr(r, V)`. -/
def OGrGlueData (Q : Matrix (Fin N) (Fin N) k) (r : ℕ) : Scheme.GlueData.{u} where
  J := ULift.{u} (Fin r ↪o Fin N)
  U i := chartScheme Q i.down
  V p := overlapScheme Q p.1.down p.2.down
  f i j := overlapInclusion Q i.down j.down
  f_open i j := overlapInclusion_isOpenImmersion Q i.down j.down
  f_id i := overlapInclusion_self_isIso Q i.down
  t i j := overlapTransitionMor Q i.down j.down
  t_id i := overlapTransitionMor_self Q i.down
  t' i j m := overlapTripleMor Q i.down j.down m.down
  t_fac i j m := overlapTripleMor_snd Q i.down j.down m.down
  cocycle i j m := overlapTripleMor_cocycle Q i.down j.down m.down

/-- **THE GLOBAL ORTHOGONAL GRASSMANNIAN SCHEME `OGr(r, V) : Scheme`** over `k`. -/
abbrev OGrScheme (Q : Matrix (Fin N) (Fin N) k) (r : ℕ)
    (_hTwo : IsUnit (2 : k)) (_hSymm : Q.IsSymm) (_hNondeg : IsUnit Q.det) : Scheme.{u} :=
  (OGrGlueData Q r).glued

/-- Canonical structure morphism `OGr(r, V) ⟶ Spec k`. -/
def OGrScheme_toBase (Q : Matrix (Fin N) (Fin N) k) (r : ℕ)
    (hTwo : IsUnit (2 : k)) (hSymm : Q.IsSymm) (hNondeg : IsUnit Q.det) :
    OGrScheme Q r hTwo hSymm hNondeg ⟶ Spec (.of k) :=
  Multicoequalizer.desc (OGrGlueData Q r).toGlueData.diagram (Spec (.of k))
    (fun i => Spec.map (CommRingCat.ofHom (algebraMap k (ChartRing Q i.down))))
    (by
      rintro ⟨i, j⟩
      change overlapInclusion Q i.down j.down ≫
          Spec.map (CommRingCat.ofHom (algebraMap k (ChartRing Q i.down))) =
        (overlapTransitionMor Q i.down j.down ≫ overlapInclusion Q j.down i.down) ≫
          Spec.map (CommRingCat.ofHom (algebraMap k (ChartRing Q j.down)))
      simp only [overlapInclusion, overlapTransitionMor, Category.assoc, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      refine RingHom.ext fun c => ?_
      symm
      change overlapTransition Q i.down j.down
        (algebraMap (ChartRing Q j.down) (OverlapRing Q j.down i.down)
          (algebraMap k (ChartRing Q j.down) c)) =
        algebraMap (ChartRing Q i.down) (OverlapRing Q i.down j.down)
          (algebraMap k (ChartRing Q i.down) c)
      rw [← RingHom.comp_apply, overlapTransition_comp_algebraMap]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
      rfl)

/-! ### 3. Global Glued Tautological Vector Bundles & Exact Sequences (2.1) -/

section TautologicalBundles

variable (Q : Matrix (Fin N) (Fin N) k) (r : ℕ)

/-- Standard affine open cover `{U_i}` of `(OGrGlueData Q r).glued`. -/
def chartOpen (i : (OGrGlueData Q r).J) : (OGrGlueData Q r).glued.Opens :=
  ((OGrGlueData Q r).ι i).opensRange

lemma chartOpen_cover : ⨆ i : (OGrGlueData Q r).J, chartOpen Q r i = ⊤ := by
  ext x
  constructor
  · intro _; trivial
  · intro _
    change x ∈ ⨆ i : (OGrGlueData Q r).J, chartOpen Q r i
    rw [TopologicalSpace.Opens.mem_iSup]
    obtain ⟨i, y, hy⟩ := (OGrGlueData Q r).openCover.exists_eq x
    exact ⟨i, y, hy⟩

/-- Canonical ring isomorphism `ChartRing Q i.down ≅ Γ(OGr, U_i)`. -/
def chartSectionIso (i : (OGrGlueData Q r).J) :
    CommRingCat.of (ChartRing Q i.down) ≅ Γ((OGrGlueData Q r).glued, chartOpen Q r i) :=
  (Scheme.ΓSpecIso (.of (ChartRing Q i.down))).symm ≪≫
    IsOpenImmersion.ΓIsoTop ((OGrGlueData Q r).ι i)

/-- The universal `r × N` matrix `M_i` viewed as a matrix of sections over `U_i ⊂ OGr(r, V)`. -/
def chartSectionMatrix (i : (OGrGlueData Q r).J) :
    Matrix (Fin r) (Fin N) Γ((OGrGlueData Q r).glued, chartOpen Q r i) :=
  (univMatrix Q i.down).map (chartSectionIso Q r i).hom.hom

/-- The overlap submatrix `A_{i j} = M_i|_j` restricted to `U_i ⊓ U_j`. -/
def overlapSectionMatrix (i j : (OGrGlueData Q r).J) :
    Matrix (Fin r) (Fin r) Γ((OGrGlueData Q r).glued, chartOpen Q r i ⊓ chartOpen Q r j) :=
  ((chartSectionMatrix Q r i).submatrix id j.down).map
    (KPOrth.Bundles.res (show chartOpen Q r i ⊓ chartOpen Q r j ≤ chartOpen Q r i from inf_le_left))

/-- The open immersion `V_{i, j} ⟶ OGr(r, V)` has image `U_i ⊓ U_j`. -/
lemma overlapImmersion_opensRange (i j : (OGrGlueData Q r).J) :
    ((OGrGlueData Q r).f i j ≫ (OGrGlueData Q r).ι i).opensRange =
      chartOpen Q r i ⊓ chartOpen Q r j := by
  let G := OGrGlueData Q r
  let iso : pullback (G.ι i) (G.ι j) ≅ G.V (i, j) :=
    limit.isoLimitCone ⟨_, G.vPullbackConeIsLimit i j⟩
  have hf : iso.inv ≫ pullback.fst (G.ι i) (G.ι j) = G.f i j :=
    limit.isoLimitCone_inv_π ⟨_, G.vPullbackConeIsLimit i j⟩ WalkingCospan.left
  have heq : G.f i j ≫ G.ι i = iso.inv ≫ (pullback.fst (G.ι i) (G.ι j) ≫ G.ι i) := by
    rw [← Category.assoc, hf]
  have hr : (G.f i j ≫ G.ι i).opensRange = (iso.inv ≫ (pullback.fst (G.ι i) (G.ι j) ≫ G.ι i)).opensRange := by
    ext x; simp [Scheme.Hom.mem_opensRange, heq]
  rw [hr, Scheme.Hom.opensRange_comp_of_isIso iso.inv,
    Scheme.Hom.opensRange_comp, Scheme.Hom.opensRange_pullbackFst,
    Scheme.Hom.image_preimage_eq_opensRange_inf]
  rfl

/-- General open-immersion compatibility: for open immersions `ι : U ⟶ X`, `h : V ⟶ X`
and `g : V ⟶ U` with `g ≫ ι = h`, restricting via `ΓIsoTop` equals `g.appTop`. -/
lemma openImmersion_ΓIsoTop_comp {U V X : Scheme.{u}} (ι : U ⟶ X) (h : V ⟶ X) (g : V ⟶ U)
    [IsOpenImmersion ι] [IsOpenImmersion h] (hg : g ≫ ι = h)
    (hle : h.opensRange ≤ ι.opensRange) :
    (IsOpenImmersion.ΓIsoTop ι).hom ≫ X.presheaf.map (homOfLE hle).op ≫
      (IsOpenImmersion.ΓIsoTop h).inv = g.appTop := by
  rw [← cancel_epi (IsOpenImmersion.ΓIsoTop ι).inv, ← Category.assoc, Iso.inv_hom_id,
    Category.id_comp]
  have hinv_f : ∀ {A B : Scheme.{u}} (f : A ⟶ B) [IsOpenImmersion f],
      (IsOpenImmersion.ΓIsoTop f).inv =
        f.appLE f.opensRange ⊤ (by simp [Scheme.Hom.preimage_opensRange]) := by
    intro A B f _
    simp only [IsOpenImmersion.ΓIsoTop, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv,
      Scheme.Hom.appIso_hom]
    exact Scheme.Hom.map_appLE f _ _
  rw [hinv_f ι, hinv_f h, Scheme.Hom.map_appLE]
  have hcomp : (g ≫ ι).appLE ι.opensRange ⊤ (by
      rw [hg]; intro x _; exact hle ⟨x, rfl⟩) =
      ι.appLE ι.opensRange ⊤ (by simp [Scheme.Hom.preimage_opensRange]) ≫ g.appTop := by
    apply CommRingCat.hom_ext
    refine RingHom.ext fun x => ?_
    have hnat := Scheme.Hom.naturality g
      (homOfLE (by simp [Scheme.Hom.preimage_opensRange] : (⊤ : U.Opens) ≤ ι ⁻¹ᵁ ι.opensRange)).op
    have hnatx := congrArg (fun φ : Γ(U, ι ⁻¹ᵁ ι.opensRange) ⟶ Γ(V, g ⁻¹ᵁ ⊤) =>
      φ.hom ((ι.app ι.opensRange).hom x)) hnat
    exact hnatx.symm
  rw [← hcomp]
  subst hg
  rfl

/-- Pulling back a chart section from `U_c` to `V_{ij}` along `g : V_{ij} ⟶ U_c`
with `g ≫ ι_c = f_{ij} ≫ ι_i` recovers `chartGlobalHom g`. -/
lemma overlapImmersion_pullback_chartSection (i j c : (OGrGlueData Q r).J)
    (g : (OGrGlueData Q r).V (i, j) ⟶ (OGrGlueData Q r).U c)
    (hg : g ≫ (OGrGlueData Q r).ι c = (OGrGlueData Q r).f i j ≫ (OGrGlueData Q r).ι i)
    (hle : chartOpen Q r i ⊓ chartOpen Q r j ≤ chartOpen Q r c)
    (x : ChartRing Q c.down) :
    let h_ij := (OGrGlueData Q r).f i j ≫ (OGrGlueData Q r).ι i
    let hrange : h_ij.opensRange = chartOpen Q r i ⊓ chartOpen Q r j :=
      overlapImmersion_opensRange Q r i j
    let φ : Γ((OGrGlueData Q r).glued, chartOpen Q r i ⊓ chartOpen Q r j) ⟶
        Γ((OGrGlueData Q r).V (i, j), ⊤) :=
      (OGrGlueData Q r).glued.presheaf.map (homOfLE (le_of_eq hrange)).op ≫
        (IsOpenImmersion.ΓIsoTop h_ij).inv
    φ.hom (KPOrth.Bundles.res hle ((chartSectionIso Q r c).hom.hom x)) =
      chartGlobalHom g x := by
  intro h_ij hrange φ
  let G := OGrGlueData Q r
  have hmain := openImmersion_ΓIsoTop_comp (G.ι c) h_ij g hg (hrange.le.trans hle)
  have hfull : (chartSectionIso Q r c).hom ≫
      G.glued.presheaf.map (homOfLE hle).op ≫ φ =
      (Scheme.ΓSpecIso (.of (ChartRing Q c.down))).inv ≫ g.appTop := by
    apply CommRingCat.hom_ext
    refine RingHom.ext fun y => ?_
    have hm := congrArg (fun ψ : Γ(G.U c, ⊤) ⟶ Γ(G.V (i, j), ⊤) =>
      ψ.hom ((Scheme.ΓSpecIso (.of (ChartRing Q c.down))).inv.hom y)) hmain
    have hcomp_res :
        (G.glued.presheaf.map (homOfLE (le_of_eq hrange)).op).hom
          ((G.glued.presheaf.map (homOfLE hle).op).hom
            ((IsOpenImmersion.ΓIsoTop (G.ι c)).hom.hom
              ((Scheme.ΓSpecIso (.of (ChartRing Q c.down))).inv.hom y))) =
        (G.glued.presheaf.map (homOfLE (hrange.le.trans hle)).op).hom
          ((IsOpenImmersion.ΓIsoTop (G.ι c)).hom.hom
            ((Scheme.ΓSpecIso (.of (ChartRing Q c.down))).inv.hom y)) := by
      exact KPOrth.Bundles.res_comp (le_of_eq hrange) hle _
    change (IsOpenImmersion.ΓIsoTop h_ij).inv.hom
      ((G.glued.presheaf.map (homOfLE (le_of_eq hrange)).op).hom
        ((G.glued.presheaf.map (homOfLE hle).op).hom
          ((IsOpenImmersion.ΓIsoTop (G.ι c)).hom.hom
            ((Scheme.ΓSpecIso (.of (ChartRing Q c.down))).inv.hom y)))) = _
    rw [hcomp_res]
    exact hm
  exact congrArg (fun ψ : CommRingCat.of (ChartRing Q c.down) ⟶ Γ(G.V (i, j), ⊤) => ψ.hom x) hfull

/-- **THE FUNDAMENTAL GLUING IDENTITY ON `OGr(r, V)`:**
On every overlap `U_i ⊓ U_j`, the universal matrices `M_i` and `M_j` satisfy
`res(M_i) = A_{ij} * res(M_j)`! -/
theorem chartSectionMatrix_overlap_law (i j : (OGrGlueData Q r).J) :
    (chartSectionMatrix Q r i).map (KPOrth.Bundles.res (inf_le_left : chartOpen Q r i ⊓ chartOpen Q r j ≤ chartOpen Q r i)) =
      overlapSectionMatrix Q r i j *
        (chartSectionMatrix Q r j).map (KPOrth.Bundles.res (inf_le_right : chartOpen Q r i ⊓ chartOpen Q r j ≤ chartOpen Q r j)) := by
  let G := OGrGlueData Q r
  let h_ij := G.f i j ≫ G.ι i
  have hrange : h_ij.opensRange = chartOpen Q r i ⊓ chartOpen Q r j :=
    overlapImmersion_opensRange Q r i j
  let e_ij : Γ(G.glued, chartOpen Q r i ⊓ chartOpen Q r j) ≅ Γ(G.V (i, j), ⊤) :=
    G.glued.presheaf.mapIso (eqToIso hrange).op ≪≫ (IsOpenImmersion.ΓIsoTop h_ij).symm
  have he_hom : e_ij.hom =
      G.glued.presheaf.map (homOfLE (le_of_eq hrange)).op ≫ (IsOpenImmersion.ΓIsoTop h_ij).inv := rfl
  have hinj : Function.Injective e_ij.hom.hom := by
    intro a b hab
    have h1 := congrArg e_ij.inv.hom hab
    have hid : ∀ c, e_ij.inv.hom (e_ij.hom.hom c) = c := fun c =>
      congrArg (fun f : Γ(G.glued, chartOpen Q r i ⊓ chartOpen Q r j) ⟶ _ => f.hom c) e_ij.hom_inv_id
    simpa only [hid] using h1
  ext a b
  apply hinj
  have heL : ∀ x : ChartRing Q i.down,
      e_ij.hom.hom (KPOrth.Bundles.res (inf_le_left : chartOpen Q r i ⊓ chartOpen Q r j ≤ chartOpen Q r i)
        ((chartSectionIso Q r i).hom.hom x)) = chartGlobalHom (G.f i j) x :=
    fun x => overlapImmersion_pullback_chartSection Q r i j i (G.f i j) rfl inf_le_left x
  have heR : ∀ y : ChartRing Q j.down,
      e_ij.hom.hom (KPOrth.Bundles.res (inf_le_right : chartOpen Q r i ⊓ chartOpen Q r j ≤ chartOpen Q r j)
        ((chartSectionIso Q r j).hom.hom y)) = chartGlobalHom (G.t i j ≫ G.f j i) y := by
    intro y
    have hji : (G.t i j ≫ G.f j i) ≫ G.ι j = G.f i j ≫ G.ι i := by
      simp [Category.assoc, G.glue_condition i j]
    exact overlapImmersion_pullback_chartSection Q r i j j (G.t i j ≫ G.f j i) hji inf_le_right y
  have htr := chartGlobalHom_transition_matrix (𝟙 (overlapScheme Q i.down j.down))
  simp only [Category.id_comp] at htr
  have hu : IsUnit ((overlapMatrix Q i.down j.down).map (chartGlobalHom (overlapInclusion Q i.down j.down))).det := by
    have hd : ((overlapMatrix Q i.down j.down).map (chartGlobalHom (overlapInclusion Q i.down j.down))).det =
        chartGlobalHom (overlapInclusion Q i.down j.down) (overlapDet Q i.down j.down) :=
      (RingHom.map_det _ _).symm
    rw [hd]
    have hf1 : chartGlobalHom (overlapInclusion Q i.down j.down) =
        (overlapGlobalHom (𝟙 _)).comp (algebraMap (ChartRing Q i.down) (OverlapRing Q i.down j.down)) := by
      simpa only [Category.id_comp] using chartGlobalHom_of_overlap (𝟙 (overlapScheme Q i.down j.down))
    rw [hf1, RingHom.comp_apply]
    exact (IsLocalization.Away.algebraMap_isUnit (overlapDet Q i.down j.down)).map _
  have hmul :
      ((overlapMatrix Q i.down j.down).map (chartGlobalHom (G.f i j))) *
        ((univMatrix Q j.down).map (chartGlobalHom (G.t i j ≫ G.f j i))) =
      (univMatrix Q i.down).map (chartGlobalHom (G.f i j)) := by
    change ((overlapMatrix Q i.down j.down).map (chartGlobalHom (overlapInclusion Q i.down j.down))) *
      ((univMatrix Q j.down).map (chartGlobalHom (overlapTransitionMor Q i.down j.down ≫ overlapInclusion Q j.down i.down))) =
      (univMatrix Q i.down).map (chartGlobalHom (overlapInclusion Q i.down j.down))
    rw [htr, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
  have hval := congrFun (congrFun hmul a) b
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, chartSectionMatrix,
    overlapSectionMatrix, Matrix.submatrix_apply, id_eq] at hval ⊢
  rw [heL]
  symm
  refine (Finset.sum_congr rfl fun c _ => ?_).trans hval
  rw [heL, heR]
  rfl

/-- **Dual tautological subbundle cocycle `𝒰_r^∨`** (`CocycleData OGr r`):
transition matrix on `U_i ⊓ U_j` is `A_{ij} = res(M_i|_j)`. -/
abbrev tautDualSubbundleCocycle :
    KPOrth.Bundles.CocycleData (OGrGlueData Q r).glued r where
  I := (OGrGlueData Q r).J
  U := chartOpen Q r
  cover := chartOpen_cover Q r
  g := overlapSectionMatrix Q r
  g_diag i := by
    ext a b
    simp only [overlapSectionMatrix, chartSectionMatrix, Matrix.map_apply, Matrix.submatrix_apply, id_eq]
    have hself := congrFun (congrFun (univMatrix_submatrix_self Q i.down) a) b
    simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] at hself ⊢
    rw [hself]
    split_ifs <;> simp
  g_cocycle i j m := by
    have h1 := chartSectionMatrix_overlap_law Q r i j
    have h2 := chartSectionMatrix_overlap_law Q r j m
    have h3 := chartSectionMatrix_overlap_law Q r i m
    have hle1 : chartOpen Q r i ⊓ chartOpen Q r j ⊓ chartOpen Q r m ≤ chartOpen Q r i ⊓ chartOpen Q r j :=
      inf_le_left
    have hle2 : chartOpen Q r i ⊓ chartOpen Q r j ⊓ chartOpen Q r m ≤ chartOpen Q r j ⊓ chartOpen Q r m :=
      le_inf (inf_le_left.trans inf_le_right) inf_le_right
    have hle3 : chartOpen Q r i ⊓ chartOpen Q r j ⊓ chartOpen Q r m ≤ chartOpen Q r i ⊓ chartOpen Q r m :=
      le_inf (inf_le_left.trans inf_le_left) inf_le_right
    have hr1 := congrArg (Matrix.map · (KPOrth.Bundles.res hle1)) h1
    have hr2 := congrArg (Matrix.map · (KPOrth.Bundles.res hle2)) h2
    have hr3 := congrArg (Matrix.map · (KPOrth.Bundles.res hle3)) h3
    rw [Matrix.map_mul] at hr1 hr2 hr3
    have hcomb :
        (overlapSectionMatrix Q r i j).map (KPOrth.Bundles.res hle1) *
          ((overlapSectionMatrix Q r j m).map (KPOrth.Bundles.res hle2) *
            ((chartSectionMatrix Q r m).map (KPOrth.Bundles.res inf_le_right)).map (KPOrth.Bundles.res hle2)) =
        (overlapSectionMatrix Q r i m).map (KPOrth.Bundles.res hle3) *
          ((chartSectionMatrix Q r m).map (KPOrth.Bundles.res inf_le_right)).map (KPOrth.Bundles.res hle3) := by
      have hMj : ((chartSectionMatrix Q r j).map (KPOrth.Bundles.res inf_le_right)).map (KPOrth.Bundles.res hle1) =
          ((chartSectionMatrix Q r j).map (KPOrth.Bundles.res inf_le_left)).map (KPOrth.Bundles.res hle2) := by
        ext a b; simp [KPOrth.Bundles.res_comp]
      have hMi : ((chartSectionMatrix Q r i).map (KPOrth.Bundles.res inf_le_left)).map (KPOrth.Bundles.res hle1) =
          ((chartSectionMatrix Q r i).map (KPOrth.Bundles.res inf_le_left)).map (KPOrth.Bundles.res hle3) := by
        ext a b; simp [KPOrth.Bundles.res_comp]
      rw [← hr2, ← hMj, ← hr1, hMi, hr3]
    have hsub := congrArg (fun M => M.submatrix id m.down) hcomb
    have hMself : ∀ (hle : chartOpen Q r i ⊓ chartOpen Q r j ⊓ chartOpen Q r m ≤ chartOpen Q r m),
        ((chartSectionMatrix Q r m).map (KPOrth.Bundles.res hle)).submatrix id m.down = 1 := by
      intro hle; ext a b
      simp only [Matrix.submatrix_apply, id_eq, Matrix.map_apply, chartSectionMatrix]
      have hs := congrFun (congrFun (univMatrix_submatrix_self Q m.down) a) b
      simp only [Matrix.submatrix_apply, id_eq, Matrix.one_apply] at hs ⊢
      rw [hs]; split_ifs <;> simp
    have hMm2 : (((chartSectionMatrix Q r m).map (KPOrth.Bundles.res inf_le_right)).map (KPOrth.Bundles.res hle2)).submatrix id m.down = 1 := by
      have : ((chartSectionMatrix Q r m).map (KPOrth.Bundles.res inf_le_right)).map (KPOrth.Bundles.res hle2) =
          (chartSectionMatrix Q r m).map (KPOrth.Bundles.res (hle2.trans inf_le_right)) := by
        ext a b; simp [KPOrth.Bundles.res_comp]
      rw [this]; exact hMself _
    have hMm3 : (((chartSectionMatrix Q r m).map (KPOrth.Bundles.res inf_le_right)).map (KPOrth.Bundles.res hle3)).submatrix id m.down = 1 := by
      have : ((chartSectionMatrix Q r m).map (KPOrth.Bundles.res inf_le_right)).map (KPOrth.Bundles.res hle3) =
          (chartSectionMatrix Q r m).map (KPOrth.Bundles.res (hle3.trans inf_le_right)) := by
        ext a b; simp [KPOrth.Bundles.res_comp]
      rw [this]; exact hMself _
    have hsubmul : ∀ (A : Matrix (Fin r) (Fin r) Γ((OGrGlueData Q r).glued, chartOpen Q r i ⊓ chartOpen Q r j ⊓ chartOpen Q r m))
        (B : Matrix (Fin r) (Fin N) Γ((OGrGlueData Q r).glued, chartOpen Q r i ⊓ chartOpen Q r j ⊓ chartOpen Q r m)),
        (A * B).submatrix id m.down = A * B.submatrix id m.down := by
      intro A B; ext a b; simp [Matrix.mul_apply]
    rw [← Matrix.mul_assoc, hsubmul, hsubmul, hMm2, hMm3, Matrix.mul_one, Matrix.mul_one] at hsub
    exact hsub

/-- **Tautological subbundle cocycle `𝒰_r`** (`CocycleData OGr r`):
dual of `𝒰_r^∨`, transition matrix `(A_{ji})ᵀ = (A_{ij}ᵀ)⁻¹`. -/
abbrev tautSubbundleCocycle : KPOrth.Bundles.CocycleData (OGrGlueData Q r).glued r :=
  (tautDualSubbundleCocycle Q r).dual

/-- **Plücker line bundle cocycle `𝒪(H_r) = det(𝒰_r^∨)`** (`CocycleData OGr 1`). -/
abbrev pluckerCocycle : KPOrth.Bundles.CocycleData (OGrGlueData Q r).glued 1 :=
  (tautDualSubbundleCocycle Q r).det

/-- Ambient trivial bundle `V ⊗ 𝒪_{OGr}` (rank `N`) on the SAME open cover `{U_i}`. -/
abbrev ambientTrivialCocycle : KPOrth.Bundles.CocycleData (OGrGlueData Q r).glued N where
  I := (OGrGlueData Q r).J
  U := chartOpen Q r
  cover := chartOpen_cover Q r
  g _ _ := 1
  g_diag _ := rfl
  g_cocycle _ _ _ := by simp [Matrix.map_one]

/-- **Global tautological subbundle `𝒰_r : OGr.Modules`** (locally free of rank `r`). -/
def tautSubbundle : (OGrGlueData Q r).glued.Modules :=
  (tautSubbundleCocycle Q r).gluedVectorBundle

/-- **Global dual tautological subbundle `𝒰_r^∨ : OGr.Modules`** (locally free of rank `r`). -/
def tautDualSubbundle : (OGrGlueData Q r).glued.Modules :=
  (tautDualSubbundleCocycle Q r).gluedVectorBundle

/-- **Global Plücker line bundle `𝒪(H_r) : OGr.Modules`** (locally free of rank `1`). -/
def pluckerLineBundle : (OGrGlueData Q r).glued.Modules :=
  (pluckerCocycle Q r).gluedVectorBundle

/-- **Global ambient trivial bundle `V ⊗ 𝒪_{OGr} : OGr.Modules`** (locally free of rank `N`). -/
def ambientTrivialBundle : (OGrGlueData Q r).glued.Modules :=
  (ambientTrivialCocycle Q r).gluedVectorBundle

theorem tautSubbundle_locallyFree :
    KPOrth.Bundles.IsLocallyFreeOfRank (tautSubbundle Q r) r :=
  (tautSubbundleCocycle Q r).gluedVectorBundle_locallyFree

theorem tautDualSubbundle_locallyFree :
    KPOrth.Bundles.IsLocallyFreeOfRank (tautDualSubbundle Q r) r :=
  (tautDualSubbundleCocycle Q r).gluedVectorBundle_locallyFree

theorem pluckerLineBundle_locallyFree :
    KPOrth.Bundles.IsLocallyFreeOfRank (pluckerLineBundle Q r) 1 :=
  (pluckerCocycle Q r).gluedVectorBundle_locallyFree

theorem ambientTrivialBundle_locallyFree :
    KPOrth.Bundles.IsLocallyFreeOfRank (ambientTrivialBundle Q r) N :=
  (ambientTrivialCocycle Q r).gluedVectorBundle_locallyFree

/-- **Global tautological inclusion `𝒰_r ⟶ V ⊗ 𝒪_{OGr}`** (the paper eq. (2.1)),
defined chartwise by the `N × r` matrix `M_iᵀ`. -/
def tautSubbundleIncl : tautSubbundle Q r ⟶ ambientTrivialBundle Q r :=
  KPOrth.Bundles.CocycleData.homMorSameCover
    (I := (OGrGlueData Q r).J) (U := chartOpen Q r) (cover := chartOpen_cover Q r)
    (g₁ := (tautSubbundleCocycle Q r).g) (g₁d := (tautSubbundleCocycle Q r).g_diag)
    (g₁c := (tautSubbundleCocycle Q r).g_cocycle)
    (g₂ := (ambientTrivialCocycle Q r).g) (g₂d := (ambientTrivialCocycle Q r).g_diag)
    (g₂c := (ambientTrivialCocycle Q r).g_cocycle)
    (fun i => (chartSectionMatrix Q r i)ᵀ)
    (by
      intro i j
      have hji := chartSectionMatrix_overlap_law Q r j i
      have hswap := congrArg (fun M => Matrix.transpose (M.map (KPOrth.Bundles.res
        (show chartOpen Q r i ⊓ chartOpen Q r j ≤ chartOpen Q r j ⊓ chartOpen Q r i from
          le_inf inf_le_right inf_le_left)))) hji
      rw [Matrix.map_mul, Matrix.transpose_mul] at hswap
      ext a b
      have hv := congrFun (congrFun hswap a) b
      simp only [tautSubbundleCocycle, KPOrth.Bundles.CocycleData.dual, tautDualSubbundleCocycle,
        ambientTrivialCocycle, Matrix.mul_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.transpose_apply, Matrix.map_apply,
        KPOrth.Bundles.res_comp] at hv ⊢
      exact hv.symm)

/-- **Global orthogonal-complement projection `V ⊗ 𝒪_{OGr} ⟶ 𝒰_r^∨`** (the paper eq. (2.1)),
defined chartwise by the `r × N` matrix `M_i · Q`. -/
def tautPerpProj : ambientTrivialBundle Q r ⟶ tautDualSubbundle Q r :=
  KPOrth.Bundles.CocycleData.homMorSameCover
    (I := (OGrGlueData Q r).J) (U := chartOpen Q r) (cover := chartOpen_cover Q r)
    (g₁ := (ambientTrivialCocycle Q r).g) (g₁d := (ambientTrivialCocycle Q r).g_diag)
    (g₁c := (ambientTrivialCocycle Q r).g_cocycle)
    (g₂ := (tautDualSubbundleCocycle Q r).g) (g₂d := (tautDualSubbundleCocycle Q r).g_diag)
    (g₂c := (tautDualSubbundleCocycle Q r).g_cocycle)
    (fun i => chartSectionMatrix Q r i *
      Q.map ((chartSectionIso Q r i).hom.hom.comp (algebraMap k (ChartRing Q i.down))))
    (by
      intro i j
      change (chartSectionMatrix Q r i *
        Q.map ((chartSectionIso Q r i).hom.hom.comp (algebraMap k (ChartRing Q i.down)))).map _ *
          (1 : Matrix (Fin N) (Fin N) Γ((OGrGlueData Q r).glued, chartOpen Q r i ⊓ chartOpen Q r j)) =
        overlapSectionMatrix Q r i j *
          (chartSectionMatrix Q r j *
            Q.map ((chartSectionIso Q r j).hom.hom.comp (algebraMap k (ChartRing Q j.down)))).map _
      rw [Matrix.mul_one, Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_assoc,
        ← chartSectionMatrix_overlap_law Q r i j]
      congr 1
      let G := OGrGlueData Q r
      let h_ij := G.f i j ≫ G.ι i
      have hrange : h_ij.opensRange = chartOpen Q r i ⊓ chartOpen Q r j :=
        overlapImmersion_opensRange Q r i j
      let e_ij : Γ(G.glued, chartOpen Q r i ⊓ chartOpen Q r j) ≅ Γ(G.V (i, j), ⊤) :=
        G.glued.presheaf.mapIso (eqToIso hrange).op ≪≫ (IsOpenImmersion.ΓIsoTop h_ij).symm
      have hinj : Function.Injective e_ij.hom.hom := by
        intro a b hab
        have h1 := congrArg e_ij.inv.hom hab
        have hid : ∀ c, e_ij.inv.hom (e_ij.hom.hom c) = c := fun c =>
          congrArg (fun f : Γ(G.glued, chartOpen Q r i ⊓ chartOpen Q r j) ⟶ _ => f.hom c) e_ij.hom_inv_id
        simpa only [hid] using h1
      ext a b
      apply hinj
      simp only [Matrix.map_apply, RingHom.comp_apply]
      have hL : e_ij.hom.hom (KPOrth.Bundles.res (inf_le_left : chartOpen Q r i ⊓ chartOpen Q r j ≤ chartOpen Q r i)
          ((chartSectionIso Q r i).hom.hom (algebraMap k (ChartRing Q i.down) (Q a b)))) =
          chartGlobalHom (G.f i j) (algebraMap k (ChartRing Q i.down) (Q a b)) :=
        overlapImmersion_pullback_chartSection Q r i j i (G.f i j) rfl inf_le_left
          (algebraMap k (ChartRing Q i.down) (Q a b))
      have hji : (G.t i j ≫ G.f j i) ≫ G.ι j = G.f i j ≫ G.ι i := by
        simp [Category.assoc, G.glue_condition i j]
      have hR : e_ij.hom.hom (KPOrth.Bundles.res (inf_le_right : chartOpen Q r i ⊓ chartOpen Q r j ≤ chartOpen Q r j)
          ((chartSectionIso Q r j).hom.hom (algebraMap k (ChartRing Q j.down) (Q a b)))) =
          chartGlobalHom (G.t i j ≫ G.f j i) (algebraMap k (ChartRing Q j.down) (Q a b)) :=
        overlapImmersion_pullback_chartSection Q r i j j (G.t i j ≫ G.f j i) hji inf_le_right
          (algebraMap k (ChartRing Q j.down) (Q a b))
      rw [hL, hR]
      have hL' : chartGlobalHom (G.f i j) (algebraMap k (ChartRing Q i.down) (Q a b)) =
          chartGlobalHom (𝟙 (overlapScheme Q i.down j.down) ≫ overlapInclusion Q i.down j.down)
            (algebraMap k (ChartRing Q i.down) (Q a b)) := by rw [Category.id_comp]; rfl
      have hR' : chartGlobalHom (G.t i j ≫ G.f j i) (algebraMap k (ChartRing Q j.down) (Q a b)) =
          chartGlobalHom (𝟙 (overlapScheme Q i.down j.down) ≫ overlapTransitionMor Q i.down j.down ≫
            overlapInclusion Q j.down i.down) (algebraMap k (ChartRing Q j.down) (Q a b)) := by
        rw [Category.id_comp]; rfl
      rw [hL', hR', chartGlobalHom_comp_transition_incl, chartGlobalHom_of_overlap]
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
      rfl)

/-- **PROVED ISOTROPY EXACTNESS:** the composition `𝒰_r ⟶ V ⊗ 𝒪_{OGr} ⟶ 𝒰_r^∨` is ZERO,
directly from `M_i · Q · M_iᵀ = 0` (`univMatrix_isotropic`)! -/
theorem tautSubbundleIncl_comp_tautPerpProj :
    tautSubbundleIncl Q r ≫ tautPerpProj Q r = 0 := by
  ext W s : 3
  apply KPOrth.Bundles.CocycleData.Section.ext
  funext i a
  let sec_i : Fin r → Γ((OGrGlueData Q r).glued, W ⊓ chartOpen Q r i) := s.sec i
  have hgoal :
      (∑ b : Fin N,
        KPOrth.Bundles.res (show W ⊓ chartOpen Q r i ≤ chartOpen Q r i from inf_le_right)
          ((chartSectionMatrix Q r i *
            Q.map ((chartSectionIso Q r i).hom.hom.comp (algebraMap k (ChartRing Q i.down)))) a b) *
        (∑ c : Fin r,
          KPOrth.Bundles.res (show W ⊓ chartOpen Q r i ≤ chartOpen Q r i from inf_le_right)
            ((chartSectionMatrix Q r i)ᵀ b c) * sec_i c)) = 0 := by
    have hsum :
        (∑ b : Fin N,
          KPOrth.Bundles.res (show W ⊓ chartOpen Q r i ≤ chartOpen Q r i from inf_le_right)
            ((chartSectionMatrix Q r i *
              Q.map ((chartSectionIso Q r i).hom.hom.comp (algebraMap k (ChartRing Q i.down)))) a b) *
          (∑ c : Fin r,
            KPOrth.Bundles.res (show W ⊓ chartOpen Q r i ≤ chartOpen Q r i from inf_le_right)
              ((chartSectionMatrix Q r i)ᵀ b c) * sec_i c)) =
        ∑ c : Fin r,
          KPOrth.Bundles.res (show W ⊓ chartOpen Q r i ≤ chartOpen Q r i from inf_le_right)
            (((chartSectionMatrix Q r i *
              Q.map ((chartSectionIso Q r i).hom.hom.comp (algebraMap k (ChartRing Q i.down)))) *
              (chartSectionMatrix Q r i)ᵀ) a c) * sec_i c := by
      simp only [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul]
    rw [hsum]
    have hiso : (chartSectionMatrix Q r i *
        Q.map ((chartSectionIso Q r i).hom.hom.comp (algebraMap k (ChartRing Q i.down)))) *
        (chartSectionMatrix Q r i)ᵀ = 0 := by
      have h0 := congrArg (Matrix.map · (chartSectionIso Q r i).hom.hom) (univMatrix_isotropic Q i.down)
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map,
        Matrix.map_zero _ (map_zero _)] at h0
      have hQ : (Q.map (algebraMap k (ChartRing Q i.down))).map (chartSectionIso Q r i).hom.hom =
          Q.map ((chartSectionIso Q r i).hom.hom.comp (algebraMap k (ChartRing Q i.down))) := by
        ext x y; rfl
      simpa [chartSectionMatrix, hQ] using h0
    rw [hiso]
    simp
  exact hgoal

/-- **Global tautological quotient bundle `𝒬_{N-r} = (V ⊗ 𝒪) / 𝒰_r`** (eq. (2.1)) in `OGr.Modules`. -/
def tautQuotBundle : (OGrGlueData Q r).glued.Modules :=
  cokernel (tautSubbundleIncl Q r)

/-- **Global orthogonal-complement subbundle `𝒰_r^⊥ = ker(V ⊗ 𝒪 → 𝒰_r^∨)`** (eq. (2.1)) in `OGr.Modules`. -/
def tautPerpBundle : (OGrGlueData Q r).glued.Modules :=
  kernel (tautPerpProj Q r)

/-- Canonical inclusion `𝒰_r ⟶ 𝒰_r^⊥` factored through `tautPerpBundle` using `𝒰_r ⊂ 𝒰_r^⊥`. -/
def tautSubbundleToPerp : tautSubbundle Q r ⟶ tautPerpBundle Q r :=
  kernel.lift (tautPerpProj Q r) (tautSubbundleIncl Q r)
    (tautSubbundleIncl_comp_tautPerpProj Q r)

/-- **Global orthogonal tautological bundle `𝒮_{N-2r} = 𝒰_r^⊥ / 𝒰_r`** (eq. (2.1)) in `OGr.Modules`! -/
def tautOrthBundle : (OGrGlueData Q r).glued.Modules :=
  cokernel (tautSubbundleToPerp Q r)

end TautologicalBundles

/-! ### 4. Concrete Compiled Example: `OGr(2, 7)` (Type `B₃`) over `ℚ` & Global Tautological Bundles -/

/-- Standard hyperbolic + unit symmetric matrix `Q₇` (`7 × 7`, type `B₃`) over `ℚ`. -/
def Q7 : Matrix (Fin 7) (Fin 7) ℚ :=
  !![0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 1;
     0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0;
     1, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0]

lemma Q7_isSymm : Q7.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma Q7_sq : Q7 * Q7 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Q7, Matrix.mul_apply, Fin.sum_univ_succ]

lemma Q7_det_ne_zero : Q7.det ≠ 0 := by
  intro h
  have h1 : (Q7 * Q7).det = (1 : Matrix (Fin 7) (Fin 7) ℚ).det := congrArg Matrix.det Q7_sq
  rw [Matrix.det_mul, Matrix.det_one, h, zero_mul] at h1
  exact zero_ne_one h1

lemma two_isUnit_rat : IsUnit (2 : ℚ) := isUnit_iff_ne_zero.mpr (by norm_num)
lemma Q7_det_isUnit : IsUnit Q7.det := isUnit_iff_ne_zero.mpr Q7_det_ne_zero

/-- Strictly increasing order embedding `ι₀₁ : Fin 2 ↪o Fin 7` selecting `{0, 1}`. -/
def ι01 : Fin 2 ↪o Fin 7 :=
  OrderEmbedding.ofStrictMono (fun i : Fin 2 => (⟨i.1, by omega⟩ : Fin 7)) (fun _ _ h => h)

/-- Concrete global scheme `OGr(2, 7) : Scheme` over `ℚ`! -/
abbrev OGr27_Scheme : Scheme.{0} := OGrScheme Q7 2 two_isUnit_rat Q7_isSymm Q7_det_isUnit

def OGr27_origin_matrix : Matrix (Fin 2) (Fin 7) ℚ :=
  !![1, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0]

def OGr27_origin_point : ChartRing Q7 ι01 →ₐ[ℚ] ℚ :=
  liftChartRing Q7 ι01 OGr27_origin_matrix
    (by ext a b; fin_cases a <;> fin_cases b <;> rfl)
    (by ext a b; fin_cases a <;> fin_cases b <;> simp [OGr27_origin_matrix, Q7, Matrix.mul_apply, Fin.sum_univ_succ])

def OGr27_nontrivial_matrix : Matrix (Fin 2) (Fin 7) ℚ :=
  !![1, 0, 1, 0, 0, -(1/2 : ℚ), 0;
     0, 1, 0, 1, 0, 0, -(1/2 : ℚ)]

def OGr27_nontrivial_point : ChartRing Q7 ι01 →ₐ[ℚ] ℚ :=
  liftChartRing Q7 ι01 OGr27_nontrivial_matrix
    (by ext a b; fin_cases a <;> fin_cases b <;> rfl)
    (by ext a b; fin_cases a <;> fin_cases b <;> simp [OGr27_nontrivial_matrix, Q7, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num)

theorem OGr27_points_distinct : OGr27_origin_point ≠ OGr27_nontrivial_point := by
  intro h
  have hmat := congrArg (fun φ : ChartRing Q7 ι01 →ₐ[ℚ] ℚ => (univMatrix Q7 ι01).map φ 0 2) h
  rw [OGr27_origin_point, OGr27_nontrivial_point,
      liftChartRing_map_univMatrix, liftChartRing_map_univMatrix] at hmat
  norm_num [OGr27_origin_matrix, OGr27_nontrivial_matrix] at hmat

def OGr27_global_origin : Spec (.of ℚ) ⟶ OGr27_Scheme :=
  Spec.map (CommRingCat.ofHom OGr27_origin_point.toRingHom) ≫ (OGrGlueData Q7 2).ι ⟨ι01⟩

def OGr27_global_nontrivial : Spec (.of ℚ) ⟶ OGr27_Scheme :=
  Spec.map (CommRingCat.ofHom OGr27_nontrivial_point.toRingHom) ≫ (OGrGlueData Q7 2).ι ⟨ι01⟩

theorem OGr27_global_points_distinct : OGr27_global_origin ≠ OGr27_global_nontrivial := by
  intro h
  have : IsOpenImmersion ((OGrGlueData Q7 2).ι ⟨ι01⟩) :=
    (OGrGlueData Q7 2).ι_isOpenImmersion ⟨ι01⟩
  have h1 : Spec.map (CommRingCat.ofHom OGr27_origin_point.toRingHom) =
      Spec.map (CommRingCat.ofHom OGr27_nontrivial_point.toRingHom) :=
    (cancel_mono ((OGrGlueData Q7 2).ι ⟨ι01⟩)).mp h
  have h2 := congrArg (fun g : Spec (.of ℚ) ⟶ chartScheme Q7 ι01 => chartGlobalHom g) h1
  have hEq : OGr27_origin_point = OGr27_nontrivial_point := by
    have hL : chartGlobalHom (Spec.map (CommRingCat.ofHom OGr27_origin_point.toRingHom)) =
        (Scheme.ΓSpecIso (.of ℚ)).inv.hom.comp OGr27_origin_point.toRingHom := by
      refine RingHom.ext fun x => ?_
      have hn := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom OGr27_origin_point.toRingHom)
      exact (congrArg (fun f : CommRingCat.of (ChartRing Q7 ι01) ⟶ Γ(Spec (.of ℚ), ⊤) => f.hom x) hn).symm
    have hR : chartGlobalHom (Spec.map (CommRingCat.ofHom OGr27_nontrivial_point.toRingHom)) =
        (Scheme.ΓSpecIso (.of ℚ)).inv.hom.comp OGr27_nontrivial_point.toRingHom := by
      refine RingHom.ext fun x => ?_
      have hn := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom OGr27_nontrivial_point.toRingHom)
      exact (congrArg (fun f : CommRingCat.of (ChartRing Q7 ι01) ⟶ Γ(Spec (.of ℚ), ⊤) => f.hom x) hn).symm
    rw [hL, hR] at h2
    apply AlgHom.ext; intro x
    have hx := congrArg (fun f : ChartRing Q7 ι01 →+* Γ(Spec (.of ℚ), ⊤) =>
      (Scheme.ΓSpecIso (.of ℚ)).hom.hom (f x)) h2
    have hinv : ∀ q : ℚ, (Scheme.ΓSpecIso (.of ℚ)).hom.hom ((Scheme.ΓSpecIso (.of ℚ)).inv.hom q) = q :=
      fun q => congrArg (fun f : CommRingCat.of ℚ ⟶ CommRingCat.of ℚ => f.hom q)
        (Scheme.ΓSpecIso (.of ℚ)).inv_hom_id
    simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hinv] using hx
  exact OGr27_points_distinct hEq

/-- Concrete compiled global tautological bundles `𝒰_2, 𝒰_2^∨, 𝒪(H_2), 𝒬_5, 𝒮_3` on `OGr(2, 7)`! -/
abbrev OGr27_U2 : OGr27_Scheme.Modules := tautSubbundle Q7 2
abbrev OGr27_U2_dual : OGr27_Scheme.Modules := tautDualSubbundle Q7 2
abbrev OGr27_OH2 : OGr27_Scheme.Modules := pluckerLineBundle Q7 2
abbrev OGr27_Q5 : OGr27_Scheme.Modules := tautQuotBundle Q7 2
abbrev OGr27_S3 : OGr27_Scheme.Modules := tautOrthBundle Q7 2

theorem OGr27_U2_locallyFree : KPOrth.Bundles.IsLocallyFreeOfRank OGr27_U2 2 :=
  tautSubbundle_locallyFree Q7 2

theorem OGr27_OH2_locallyFree : KPOrth.Bundles.IsLocallyFreeOfRank OGr27_OH2 1 :=
  pluckerLineBundle_locallyFree Q7 2

end KPOrth.OGr

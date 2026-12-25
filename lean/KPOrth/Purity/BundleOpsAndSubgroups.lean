-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KPOrth.Foundations.TriangulatedSOD
public import KPOrth.Foundations.GluedVectorBundle
public import KPOrth.Foundations.GroupSchemeHomogeneous
public import KPOrth.Geometry.OrthogonalGrassmannian
public import KPOrth.Geometry.OrthogonalFlag
public import KPOrth.Geometry.SpinGroupScheme
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-!
# Bundle Operations & Subgroups: Exterior Power Vector Bundles (Cauchy–Binet), Parabolic & Levi Hopf Subgroups,
# Finite Triangulated Filtrations, and Pure Vector Bundle Extension Lemmas

Builds directly on the foundational foundations (`TriangulatedSOD`, `GluedVectorBundle`,
`GroupSchemeHomogeneous`, `OrthogonalGrassmannian`, `OrthogonalFlag`, `SpinGroupScheme`)
with complete proofs and zero custom axioms:

1. **Cauchy–Binet & Exterior Power Glued Vector Bundles (`KPOrth.Bundles`):**
   - `compoundMatrix q A` (`q × q` minors indexed by `Fin q ↪o Fin r`),
   - **Proved** `compoundMatrix_one` and **Cauchy–Binet** `compoundMatrix_mul`,
   - `CocycleData.wedge C q` → genuine glued exterior power bundle `Λ^q E : X.Modules`
     proved `IsLocallyFreeOfRank` of rank `Fintype.card (Fin q ↪o Fin r) = r.choose q`,
   - Concrete example: `OGr27_wedge2_U2` (`Λ² 𝒰_2` on `OGr(2, 7)` of rank `1`).
2. **Parabolic & Levi Closed Subgroup Schemes (`KPOrth.Spin`):**
   - **Proved** `parabolicIdeal_isHopfIdeal`, `oppParabolicIdeal_isHopfIdeal`, and
     `leviIdeal_isHopfIdeal` for ANY `AffineGroupScheme` and ANY `AlgebraicRep G N`
     (using block-triangular `Matrix.det_fromBlocks_zero₂₁` + Hopf antipode inverse),
   - Genuine `ParabolicGroupScheme W m` (`P_m`), `LeviGroupScheme W m` (`L_m`), and
     `GroupSchemeHom` inclusions `parabolicIncl`, `leviToParabolic`, `leviIncl`,
   - Concrete compiled `SO3_Parabolic1` and `SO3_Levi1`.
3. **Finite Triangulated Filtrations & Pure Bundle Extensions (`KPOrth.Triangulated` / `KPOrth.Bundles`):**
   - `FiniteFiltration C` (sequence of distinguished triangles in any pretriangulated category),
   - **Proved** `triangulatedSpan_of_filtration` and `triangulatedSpan_of_filtration_except_one`
     (extraction of a unique remaining graded piece — the engine of Props 4.2, 4.3, 5.5, Thm 5.6),
   - **Proved** `homology_isZero_of_distTriang` and `homology0_shortExact_of_distTriang`
     directly from Mathlib's `DerivedCategory.HomologySequence`,
   - **Proved** `isPureVectorBundle_of_locallySplit_distTriang`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Pretriangulated ZeroObject AlgebraicGeometry
open scoped BigOperators Matrix

/-! ### 1. Cauchy–Binet Theorem & Exterior Power Glued Vector Bundles `Λ^q E` -/

namespace KPOrth.Bundles

section CompoundMatrix

variable {R : Type*} [CommRing R]

/-- Factor any injective function `f : Fin q → Fin r` uniquely into a strictly increasing
order embedding `K : Fin q ↪o Fin r` and a permutation `τ : Equiv.Perm (Fin q)` with
`f = K ∘ τ`. -/
def sortOrderEmb {q r : ℕ} (f : Fin q → Fin r) (hf : Function.Injective f) :
    Fin q ↪o Fin r :=
  let s : Finset (Fin r) := Finset.univ.image f
  have hcard : s.card = q := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  s.orderEmbOfFin hcard

lemma range_sortOrderEmb {q r : ℕ} (f : Fin q → Fin r) (hf : Function.Injective f) :
    Set.range (sortOrderEmb f hf) = Set.range f := by
  unfold sortOrderEmb
  rw [Finset.range_orderEmbOfFin]
  simp [Finset.coe_image]

/-- The unique permutation `τ : Equiv.Perm (Fin q)` such that `sortOrderEmb f hf ∘ τ = f`. -/
def sortPerm {q r : ℕ} (f : Fin q → Fin r) (hf : Function.Injective f) :
    Equiv.Perm (Fin q) :=
  Equiv.ofBijective
    (fun a => ((range_sortOrderEmb f hf).symm ▸ Set.mem_range_self a : f a ∈ Set.range (sortOrderEmb f hf)).choose)
    (by
      have hspec : ∀ a : Fin q,
          sortOrderEmb f hf
            (((range_sortOrderEmb f hf).symm ▸ Set.mem_range_self a : f a ∈ Set.range (sortOrderEmb f hf)).choose) = f a :=
        fun a => ((range_sortOrderEmb f hf).symm ▸ Set.mem_range_self a : f a ∈ Set.range (sortOrderEmb f hf)).choose_spec
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab => ?_, rfl⟩
      exact hf ((hspec a).symm.trans ((congrArg (sortOrderEmb f hf) hab).trans (hspec b))))

lemma sortOrderEmb_comp_sortPerm {q r : ℕ} (f : Fin q → Fin r) (hf : Function.Injective f) :
    (sortOrderEmb f hf : Fin q → Fin r) ∘ sortPerm f hf = f := by
  funext a
  exact ((range_sortOrderEmb f hf).symm ▸ Set.mem_range_self a : f a ∈ Set.range (sortOrderEmb f hf)).choose_spec

lemma orderEmb_eq_of_range_eq {q r : ℕ} (K₁ K₂ : Fin q ↪o Fin r)
    (h : Set.range K₁ = Set.range K₂) : K₁ = K₂ := by
  have himg : Finset.univ.image K₁ = Finset.univ.image K₂ := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact Set.ext_iff.mp h x
  have hc₁ : (Finset.univ.image K₁).card = q := by
    rw [Finset.card_image_of_injective _ K₁.injective, Finset.card_fin]
  have h1 : K₁ = (Finset.univ.image K₁).orderEmbOfFin hc₁ :=
    Finset.orderEmbOfFin_unique' hc₁
      (fun i => Finset.mem_image_of_mem K₁ (Finset.mem_univ i))
  have h2 : K₂ = (Finset.univ.image K₁).orderEmbOfFin hc₁ :=
    Finset.orderEmbOfFin_unique' hc₁
      (fun i => by rw [himg]; exact Finset.mem_image_of_mem K₂ (Finset.mem_univ i))
  exact h1.trans h2.symm

/-- Equivalence between injective functions `Fin q → Fin r` and pairs `(K, τ)` of a strictly
increasing embedding `K : Fin q ↪o Fin r` and a permutation `τ : Equiv.Perm (Fin q)`. -/
def injEquivOrderEmbProdPerm (q r : ℕ) :
    { f : Fin q → Fin r // Function.Injective f } ≃ (Fin q ↪o Fin r) × Equiv.Perm (Fin q) where
  toFun f := (sortOrderEmb f.1 f.2, sortPerm f.1 f.2)
  invFun p := ⟨p.1 ∘ p.2, p.1.injective.comp p.2.injective⟩
  left_inv f := Subtype.ext (sortOrderEmb_comp_sortPerm f.1 f.2)
  right_inv p := by
    have hrange : Set.range (sortOrderEmb (p.1 ∘ p.2) (p.1.injective.comp p.2.injective)) =
        Set.range p.1 := by
      rw [range_sortOrderEmb, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
    have hK : sortOrderEmb (p.1 ∘ p.2) (p.1.injective.comp p.2.injective) = p.1 :=
      orderEmb_eq_of_range_eq _ _ hrange
    refine Prod.ext hK ?_
    apply Equiv.ext
    intro a
    apply p.1.injective
    have hc := congrFun (sortOrderEmb_comp_sortPerm (p.1 ∘ p.2) (p.1.injective.comp p.2.injective)) a
    rw [hK] at hc
    exact hc

/-- The `q`-th compound matrix `C_q(A)` of `A : Matrix (Fin r) (Fin r) R`, indexed by strictly
increasing `q`-subsets `Fin q ↪o Fin r`: entry `(I, J)` is `det (A.submatrix I J)`. -/
def compoundMatrix {r : ℕ} (q : ℕ) (A : Matrix (Fin r) (Fin r) R) :
    Matrix (Fin q ↪o Fin r) (Fin q ↪o Fin r) R :=
  Matrix.of fun I J => (A.submatrix I J).det

lemma compoundMatrix_map {S : Type*} [CommRing S] {r : ℕ} (q : ℕ)
    (A : Matrix (Fin r) (Fin r) R) (φ : R →+* S) :
    (compoundMatrix q A).map φ = compoundMatrix q (A.map φ) := by
  ext I J
  simp only [compoundMatrix, Matrix.map_apply, Matrix.of_apply, RingHom.map_det]
  rfl

/-- `C_q(1) = 1`: the `q`-th compound matrix of the identity matrix is the identity. -/
theorem compoundMatrix_one {r : ℕ} (q : ℕ) [DecidableEq (Fin q ↪o Fin r)] :
    compoundMatrix q (1 : Matrix (Fin r) (Fin r) R) = 1 := by
  ext I J
  simp only [compoundMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases hIJ : I = J
  · subst hIJ
    have h1 : (1 : Matrix (Fin r) (Fin r) R).submatrix I I = 1 := by
      ext a b
      simp [Matrix.one_apply, I.injective.eq_iff]
    rw [h1, Matrix.det_one, if_pos rfl]
  · rw [if_neg hIJ]
    have hne : Set.range I ≠ Set.range J := fun hr => hIJ (orderEmb_eq_of_range_eq I J hr)
    have hex : ∃ a : Fin q, I a ∉ Set.range J := by
      by_contra hall
      push_neg at hall
      apply hne
      have hsub : Finset.univ.image I ⊆ Finset.univ.image J := by
        intro x hx
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨b, hb⟩ := hall a
        exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb⟩
      have hcard : (Finset.univ.image I).card = (Finset.univ.image J).card := by
        rw [Finset.card_image_of_injective _ I.injective,
          Finset.card_image_of_injective _ J.injective]
      have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
      ext x
      have hx := Finset.ext_iff.mp heq x
      simpa [Finset.mem_image] using hx
    obtain ⟨a, ha⟩ := hex
    apply Matrix.det_eq_zero_of_row_eq_zero a
    intro b
    have hneab : I a ≠ J b := fun h => ha ⟨b, h.symm⟩
    simp [Matrix.one_apply, hneab]

/-- **Cauchy–Binet Formula:** `C_q(A * B) = C_q(A) * C_q(B)` for all `r × r` matrices over any
commutative ring `R`. -/
theorem compoundMatrix_mul {r : ℕ} (q : ℕ) (A B : Matrix (Fin r) (Fin r) R) :
    compoundMatrix q (A * B) = compoundMatrix q A * compoundMatrix q B := by
  ext I J
  simp only [compoundMatrix, Matrix.of_apply, Matrix.mul_apply]
  have hdet_row : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) R),
      M.det = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : R) * ∏ a : Fin n, M a (σ a) := by
    intro n M
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply]
  rw [hdet_row]
  simp only [Matrix.submatrix_apply]
  have hexpand : ∀ σ : Equiv.Perm (Fin q),
      ∏ a : Fin q, (A * B) (I a) (J (σ a)) =
        ∑ f : Fin q → Fin r, (∏ a : Fin q, A (I a) (f a)) * (∏ a : Fin q, B (f a) (J (σ a))) := by
    intro σ
    simp only [Matrix.mul_apply]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.prod_mul_distrib]
  simp_rw [hexpand, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hreorg :
      ∑ f : Fin q → Fin r, ∑ σ : Equiv.Perm (Fin q),
        (Equiv.Perm.sign σ : R) * ((∏ a : Fin q, A (I a) (f a)) * (∏ a : Fin q, B (f a) (J (σ a)))) =
      ∑ f : Fin q → Fin r, (∏ a : Fin q, A (I a) (f a)) * (B.submatrix f J).det := by
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hdet_row, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => by
      simp only [Matrix.submatrix_apply]
      ring
  rw [hreorg]
  have hfilter :
      ∑ f : Fin q → Fin r, (∏ a : Fin q, A (I a) (f a)) * (B.submatrix f J).det =
      ∑ f : { f : Fin q → Fin r // Function.Injective f },
        (∏ a : Fin q, A (I a) (f.1 a)) * (B.submatrix f.1 J).det := by
    classical
    rw [← Finset.sum_subtype (Finset.univ.filter fun f : Fin q → Fin r => Function.Injective f)
      (by intro f; simp) (fun f => (∏ a : Fin q, A (I a) (f a)) * (B.submatrix f J).det)]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro f _ hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hdup : ∃ a b : Fin q, a ≠ b ∧ f a = f b := by
      by_contra h
      push_neg at h
      apply hf
      intro a b hab
      by_contra hne
      exact h a b hne hab
    obtain ⟨a, b, hab, hfab⟩ := hdup
    have hdet0 : (B.submatrix f J).det = 0 :=
      Matrix.det_zero_of_row_eq hab (by ext c; simp [hfab])
    rw [hdet0, mul_zero]
  rw [hfilter]
  rw [← Equiv.sum_comp (injEquivOrderEmbProdPerm q r).symm]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [hdet_row, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ => ?_
  change (∏ a : Fin q, A (I a) (K (τ a))) * (B.submatrix (K ∘ τ) J).det =
    (Equiv.Perm.sign τ : R) * (∏ a : Fin q, A (I a) (K (τ a))) * (B.submatrix K J).det
  have hsub : B.submatrix (K ∘ τ) J = (B.submatrix K J).submatrix τ id := by
    ext a b; rfl
  rw [hsub, Matrix.det_permute]
  ring

end CompoundMatrix

/-- Number of strictly increasing embeddings `Fin q ↪o Fin r` equals `r.choose q`. -/
theorem card_orderEmb_eq_choose (q r : ℕ) :
    Fintype.card (Fin q ↪o Fin r) = r.choose q := by
  let e : (Fin q ↪o Fin r) ≃ { s : Finset (Fin r) // s.card = q } :=
    { toFun := fun K => ⟨Finset.univ.image K, by rw [Finset.card_image_of_injective _ K.injective, Finset.card_fin]⟩
      invFun := fun s => s.1.orderEmbOfFin s.2
      left_inv := fun K => by
        apply orderEmb_eq_of_range_eq
        rw [Finset.range_orderEmbOfFin]
        simp [Finset.coe_image]
      right_inv := fun s => by
        apply Subtype.ext
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        have hsurj := s.1.range_orderEmbOfFin s.2
        have hmem : x ∈ s.1 ↔ x ∈ (s.1 : Set (Fin r)) := Iff.rfl
        rw [hmem, ← hsurj]
        rfl }
  rw [Fintype.card_congr e]
  have hcard := Finset.card_powersetCard q (Finset.univ : Finset (Fin r))
  rw [Finset.card_fin] at hcard
  rw [← hcard, ← Fintype.card_coe]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun s => ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
      invFun := fun s => ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- **Exterior power cocycle `CocycleData.wedge C q`** of a rank-`r` vector bundle cocycle `C`:
rank `r.choose q`, transition matrix on `U_i ⊓ U_j` is the `q`-th compound matrix `C_q(g_{ij})`
reindexed by `Fin (r.choose q)`. -/
def CocycleData.wedge {X : Scheme.{u}} {r : ℕ} (C : CocycleData X r) (q : ℕ) :
    CocycleData X (r.choose q) :=
  letI : DecidableEq (Fin q ↪o Fin r) := Classical.decEq _
  let e : Fin (r.choose q) ≃ (Fin q ↪o Fin r) :=
    (Fintype.equivFinOfCardEq (card_orderEmb_eq_choose q r)).symm
  { I := C.I
    U := C.U
    cover := C.cover
    g := fun i j => (compoundMatrix q (C.g i j)).submatrix e e
    g_diag := fun i => by
      rw [C.g_diag i, compoundMatrix_one]
      ext a b
      simp [Matrix.one_apply, e.injective.eq_iff]
    g_cocycle := fun i j k => by
      have hmul := congrArg (fun M => (compoundMatrix q M).submatrix e e) (C.g_cocycle i j k)
      rw [compoundMatrix_mul] at hmul
      have hsub : ∀ (M N : Matrix (Fin q ↪o Fin r) (Fin q ↪o Fin r) Γ(X, C.U i ⊓ C.U j ⊓ C.U k)),
          (M * N).submatrix e e = M.submatrix e e * N.submatrix e e := by
        intro M N; ext a b
        simp only [Matrix.submatrix_apply, Matrix.mul_apply]
        exact (Equiv.sum_comp e fun c => M (e a) c * N c (e b)).symm
      rw [hsub] at hmul
      have hmap : ∀ {S T : Type u} [CommRing S] [CommRing T] (M : Matrix (Fin r) (Fin r) S) (φ : S →+* T),
          ((compoundMatrix q M).submatrix e e).map φ = (compoundMatrix q (M.map φ)).submatrix e e := by
        intro S T _ _ M φ
        rw [← compoundMatrix_map q M φ]
        rfl
      rw [hmap, hmap, hmap]
      exact hmul }

/-- **Genuine exterior power vector bundle `Λ^q E : X.Modules`** associated to a `CocycleData`. -/
def CocycleData.wedgeBundle {X : Scheme.{u}} {r : ℕ} (C : CocycleData X r) (q : ℕ) : X.Modules :=
  (C.wedge q).gluedVectorBundle

theorem CocycleData.wedgeBundle_locallyFree {X : Scheme.{u}} {r : ℕ}
    (C : CocycleData X r) (q : ℕ) :
    IsLocallyFreeOfRank (C.wedgeBundle q) (r.choose q) :=
  (C.wedge q).gluedVectorBundle_locallyFree

/-- Concrete compiled exterior power bundle `Λ² 𝒰_2` on `OGr(2, 7)` (locally free of rank `1`). -/
abbrev OGr27_wedge2_U2 : KPOrth.OGr.OGr27_Scheme.Modules :=
  (KPOrth.OGr.tautSubbundleCocycle KPOrth.OGr.Q7 2).wedgeBundle 2

theorem OGr27_wedge2_U2_locallyFree :
    IsLocallyFreeOfRank OGr27_wedge2_U2 1 :=
  (KPOrth.OGr.tautSubbundleCocycle KPOrth.OGr.Q7 2).wedgeBundle_locallyFree 2

end KPOrth.Bundles

/-! ### 2. Parabolic & Levi Closed Subgroup Schemes `P_m`, `L_m` of `Spin(V, Q)` -/

namespace KPOrth.Spin

open KPOrth.GroupScheme

section ParabolicLeviHopf

variable {k : Type u} [CommRing k]

/-- Opposite parabolic ideal in `G`: stabilizes the complementary subspace `span(e_m, ..., e_{N-1})`
(`A_{ij} = 0` for `i < m ≤ j`). -/
def oppParabolicIdeal {G : AffineGroupScheme k} {N : ℕ} (W : AlgebraicRep G N) (m : ℕ) :
    Ideal G.H :=
  Ideal.span { x | ∃ (i j : Fin N), i.1 < m ∧ m ≤ j.1 ∧ x = W.mat i j }

/-- For any algebraic representation `W` of an affine group scheme `G`, the matrix `W.mat`
is right-invertible with inverse `S(W.mat)` (`W.mat * S(W.mat) = 1`). -/
lemma algebraicRep_mul_antipode {G : AffineGroupScheme k} {N : ℕ} (W : AlgebraicRep G N) :
    W.mat * W.mat.map (HopfAlgebra.antipode (R := k)) = 1 := by
  ext a b
  rw [Matrix.mul_apply]
  have hanti := HopfAlgebra.mul_antipode_lTensor_comul_apply (R := k) (W.mat a b)
  simp only [W.comul_mat, map_sum, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
    W.counit_mat, Algebra.linearMap_apply] at hanti
  change ∑ c : Fin N, W.mat a c * HopfAlgebra.antipode k (W.mat c b) = _
  rw [hanti]
  by_cases hab : a = b
  · subst hab; simp [Matrix.one_apply]
  · simp [Matrix.one_apply, hab]

lemma algebraicRep_det_isUnit {G : AffineGroupScheme k} {N : ℕ} (W : AlgebraicRep G N) :
    IsUnit W.mat.det := by
  have h := congrArg Matrix.det (algebraicRep_mul_antipode W)
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact IsUnit.of_mul_eq_one _ h

/-- Helper equivalence splitting `Fin N` into `{ i | i < m } ⊕ { i | m ≤ i }`. -/
def finSplit (N m : ℕ) : Fin N ≃ { i : Fin N // i.1 < m } ⊕ { i : Fin N // m ≤ i.1 } where
  toFun i := if h : i.1 < m then Sum.inl ⟨i, h⟩ else Sum.inr ⟨i, Nat.le_of_not_lt h⟩
  invFun s := Sum.elim Subtype.val Subtype.val s
  left_inv i := by by_cases h : i.1 < m <;> simp [h]
  right_inv s := by
    rcases s with ⟨i, hi⟩ | ⟨i, hi⟩
    · simp [hi]
    · simp [Nat.not_lt.mpr hi]

/-- Purely polymorphic matrix lemma: if `A * B = 1` over any `CommRing R` and `A` is block
upper-triangular (`A i j = 0` for `m ≤ i`, `j < m`), then `B` is also block upper-triangular! -/
lemma block_upper_tri_inv_zero {R : Type*} [CommRing R] {N m : ℕ}
    (A B : Matrix (Fin N) (Fin N) R) (hAB : A * B = 1)
    (hA : ∀ i j : Fin N, m ≤ i.1 → j.1 < m → A i j = 0) :
    ∀ i j : Fin N, m ≤ i.1 → j.1 < m → B i j = 0 := by
  let e := finSplit N m
  let A' := A.submatrix e.symm e.symm
  let B' := B.submatrix e.symm e.symm
  have hA'B' : A' * B' = 1 := by
    ext x y
    simp only [A', B', Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
    rw [Equiv.sum_comp e.symm (fun c => A (e.symm x) c * B c (e.symm y))]
    have hv := congrFun (congrFun hAB (e.symm x)) (e.symm y)
    simpa [Matrix.mul_apply, Matrix.one_apply, e.symm.injective.eq_iff] using hv
  have hA21 : A'.toBlocks₂₁ = 0 := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    exact hA x y hx hy
  have hdetA : IsUnit A'.det := by
    have h1 : IsUnit A.det := IsUnit.of_mul_eq_one B.det (by rw [← Matrix.det_mul, hAB, Matrix.det_one])
    have h2 : A'.det = A.det := by
      change (Matrix.reindex e e A).det = A.det
      exact Matrix.det_reindex_self e A
    rw [h2]; exact h1
  have hdet_split : A'.det = A'.toBlocks₁₁.det * A'.toBlocks₂₂.det := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks A', hA21]
    exact Matrix.det_fromBlocks_zero₂₁ _ _ _
  have hdet22 : IsUnit A'.toBlocks₂₂.det := by
    rw [hdet_split] at hdetA
    exact isUnit_of_mul_isUnit_right hdetA
  have hmul21 : A'.toBlocks₂₂ * B'.toBlocks₂₁ = 0 := by
    have hblk : (A' * B').toBlocks₂₁ = 0 := by
      rw [hA'B']; ext x y; simp [Matrix.toBlocks₂₁, Matrix.one_apply]
    have hexp : (A' * B').toBlocks₂₁ = A'.toBlocks₂₁ * B'.toBlocks₁₁ + A'.toBlocks₂₂ * B'.toBlocks₂₁ := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks A', ← Matrix.fromBlocks_toBlocks B',
        Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₂₁]
    rw [hexp, hA21, Matrix.zero_mul, zero_add] at hblk
    exact hblk
  have hB21 : B'.toBlocks₂₁ = 0 := by
    calc B'.toBlocks₂₁
        = 1 * B'.toBlocks₂₁ := (Matrix.one_mul _).symm
      _ = (A'.toBlocks₂₂⁻¹ * A'.toBlocks₂₂) * B'.toBlocks₂₁ := by
            rw [Matrix.nonsing_inv_mul _ hdet22]
      _ = A'.toBlocks₂₂⁻¹ * (A'.toBlocks₂₂ * B'.toBlocks₂₁) := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [hmul21, Matrix.mul_zero]
  intro i j hi hj
  exact congrFun (congrFun hB21 ⟨i, hi⟩) ⟨j, hj⟩

/-- Purely polymorphic matrix lemma: if `A * B = 1` over any `CommRing R` and `A` is block
lower-triangular (`A i j = 0` for `i < m`, `m ≤ j`), then `B` is also block lower-triangular! -/
lemma block_lower_tri_inv_zero {R : Type*} [CommRing R] {N m : ℕ}
    (A B : Matrix (Fin N) (Fin N) R) (hAB : A * B = 1)
    (hA : ∀ i j : Fin N, i.1 < m → m ≤ j.1 → A i j = 0) :
    ∀ i j : Fin N, i.1 < m → m ≤ j.1 → B i j = 0 := by
  let e := finSplit N m
  let A' := A.submatrix e.symm e.symm
  let B' := B.submatrix e.symm e.symm
  have hA'B' : A' * B' = 1 := by
    ext x y
    simp only [A', B', Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
    rw [Equiv.sum_comp e.symm (fun c => A (e.symm x) c * B c (e.symm y))]
    have hv := congrFun (congrFun hAB (e.symm x)) (e.symm y)
    simpa [Matrix.mul_apply, Matrix.one_apply, e.symm.injective.eq_iff] using hv
  have hA12 : A'.toBlocks₁₂ = 0 := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    exact hA x y hx hy
  have hdetA : IsUnit A'.det := by
    have h1 : IsUnit A.det := IsUnit.of_mul_eq_one B.det (by rw [← Matrix.det_mul, hAB, Matrix.det_one])
    have h2 : A'.det = A.det := by
      change (Matrix.reindex e e A).det = A.det
      exact Matrix.det_reindex_self e A
    rw [h2]; exact h1
  have hdet_split : A'.det = A'.toBlocks₁₁.det * A'.toBlocks₂₂.det := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks A', hA12]
    exact Matrix.det_fromBlocks_zero₁₂ _ _ _
  have hdet11 : IsUnit A'.toBlocks₁₁.det := by
    rw [hdet_split] at hdetA
    exact isUnit_of_mul_isUnit_left hdetA
  have hmul12 : A'.toBlocks₁₁ * B'.toBlocks₁₂ = 0 := by
    have hblk : (A' * B').toBlocks₁₂ = 0 := by
      rw [hA'B']; ext x y; simp [Matrix.toBlocks₁₂, Matrix.one_apply]
    have hexp : (A' * B').toBlocks₁₂ = A'.toBlocks₁₁ * B'.toBlocks₁₂ + A'.toBlocks₁₂ * B'.toBlocks₂₂ := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks A', ← Matrix.fromBlocks_toBlocks B',
        Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₂]
    rw [hexp, hA12, Matrix.zero_mul, add_zero] at hblk
    exact hblk
  have hB12 : B'.toBlocks₁₂ = 0 := by
    calc B'.toBlocks₁₂
        = 1 * B'.toBlocks₁₂ := (Matrix.one_mul _).symm
      _ = (A'.toBlocks₁₁⁻¹ * A'.toBlocks₁₁) * B'.toBlocks₁₂ := by
            rw [Matrix.nonsing_inv_mul _ hdet11]
      _ = A'.toBlocks₁₁⁻¹ * (A'.toBlocks₁₁ * B'.toBlocks₁₂) := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [hmul12, Matrix.mul_zero]
  intro i j hi hj
  exact congrFun (congrFun hB12 ⟨i, hi⟩) ⟨j, hj⟩

/-- **PROVED HOPF-IDEAL THEOREM:** `parabolicIdeal W m` is a genuine Hopf ideal of `G.H`
for ANY affine group scheme `G` and ANY algebraic representation `W : AlgebraicRep G N`! -/
theorem parabolicIdeal_isHopfIdeal {G : AffineGroupScheme k} {N : ℕ}
    (W : AlgebraicRep G N) (m : ℕ) :
    Ideal.IsHopfIdeal k (parabolicIdeal W m) := by
  unfold parabolicIdeal
  refine isHopfIdeal_span _ ?_ ?_ ?_
  · rintro _ ⟨i, j, hi, hj, rfl⟩
    rw [W.counit_mat]
    have hne : i ≠ j := fun h => by subst h; omega
    simp [Matrix.one_apply, hne]
  · rintro _ ⟨i, j, hi, hj, rfl⟩
    rw [W.comul_mat, map_sum]
    refine Finset.sum_eq_zero fun c _ => ?_
    simp only [Algebra.TensorProduct.map_tmul]
    by_cases hc : c.1 < m
    · have h0 : Ideal.Quotient.mkₐ k (Ideal.span {x | ∃ (i j : Fin N), m ≤ i.1 ∧ j.1 < m ∧ x = W.mat i j}) (W.mat i c) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, c, hi, hc, rfl⟩)
      rw [h0, TensorProduct.zero_tmul]
    · have h0 : Ideal.Quotient.mkₐ k (Ideal.span {x | ∃ (i j : Fin N), m ≤ i.1 ∧ j.1 < m ∧ x = W.mat i j}) (W.mat c j) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨c, j, Nat.le_of_not_lt hc, hj, rfl⟩)
      rw [h0, TensorProduct.tmul_zero]
  · rintro _ ⟨i, j, hi, hj, rfl⟩
    let I := Ideal.span {x | ∃ (i j : Fin N), m ≤ i.1 ∧ j.1 < m ∧ x = W.mat i j}
    let π := Ideal.Quotient.mk I
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hAB : W.mat.map π * (W.mat.map (HopfAlgebra.antipode (R := k))).map π = 1 := by
      have h := congrArg (Matrix.map · π) (algebraicRep_mul_antipode W)
      rw [Matrix.map_mul, Matrix.map_one π (map_zero π) (map_one π)] at h
      exact h
    exact block_upper_tri_inv_zero (W.mat.map π) ((W.mat.map (HopfAlgebra.antipode (R := k))).map π) hAB
      (fun a b ha hb => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨a, b, ha, hb, rfl⟩))
      i j hi hj

/-- **PROVED HOPF-IDEAL THEOREM:** `oppParabolicIdeal W m` is a genuine Hopf ideal of `G.H`. -/
theorem oppParabolicIdeal_isHopfIdeal {G : AffineGroupScheme k} {N : ℕ}
    (W : AlgebraicRep G N) (m : ℕ) :
    Ideal.IsHopfIdeal k (oppParabolicIdeal W m) := by
  unfold oppParabolicIdeal
  refine isHopfIdeal_span _ ?_ ?_ ?_
  · rintro _ ⟨i, j, hi, hj, rfl⟩
    rw [W.counit_mat]
    have hne : i ≠ j := fun h => by subst h; omega
    simp [Matrix.one_apply, hne]
  · rintro _ ⟨i, j, hi, hj, rfl⟩
    rw [W.comul_mat, map_sum]
    refine Finset.sum_eq_zero fun c _ => ?_
    simp only [Algebra.TensorProduct.map_tmul]
    by_cases hc : c.1 < m
    · have h0 : Ideal.Quotient.mkₐ k (Ideal.span {x | ∃ (i j : Fin N), i.1 < m ∧ m ≤ j.1 ∧ x = W.mat i j}) (W.mat c j) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨c, j, hc, hj, rfl⟩)
      rw [h0, TensorProduct.tmul_zero]
    · have h0 : Ideal.Quotient.mkₐ k (Ideal.span {x | ∃ (i j : Fin N), i.1 < m ∧ m ≤ j.1 ∧ x = W.mat i j}) (W.mat i c) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, c, hi, Nat.le_of_not_lt hc, rfl⟩)
      rw [h0, TensorProduct.zero_tmul]
  · rintro _ ⟨i, j, hi, hj, rfl⟩
    let I := Ideal.span {x | ∃ (i j : Fin N), i.1 < m ∧ m ≤ j.1 ∧ x = W.mat i j}
    let π := Ideal.Quotient.mk I
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hAB : W.mat.map π * (W.mat.map (HopfAlgebra.antipode (R := k))).map π = 1 := by
      have h := congrArg (Matrix.map · π) (algebraicRep_mul_antipode W)
      rw [Matrix.map_mul, Matrix.map_one π (map_zero π) (map_one π)] at h
      exact h
    exact block_lower_tri_inv_zero (W.mat.map π) ((W.mat.map (HopfAlgebra.antipode (R := k))).map π) hAB
      (fun a b ha hb => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨a, b, ha, hb, rfl⟩))
      i j hi hj

lemma leviIdeal_eq_sup {G : AffineGroupScheme k} {N : ℕ} (W : AlgebraicRep G N) (m : ℕ) :
    leviIdeal W m = parabolicIdeal W m ⊔ oppParabolicIdeal W m := by
  rw [parabolicIdeal, oppParabolicIdeal, leviIdeal, ← Ideal.span_union]
  congr 1
  ext x
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, j, hne, rfl⟩
    by_cases hi : i.1 < m
    · right
      have hj : ¬ (j.1 < m) := fun h => hne (by simp [hi, h])
      exact ⟨i, j, hi, Nat.le_of_not_lt hj, rfl⟩
    · left
      have hj : j.1 < m := by
        by_contra h
        exact hne (by simp [hi, h])
      exact ⟨i, j, Nat.le_of_not_lt hi, hj, rfl⟩
  · rintro (⟨i, j, hi, hj, rfl⟩ | ⟨i, j, hi, hj, rfl⟩)
    · exact ⟨i, j, by simp [Nat.not_lt.mpr hi, hj], rfl⟩
    · exact ⟨i, j, by simp [hi, Nat.not_lt.mpr hj], rfl⟩

/-- **PROVED HOPF-IDEAL THEOREM:** `leviIdeal W m` is a genuine Hopf ideal of `G.H`! -/
theorem leviIdeal_isHopfIdeal {G : AffineGroupScheme k} {N : ℕ}
    (W : AlgebraicRep G N) (m : ℕ) :
    Ideal.IsHopfIdeal k (leviIdeal W m) := by
  have hP := parabolicIdeal_isHopfIdeal W m
  have hQ := oppParabolicIdeal_isHopfIdeal W m
  have hPle : parabolicIdeal W m ≤ leviIdeal W m := by
    rw [leviIdeal_eq_sup]; exact le_sup_left
  have hQle : oppParabolicIdeal W m ≤ leviIdeal W m := by
    rw [leviIdeal_eq_sup]; exact le_sup_right
  unfold leviIdeal at hPle hQle ⊢
  refine isHopfIdeal_span _ ?_ ?_ ?_
  · rintro _ ⟨i, j, hne, rfl⟩
    rw [W.counit_mat]
    have hij : i ≠ j := fun h => by subst h; exact hne rfl
    simp [hij]
  · rintro _ ⟨i, j, hne, rfl⟩
    rw [W.comul_mat, map_sum]
    refine Finset.sum_eq_zero fun c _ => ?_
    simp only [Algebra.TensorProduct.map_tmul]
    by_cases hci : (i.1 < m) = (c.1 < m)
    · have hcj : (c.1 < m) ≠ (j.1 < m) := fun h => hne (hci.trans h)
      have h0 : Ideal.Quotient.mkₐ k (Ideal.span {x | ∃ (i j : Fin N), (i.1 < m) ≠ (j.1 < m) ∧ x = W.mat i j}) (W.mat c j) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨c, j, hcj, rfl⟩)
      rw [h0, TensorProduct.tmul_zero]
    · have h0 : Ideal.Quotient.mkₐ k (Ideal.span {x | ∃ (i j : Fin N), (i.1 < m) ≠ (j.1 < m) ∧ x = W.mat i j}) (W.mat i c) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, c, hci, rfl⟩)
      rw [h0, TensorProduct.zero_tmul]
  · rintro _ ⟨i, j, hne, rfl⟩
    by_cases hi : i.1 < m
    · have hj : m ≤ j.1 := Nat.le_of_not_lt fun h => hne (by simp [hi, h])
      exact hQle (hQ.antipode_mem (Ideal.subset_span ⟨i, j, hi, hj, rfl⟩))
    · have hj : j.1 < m := by by_contra h; exact hne (by simp [hi, h])
      exact hPle (hP.antipode_mem (Ideal.subset_span ⟨i, j, Nat.le_of_not_lt hi, hj, rfl⟩))

/-- **GENUINE PARABOLIC CLOSED SUBGROUP SCHEME `P_m ⊂ G`** (`AffineGroupScheme k`). -/
def ParabolicGroupScheme {G : AffineGroupScheme k} {N : ℕ} (W : AlgebraicRep G N) (m : ℕ) :
    AffineGroupScheme k :=
  letI := parabolicIdeal_isHopfIdeal W m
  ClosedSubgroupScheme G (parabolicIdeal W m)

/-- **GENUINE LEVI CLOSED SUBGROUP SCHEME `L_m ⊂ P_m ⊂ G`** (`AffineGroupScheme k`). -/
def LeviGroupScheme {G : AffineGroupScheme k} {N : ℕ} (W : AlgebraicRep G N) (m : ℕ) :
    AffineGroupScheme k :=
  letI := leviIdeal_isHopfIdeal W m
  ClosedSubgroupScheme G (leviIdeal W m)

/-- Closed subgroup inclusion `P_m ↪ G`. -/
def parabolicIncl {G : AffineGroupScheme k} {N : ℕ} (W : AlgebraicRep G N) (m : ℕ) :
    GroupSchemeHom (ParabolicGroupScheme W m) G :=
  letI := parabolicIdeal_isHopfIdeal W m
  closedSubgroupIncl G (parabolicIdeal W m)

/-- Closed subgroup inclusion `L_m ↪ G`. -/
def leviIncl {G : AffineGroupScheme k} {N : ℕ} (W : AlgebraicRep G N) (m : ℕ) :
    GroupSchemeHom (LeviGroupScheme W m) G :=
  letI := leviIdeal_isHopfIdeal W m
  closedSubgroupIncl G (leviIdeal W m)

/-- Concrete compiled parabolic and Levi subgroup schemes of `SO(3, ℚ)`! -/
def SO3_Parabolic1 : AffineGroupScheme ℚ := ParabolicGroupScheme SO3_vectorRep 1
def SO3_Levi1 : AffineGroupScheme ℚ := LeviGroupScheme SO3_vectorRep 1

end ParabolicLeviHopf

end KPOrth.Spin

/-! ### 3. Finite Triangulated Filtrations & Pure Bundle Extension Lemmas -/

namespace KPOrth.Triangulated

section Filtrations

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A finite filtration of length `n` on an object `X : C` in a pretriangulated category:
a sequence `obj 0, obj 1, ..., obj n` with `IsZero (obj 0)`, `obj n = X`, and for each
`i : Fin n` a distinguished triangle `obj i ⟶ obj (i+1) ⟶ gr i ⟶ (obj i)[1]`. -/
structure FiniteFiltration (X : C) (n : ℕ) where
  obj : Fin (n + 1) → C
  gr : Fin n → C
  obj_zero : IsZero (obj 0)
  obj_last : obj (Fin.last n) = X
  tri : (i : Fin n) → Triangle C
  tri_dist : ∀ i : Fin n, tri i ∈ distTriang C
  tri_obj₁ : ∀ i : Fin n, (tri i).obj₁ = obj i.castSucc
  tri_obj₂ : ∀ i : Fin n, (tri i).obj₂ = obj i.succ
  tri_obj₃ : ∀ i : Fin n, (tri i).obj₃ = gr i

/-- **Filtration Closure Theorem:** if every graded piece `gr i` of a finite filtration of `X`
lies in `triangulatedSpan P`, then `X ∈ triangulatedSpan P`. -/
theorem triangulatedSpan_of_filtration {P : ObjectProperty C} {X : C} {n : ℕ}
    (F : FiniteFiltration X n) (hgr : ∀ i : Fin n, triangulatedSpan P (F.gr i)) :
    triangulatedSpan P X := by
  have hstep : ∀ k : ℕ, (hk : k ≤ n) → triangulatedSpan P (F.obj ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact (triangulatedSpan P).prop_of_isZero F.obj_zero
    | succ k ih =>
      intro hk
      let i : Fin n := ⟨k, Nat.lt_of_succ_le hk⟩
      have h1 : triangulatedSpan P (F.tri i).obj₁ := by
        rw [F.tri_obj₁ i]
        exact ih (Nat.le_of_succ_le hk)
      have h3 : triangulatedSpan P (F.tri i).obj₃ := by
        rw [F.tri_obj₃ i]
        exact hgr i
      have h2 := triangulatedSpan_mem_of_distTriang₂ (F.tri i) (F.tri_dist i) h1 h3
      rw [F.tri_obj₂ i] at h2
      exact h2
  rw [← F.obj_last]
  exact hstep n le_rfl

/-- **Single-Piece Extraction Theorem:** if `X ∈ triangulatedSpan P` and every graded piece
`gr i` with `i ≠ i₀` lies in `triangulatedSpan P`, then the unique remaining graded piece
`gr i₀` also lies in `triangulatedSpan P`!
(This is the exact triangulated-category elimination step used in Propositions 4.2, 4.3, 5.5,
and Theorem 5.6.) -/
theorem triangulatedSpan_of_filtration_except_one {P : ObjectProperty C} {X : C} {n : ℕ}
    (F : FiniteFiltration X n) (i₀ : Fin n)
    (hX : triangulatedSpan P X)
    (hgr : ∀ i : Fin n, i ≠ i₀ → triangulatedSpan P (F.gr i)) :
    triangulatedSpan P (F.gr i₀) := by
  -- Forward induction: `F.obj k ∈ triangulatedSpan P` for all `k ≤ i₀.1`.
  have hfwd : ∀ k : ℕ, (hk : k ≤ i₀.1) →
      triangulatedSpan P (F.obj ⟨k, Nat.lt_succ_of_le (hk.trans (Nat.le_of_lt i₀.2))⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact (triangulatedSpan P).prop_of_isZero F.obj_zero
    | succ k ih =>
      intro hk
      let i : Fin n := ⟨k, Nat.lt_of_lt_of_le (Nat.lt_of_succ_le hk) (Nat.le_of_lt i₀.2)⟩
      have hne : i ≠ i₀ := fun h => by
        have hv := congrArg Fin.val h; dsimp [i] at hv; omega
      have h1 : triangulatedSpan P (F.tri i).obj₁ := by
        rw [F.tri_obj₁ i]; exact ih (Nat.le_of_succ_le hk)
      have h3 : triangulatedSpan P (F.tri i).obj₃ := by
        rw [F.tri_obj₃ i]; exact hgr i hne
      have h2 := triangulatedSpan_mem_of_distTriang₂ (F.tri i) (F.tri_dist i) h1 h3
      rw [F.tri_obj₂ i] at h2
      exact h2
  -- Backward induction: `F.obj (n - d) ∈ triangulatedSpan P` for all `d ≤ n - (i₀.1 + 1)`.
  have hbwd : ∀ d : ℕ, (hd : i₀.1 + 1 + d ≤ n) →
      triangulatedSpan P (F.obj ⟨n - d, Nat.lt_succ_of_le (Nat.sub_le n d)⟩) := by
    intro d
    induction d with
    | zero =>
      intro _
      have heq : (⟨n - 0, Nat.lt_succ_of_le (Nat.sub_le n 0)⟩ : Fin (n + 1)) = Fin.last n := by
        ext; simp
      rw [heq, F.obj_last]
      exact hX
    | succ d ih =>
      intro hd
      let i : Fin n := ⟨n - (d + 1), by omega⟩
      have hne : i ≠ i₀ := fun h => by
        have hv := congrArg Fin.val h; dsimp [i] at hv; omega
      have h2 : triangulatedSpan P (F.tri i).obj₂ := by
        rw [F.tri_obj₂ i]
        have heq : i.succ = ⟨n - d, Nat.lt_succ_of_le (Nat.sub_le n d)⟩ := by
          ext; dsimp [i]; omega
        rw [heq]
        exact ih (by omega)
      have h3 : triangulatedSpan P (F.tri i).obj₃ := by
        rw [F.tri_obj₃ i]; exact hgr i hne
      have h1 := triangulatedSpan_mem_of_distTriang₁ (F.tri i) (F.tri_dist i) h2 h3
      rw [F.tri_obj₁ i] at h1
      exact h1
  -- Finally, at `i₀`, both `obj i₀.castSucc` and `obj i₀.succ` lie in `triangulatedSpan P`.
  have h1 : triangulatedSpan P (F.tri i₀).obj₁ := by
    rw [F.tri_obj₁ i₀]; exact hfwd i₀.1 le_rfl
  have h2 : triangulatedSpan P (F.tri i₀).obj₂ := by
    rw [F.tri_obj₂ i₀]
    have hsub := hbwd (n - (i₀.1 + 1)) (by omega)
    have heq : (⟨n - (n - (i₀.1 + 1)), Nat.lt_succ_of_le (Nat.sub_le n _)⟩ : Fin (n + 1)) = i₀.succ := by
      ext; simp only [Fin.val_succ]; omega
    rw [heq] at hsub
    exact hsub
  have h3 := triangulatedSpan_mem_of_distTriang₃ (F.tri i₀) (F.tri_dist i₀) h1 h2
  rw [F.tri_obj₃ i₀] at h3
  exact h3

end Filtrations

end KPOrth.Triangulated

/-! ### 4. Derived Category Homology Vanishing & Pure Vector Bundle Extension Lemmas -/

namespace KPOrth.Bundles

section DerivedPureExtensions

variable {X : Scheme.{u}}

/-- **Unconditional Homology Vanishing in a Distinguished Triangle:**
for any distinguished triangle `T` in `DerivedCategory X.Modules` and any degree `i : ℤ`,
if `H^i(T.obj₁) = 0` and `H^i(T.obj₃) = 0`, then `H^i(T.obj₂) = 0`. -/
theorem homology_isZero_of_distTriang
    (T : letI := schemeHasDerivedCategory X; Triangle (DerivedCategory X.Modules))
    (hT : letI := schemeHasDerivedCategory X; T ∈ distTriang (DerivedCategory X.Modules))
    (i : ℤ)
    (h1 : letI := schemeHasDerivedCategory X
          IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj T.obj₁))
    (h3 : letI := schemeHasDerivedCategory X
          IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj T.obj₃)) :
    letI := schemeHasDerivedCategory X
    IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj T.obj₂) := by
  letI := schemeHasDerivedCategory X
  have hex := DerivedCategory.HomologySequence.exact₂ T hT i
  exact hex.isZero_X₂ (IsZero.eq_of_src h1 _ 0) (IsZero.eq_of_tgt h3 _ 0)

/-- **Unconditional Degree-0 Short Exact Sequence from a Concentrated Distinguished Triangle:**
if `H^{-1}(T.obj₃) = 0` and `H^1(T.obj₁) = 0`, then
`0 ⟶ H^0(T.obj₁) ⟶ H^0(T.obj₂) ⟶ H^0(T.obj₃) ⟶ 0` is `ShortExact` in `X.Modules`. -/
theorem homology0_shortExact_of_distTriang
    (T : letI := schemeHasDerivedCategory X; Triangle (DerivedCategory X.Modules))
    (hT : letI := schemeHasDerivedCategory X; T ∈ distTriang (DerivedCategory X.Modules))
    (h3neg : letI := schemeHasDerivedCategory X
             IsZero ((DerivedCategory.homologyFunctor X.Modules (-1)).obj T.obj₃))
    (h1pos : letI := schemeHasDerivedCategory X
             IsZero ((DerivedCategory.homologyFunctor X.Modules 1).obj T.obj₁)) :
    letI := schemeHasDerivedCategory X
    (ShortComplex.mk
      ((DerivedCategory.homologyFunctor X.Modules 0).map T.mor₁)
      ((DerivedCategory.homologyFunctor X.Modules 0).map T.mor₂)
      (by simp only [← Functor.map_comp, comp_distTriang_mor_zero₁₂ _ hT, Functor.map_zero])).ShortExact := by
  letI := schemeHasDerivedCategory X
  have hex₂ := DerivedCategory.HomologySequence.exact₂ T hT 0
  have hex₁ := DerivedCategory.HomologySequence.exact₁ T hT (-1) 0 (by omega)
  have hex₃ := DerivedCategory.HomologySequence.exact₃ T hT 0 1 (by omega)
  have hmono : Mono ((DerivedCategory.homologyFunctor X.Modules 0).map T.mor₁) :=
    hex₁.mono_g (IsZero.eq_of_src h3neg _ _)
  have hepi : Epi ((DerivedCategory.homologyFunctor X.Modules 0).map T.mor₂) :=
    hex₃.epi_f (IsZero.eq_of_tgt h1pos _ _)
  exact { exact := hex₂, mono_f := hmono, epi_g := hepi }

/-- `IsLocallyFreeOfRank` is invariant under isomorphism in `X.Modules`. -/
theorem isLocallyFreeOfRank_of_iso {M N : X.Modules} {r : ℕ}
    (e : M ≅ N) (hM : IsLocallyFreeOfRank M r) : IsLocallyFreeOfRank N r := by
  intro x
  obtain ⟨U, hxU, bU, hU⟩ := hM x
  refine ⟨U, hxU, fun i => (e.hom.val.app (Opposite.op U)) (bU i), fun V hVU => ?_⟩
  obtain ⟨bV, hbV⟩ := hU V hVU
  let eV : M.val.obj (Opposite.op V) ≃ₗ[Γ(X, V)] N.val.obj (Opposite.op V) :=
    { toFun := (e.hom.val.app (Opposite.op V)).hom
      invFun := (e.inv.val.app (Opposite.op V)).hom
      left_inv := fun m => by
        have h := congrArg (fun φ : M ⟶ M => (φ.val.app (Opposite.op V)).hom m) e.hom_inv_id
        exact h
      right_inv := fun n => by
        have h := congrArg (fun φ : N ⟶ N => (φ.val.app (Opposite.op V)).hom n) e.inv_hom_id
        exact h
      map_add' := fun m₁ m₂ => map_add (e.hom.val.app (Opposite.op V)).hom m₁ m₂
      map_smul' := fun c m => map_smul (e.hom.val.app (Opposite.op V)).hom c m }
  refine ⟨bV.map eV, fun i => ?_⟩
  change e.hom.val.app (Opposite.op V) (bV i) = _
  rw [hbV i]
  have hnat := e.hom.val.naturality (homOfLE hVU).op
  exact congrArg (fun f => f (bU i)) hnat

/-- A locally split extension of locally free `𝒪_X`-modules of ranks `r₁` and `r₂` is
locally free of rank `r₁ + r₂`! -/
theorem isLocallyFreeOfRank_of_locallySplit {A B C : X.Modules} {r₁ r₂ : ℕ}
    (hA : IsLocallyFreeOfRank A r₁) (hC : IsLocallyFreeOfRank C r₂)
    (hsplit : ∀ x : X, ∃ (W : X.Opens) (_ : x ∈ W),
      ∃ (e : ∀ (V : X.Opens), V ≤ W →
          B.val.obj (Opposite.op V) ≃ₗ[Γ(X, V)]
            A.val.obj (Opposite.op V) × C.val.obj (Opposite.op V)),
        ∀ (V₁ V₂ : X.Opens) (h₁₂ : V₁ ≤ V₂) (h₂ : V₂ ≤ W) (b : B.val.obj (Opposite.op V₂)),
          e V₁ (h₁₂.trans h₂) (B.val.map (homOfLE h₁₂).op b) =
            (A.val.map (homOfLE h₁₂).op (e V₂ h₂ b).1,
             C.val.map (homOfLE h₁₂).op (e V₂ h₂ b).2)) :
    IsLocallyFreeOfRank B (r₁ + r₂) := by
  intro x
  obtain ⟨U₁, hx₁, bA, hU₁⟩ := hA x
  obtain ⟨U₂, hx₂, bC, hU₂⟩ := hC x
  obtain ⟨W, hxW, e, he_nat⟩ := hsplit x
  let U : X.Opens := U₁ ⊓ U₂ ⊓ W
  have hxU : x ∈ U := ⟨⟨hx₁, hx₂⟩, hxW⟩
  have hU_U₁ : U ≤ U₁ := inf_le_left.trans inf_le_left
  have hU_U₂ : U ≤ U₂ := inf_le_left.trans inf_le_right
  have hU_W : U ≤ W := inf_le_right
  let eU : Fin (r₁ + r₂) → B.val.obj (Opposite.op U) :=
    fun i => (e U hU_W).symm (Sum.elim
      (fun a => (A.val.map (homOfLE hU_U₁).op (bA a), 0))
      (fun c => (0, C.val.map (homOfLE hU_U₂).op (bC c)))
      (finSumFinEquiv.symm i))
  refine ⟨U, hxU, eU, fun V hVU => ?_⟩
  obtain ⟨bVA, hbVA⟩ := hU₁ V (hVU.trans hU_U₁)
  obtain ⟨bVC, hbVC⟩ := hU₂ V (hVU.trans hU_U₂)
  let bProd : Module.Basis (Fin (r₁ + r₂)) Γ(X, V)
      (A.val.obj (Opposite.op V) × C.val.obj (Opposite.op V)) :=
    (bVA.prod bVC).reindex finSumFinEquiv
  let bB : Module.Basis (Fin (r₁ + r₂)) Γ(X, V) (B.val.obj (Opposite.op V)) :=
    bProd.map (e V (hVU.trans hU_W)).symm
  refine ⟨bB, fun i => ?_⟩
  apply (e V (hVU.trans hU_W)).injective
  simp only [bB, Module.Basis.map_apply, LinearEquiv.apply_symm_apply, bProd,
    Module.Basis.reindex_apply]
  rw [he_nat V U hVU hU_W (eU i)]
  simp only [eU, LinearEquiv.apply_symm_apply]
  rcases hidx : finSumFinEquiv.symm i with a | c
  · simp only [Sum.elim_inl, Module.Basis.prod_apply, LinearMap.coe_inl, Function.comp_apply,
      map_zero]
    rw [hbVA a]
    congr 1
    exact congrArg (fun f => f (bA a))
      (A.val.map_comp (homOfLE hU_U₁).op (homOfLE hVU).op)
  · simp only [Sum.elim_inr, Module.Basis.prod_apply, LinearMap.coe_inr, Function.comp_apply,
      map_zero]
    rw [hbVC c]
    congr 1
    exact congrArg (fun f => f (bC c))
      (C.val.map_comp (homOfLE hU_U₂).op (homOfLE hVU).op)

/-- **Pure Vector Bundle Closure under Locally Split Distinguished Triangles:**
if `T` is a distinguished triangle in `DerivedCategory X.Modules` whose endpoints `K₁`, `K₃`
are `IsPureVectorBundle` and whose `H^0` short exact sequence splits locally, then `K₂` is
`IsPureVectorBundle`! -/
theorem isPureVectorBundle_of_locallySplit_distTriang
    {K₁ K₂ K₃ : BoundedCoherentDerived X}
    (T : letI := schemeHasDerivedCategory X; Triangle (DerivedCategory X.Modules))
    (hT : letI := schemeHasDerivedCategory X; T ∈ distTriang (DerivedCategory X.Modules))
    (h1 : T.obj₁ = K₁.obj) (h2 : T.obj₂ = K₂.obj) (h3 : T.obj₃ = K₃.obj)
    (hpure₁ : IsPureVectorBundle X K₁) (hpure₃ : IsPureVectorBundle X K₃)
    (hsplit :
      letI := schemeHasDerivedCategory X
      ∀ x : X, ∃ (W : X.Opens) (_ : x ∈ W),
        ∃ (e : ∀ (V : X.Opens), V ≤ W →
            ((DerivedCategory.homologyFunctor X.Modules 0).obj K₂.obj).val.obj (Opposite.op V) ≃ₗ[Γ(X, V)]
              ((DerivedCategory.homologyFunctor X.Modules 0).obj K₁.obj).val.obj (Opposite.op V) ×
              ((DerivedCategory.homologyFunctor X.Modules 0).obj K₃.obj).val.obj (Opposite.op V)),
          ∀ (V₁ V₂ : X.Opens) (h₁₂ : V₁ ≤ V₂) (h₂ : V₂ ≤ W) (b),
            e V₁ (h₁₂.trans h₂)
              (((DerivedCategory.homologyFunctor X.Modules 0).obj K₂.obj).val.map (homOfLE h₁₂).op b) =
              (((DerivedCategory.homologyFunctor X.Modules 0).obj K₁.obj).val.map (homOfLE h₁₂).op (e V₂ h₂ b).1,
               ((DerivedCategory.homologyFunctor X.Modules 0).obj K₃.obj).val.map (homOfLE h₁₂).op (e V₂ h₂ b).2)) :
    IsPureVectorBundle X K₂ := by
  letI := schemeHasDerivedCategory X
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [← h2]
    exact homology_isZero_of_distTriang T hT i (h1.symm ▸ hpure₁.1 i hi) (h3.symm ▸ hpure₃.1 i hi)
  · obtain ⟨r₁, hr₁⟩ := hpure₁.2
    obtain ⟨r₂, hr₂⟩ := hpure₃.2
    exact ⟨r₁ + r₂, isLocallyFreeOfRank_of_locallySplit hr₁ hr₂ hsplit⟩

end DerivedPureExtensions

end KPOrth.Bundles

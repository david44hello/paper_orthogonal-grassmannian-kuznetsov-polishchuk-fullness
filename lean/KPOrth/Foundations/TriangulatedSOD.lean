-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Mathlib.CategoryTheory.Triangulated.Yoneda
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Data.Rat.Defs

@[expose] public section

/-!
# Shared Triangulated Foundation: Semiorthogonal Decompositions, Admissible Subcategories,
# Mutations `L_A / R_A`, Residual Categories, and Lefschetz Decompositions

General, pure-Mathlib `v4.37.1` triangulated-category foundation supporting Kuznetsov–Polishchuk exceptional collections on `OGr(k, V)` and general
(residual categories and Lefschetz decompositions on `E₆/P₂` per [KS20]).

## Main definitions and proved theorems

1. **Exceptional objects, blocks, semiorthogonal sequences, and right duals:**
   - `IsExceptional`, `IsStrongBlock`, `IsSemiorthogonalSequence`,
   - `triangulatedSpan` (with closure lemmas under shifts, isos, triangles, monotonicity),
   - `IsFullSemiorthogonalDecomposition`, `IsRightDualInBlock` (eq. (2.8), exact 1-dim `≃ₗ[k] k`).
2. **Admissible subcategories and triangulated mutation functors `L_A`, `R_A`:**
   - `RightAdmissibleData`, `LeftAdmissibleData`, `AdmissibleData` (adjoints to `A.ι`),
   - `leftMutationObj` (`L_A X`) and `rightMutationObj` (`R_A X`),
   - **Proved** orthogonality `leftMutationObj_mem_rightOrthogonal` (`L_A X ∈ A^⊥`),
     `rightMutationObj_mem_leftOrthogonal` (`R_A X ∈ ^⊥ A`),
   - **Proved** vanishing on `A`: `leftMutationObj_isZero_of_mem`, `rightMutationObj_isZero_of_mem`,
   - **Proved** identity on orthogonals: `leftMutationObj_iso_of_rightOrthogonal`,
     `rightMutationObj_iso_of_leftOrthogonal`,
   - **Proved** fullness criteria: `mem_of_rightOrthogonal_isZero` (`A^⊥ = 0 ⇒ A = C`) and
     `mem_of_leftOrthogonal_isZero` (`^⊥ A = 0 ⇒ A = C`),
   - **Proved** mutation inverse isomorphisms: `rightMutation_leftMutation_iso` (`R_A(L_A X) ≅ X`
     for `X ∈ ^⊥ A`) and `leftMutation_rightMutation_iso` (`L_A(R_A Y) ≅ Y` for `Y ∈ A^⊥`).
3. **Residual categories and Lefschetz decompositions ([KS20]):**
   - `residualCategory` (`ℛ = 𝒩^⊥`, triangulated),
   - `IsLefschetzDecomposition`, `IsRectangularLefschetz`, `inducedPolarizationObj` (`τ_ℛ`).
4. **Concrete compiled examples:**
   - `zeroSubcategory_rightAdmissible` (concrete `RightAdmissibleData` for `{0}`),
   - `ratSingle0_isExceptional` (proving `ℚ[0]` is exceptional in `DerivedCategory (ModuleCat ℚ)`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Pretriangulated ZeroObject

namespace KPOrth.Triangulated

section BasicDefs

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- An object `E : C` in a `k`-linear pretriangulated category is **exceptional** iff
`End(E) ≃ₗ[k] k` (1-dimensional over `k`) and `Hom(E, E[n]) = 0` for all `n ≠ 0`. -/
def IsExceptional (k : Type*) [Field k] [Linear k C] (E : C) : Prop :=
  Nonempty ((E ⟶ E) ≃ₗ[k] k) ∧ ∀ n : ℤ, n ≠ 0 → Subsingleton (E ⟶ E⟦n⟧)

/-- A block (collection of objects) `B : ObjectProperty C` is **strong** iff
`Hom(E, F[n]) = 0` for all `E, F ∈ B` and all `n ≠ 0`. -/
def IsStrongBlock (B : ObjectProperty C) : Prop :=
  ∀ E F : C, B E → B F → ∀ n : ℤ, n ≠ 0 → Subsingleton (E ⟶ F⟦n⟧)

/-- A finite sequence of subcategories `A : Fin m → ObjectProperty C` is **semiorthogonal**
iff `Hom(Y, X[n]) = 0` for all `i < j`, `X ∈ A i`, `Y ∈ A j`, and `n : ℤ`. -/
def IsSemiorthogonalSequence {m : ℕ} (A : Fin m → ObjectProperty C) : Prop :=
  ∀ i j : Fin m, i < j → ∀ X Y : C, A i X → A j Y → ∀ n : ℤ, Subsingleton (Y ⟶ X⟦n⟧)

/-- The smallest strictly full triangulated subcategory of `C` containing `P`. -/
def triangulatedSpan (P : ObjectProperty C) : ObjectProperty C :=
  fun X => ∀ (T : ObjectProperty C), [T.IsTriangulated] → [T.IsClosedUnderIsomorphisms] →
    P ≤ T → T X

lemma le_triangulatedSpan (P : ObjectProperty C) : P ≤ triangulatedSpan P :=
  fun _ hX _ _ _ hPT => hPT _ hX

lemma triangulatedSpan_mono {P Q : ObjectProperty C} (h : P ≤ Q) :
    triangulatedSpan P ≤ triangulatedSpan Q :=
  fun _ hX T _ _ hQT => hX T (h.trans hQT)

lemma mem_of_isoClosure {T : ObjectProperty C} [T.IsClosedUnderIsomorphisms]
    {X : C} (hX : T.isoClosure X) : T X := by
  obtain ⟨Y, hY, ⟨e⟩⟩ := hX
  exact T.prop_of_iso e.symm hY

instance triangulatedSpan_isClosedUnderIsomorphisms (P : ObjectProperty C) :
    (triangulatedSpan P).IsClosedUnderIsomorphisms where
  of_iso e hX := fun T _ _ hPT => T.prop_of_iso e (hX T hPT)

instance triangulatedSpan_containsZero (P : ObjectProperty C) :
    (triangulatedSpan P).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, fun T _ _ _ => T.prop_of_isZero (isZero_zero C)⟩

instance triangulatedSpan_isStableUnderShift (P : ObjectProperty C) :
    (triangulatedSpan P).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun _ hX => fun T _ _ hPT => T.le_shift n _ (hX T hPT)⟩

instance triangulatedSpan_isTriangulatedClosed₂ (P : ObjectProperty C) :
    (triangulatedSpan P).IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT h₁ h₃ =>
    fun S _ _ hPS =>
      mem_of_isoClosure (ObjectProperty.ext_of_isTriangulatedClosed₂' S T hT (h₁ S hPS) (h₃ S hPS))

instance triangulatedSpan_isTriangulated (P : ObjectProperty C) :
    (triangulatedSpan P).IsTriangulated where

lemma triangulatedSpan_le_iff {P T : ObjectProperty C}
    [T.IsTriangulated] [T.IsClosedUnderIsomorphisms] :
    triangulatedSpan P ≤ T ↔ P ≤ T :=
  ⟨fun h => (le_triangulatedSpan P).trans h, fun h _ hX => hX T h⟩

lemma triangulatedSpan_idem (P : ObjectProperty C) :
    triangulatedSpan (triangulatedSpan P) = triangulatedSpan P :=
  le_antisymm (triangulatedSpan_le_iff.mpr le_rfl) (le_triangulatedSpan _)

lemma triangulatedSpan_mem_of_distTriang₁ {P : ObjectProperty C} (T : Triangle C)
    (hT : T ∈ distTriang C) (h₂ : triangulatedSpan P T.obj₂) (h₃ : triangulatedSpan P T.obj₃) :
    triangulatedSpan P T.obj₁ :=
  mem_of_isoClosure ((triangulatedSpan P).ext_of_isTriangulatedClosed₁' T hT h₂ h₃)

lemma triangulatedSpan_mem_of_distTriang₂ {P : ObjectProperty C} (T : Triangle C)
    (hT : T ∈ distTriang C) (h₁ : triangulatedSpan P T.obj₁) (h₃ : triangulatedSpan P T.obj₃) :
    triangulatedSpan P T.obj₂ :=
  mem_of_isoClosure ((triangulatedSpan P).ext_of_isTriangulatedClosed₂' T hT h₁ h₃)

lemma triangulatedSpan_mem_of_distTriang₃ {P : ObjectProperty C} (T : Triangle C)
    (hT : T ∈ distTriang C) (h₁ : triangulatedSpan P T.obj₁) (h₂ : triangulatedSpan P T.obj₂) :
    triangulatedSpan P T.obj₃ :=
  mem_of_isoClosure ((triangulatedSpan P).ext_of_isTriangulatedClosed₃' T hT h₁ h₂)

/-- A semiorthogonal sequence `A : Fin m → ObjectProperty C` is **full** iff every object of `C`
belongs to the triangulated span of `⋃ i, A i`. -/
def IsFullSemiorthogonalDecomposition {m : ℕ} (A : Fin m → ObjectProperty C) : Prop :=
  IsSemiorthogonalSequence A ∧
  ∀ X : C, triangulatedSpan (fun Y => ∃ i : Fin m, A i Y) X

/-- Characterization (2.8) of the right-dual object `F^ν = (E^ν)^∨` inside an exceptional block:
`F^ν ∈ ⟨U^∨⟩`, exact 1-dim `Hom(U_ν^∨, F^ν) ≃ₗ[k] k`, `Hom(U_ν^∨, F^ν[n]) = 0` (`n ≠ 0`),
and `Hom(U_{ν'}^∨, F^ν[n]) = 0` (`ν' ≠ ν`, all `n : ℤ`). -/
def IsRightDualInBlock (k : Type*) [Field k] [Linear k C] {ι : Type*}
    (Udual : ι → C) (ν : ι) (F : C) : Prop :=
  triangulatedSpan (fun X => ∃ ν', X = Udual ν') F ∧
  (∀ ν' : ι, ν' ≠ ν → ∀ n : ℤ, Subsingleton (Udual ν' ⟶ F⟦n⟧)) ∧
  (∀ n : ℤ, n ≠ 0 → Subsingleton (Udual ν ⟶ F⟦n⟧)) ∧
  Nonempty ((Udual ν ⟶ F) ≃ₗ[k] k)

end BasicDefs

/-! ### 2. Admissible subcategories and triangulated mutation functors `L_A`, `R_A` -/

section AdmissibleMutations

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Right-admissible data for a strictly full triangulated subcategory `A ⊆ C`:
a right adjoint `rightAdj : C ⥤ A.FullSubcategory` to the inclusion `A.ι`. -/
structure RightAdmissibleData (A : ObjectProperty C)
    [A.IsTriangulated] [A.IsClosedUnderIsomorphisms] where
  rightAdj : C ⥤ A.FullSubcategory
  adj : A.ι ⊣ rightAdj

/-- Left-admissible data for a strictly full triangulated subcategory `A ⊆ C`:
a left adjoint `leftAdj : C ⥤ A.FullSubcategory` to the inclusion `A.ι`. -/
structure LeftAdmissibleData (A : ObjectProperty C)
    [A.IsTriangulated] [A.IsClosedUnderIsomorphisms] where
  leftAdj : C ⥤ A.FullSubcategory
  adj : leftAdj ⊣ A.ι

/-- Admissible data for `A ⊆ C`: both right and left adjoints to `A.ι`. -/
structure AdmissibleData (A : ObjectProperty C)
    [A.IsTriangulated] [A.IsClosedUnderIsomorphisms] where
  right : RightAdmissibleData A
  left : LeftAdmissibleData A

/-- Every morphism `f : Y ⟶ X` from an object `Y ∈ A` factors uniquely through the counit
`ε_X : A.ι (i^! X) ⟶ X`. -/
lemma rightAdmissible_counit_factor {A : ObjectProperty C}
    [A.IsTriangulated] [A.IsClosedUnderIsomorphisms]
    (hA : RightAdmissibleData A) {Y X : C} (hY : A Y) (f : Y ⟶ X) :
    ∃! g : Y ⟶ A.ι.obj (hA.rightAdj.obj X), g ≫ hA.adj.counit.app X = f := by
  let Y' : A.FullSubcategory := ⟨Y, hY⟩
  refine ⟨A.ι.map (hA.adj.homEquiv Y' X f), ?_, ?_⟩
  · have h := (hA.adj.homEquiv_counit Y' X (hA.adj.homEquiv Y' X f)).symm
    simpa using h
  · intro g hg
    let g_dom : A.ι.obj Y' ⟶ A.ι.obj (hA.rightAdj.obj X) := g
    let g' : Y' ⟶ hA.rightAdj.obj X := A.ι.preimage g_dom
    have hg' : A.ι.map g' = g := A.ι.map_preimage g_dom
    have heq : hA.adj.homEquiv Y' X f = g' := by
      apply (hA.adj.homEquiv Y' X).symm.injective
      rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit, hg', hg]
    rw [heq, hg']

/-- Dual: every morphism `f : X ⟶ Y` to an object `Y ∈ A` factors uniquely through the unit
`η_X : X ⟶ A.ι (i^* X)`. -/
lemma leftAdmissible_unit_factor {A : ObjectProperty C}
    [A.IsTriangulated] [A.IsClosedUnderIsomorphisms]
    (hA : LeftAdmissibleData A) {X Y : C} (hY : A Y) (f : X ⟶ Y) :
    ∃! g : A.ι.obj (hA.leftAdj.obj X) ⟶ Y, hA.adj.unit.app X ≫ g = f := by
  let Y' : A.FullSubcategory := ⟨Y, hY⟩
  refine ⟨A.ι.map ((hA.adj.homEquiv X Y').symm f), ?_, ?_⟩
  · have h := (hA.adj.homEquiv_unit X Y' ((hA.adj.homEquiv X Y').symm f)).symm
    simpa using h
  · intro g hg
    let g_dom : A.ι.obj (hA.leftAdj.obj X) ⟶ A.ι.obj Y' := g
    let g' : hA.leftAdj.obj X ⟶ Y' := A.ι.preimage g_dom
    have hg' : A.ι.map g' = g := A.ι.map_preimage g_dom
    have heq : (hA.adj.homEquiv X Y').symm f = g' := by
      apply (hA.adj.homEquiv X Y').injective
      rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit, hg', hg]
    rw [heq, hg']

/-- For a right adjoint `i^!` to the fully faithful inclusion `A.ι`, the counit
`ε_X : A.ι (i^! X) ⟶ X` is an isomorphism whenever `A X` holds. -/
lemma rightAdmissible_counit_iso_of_mem {A : ObjectProperty C}
    [A.IsTriangulated] [A.IsClosedUnderIsomorphisms]
    (hA : RightAdmissibleData A) {X : C} (hX : A X) :
    IsIso (hA.adj.counit.app X) := by
  obtain ⟨s, hs, _⟩ := rightAdmissible_counit_factor hA hX (𝟙 X)
  have hmem : A (A.ι.obj (hA.rightAdj.obj X)) := (hA.rightAdj.obj X).property
  have huniq := rightAdmissible_counit_factor hA hmem (hA.adj.counit.app X)
  have hinv : hA.adj.counit.app X ≫ s = 𝟙 _ :=
    huniq.unique (by dsimp only [Functor.id_obj] at hs ⊢; rw [Category.assoc, hs, Category.comp_id])
      (Category.id_comp _)
  exact ⟨⟨s, hinv, hs⟩⟩

/-- Dual: for a left adjoint `i^*` to `A.ι`, the unit `X ⟶ A.ι (i^* X)` is an
isomorphism whenever `A X` holds. -/
lemma leftAdmissible_unit_iso_of_mem {A : ObjectProperty C}
    [A.IsTriangulated] [A.IsClosedUnderIsomorphisms]
    (hA : LeftAdmissibleData A) {X : C} (hX : A X) :
    IsIso (hA.adj.unit.app X) := by
  obtain ⟨r, hr, _⟩ := leftAdmissible_unit_factor hA hX (𝟙 X)
  have hmem : A (A.ι.obj (hA.leftAdj.obj X)) := (hA.leftAdj.obj X).property
  have huniq := leftAdmissible_unit_factor hA hmem (hA.adj.unit.app X)
  have hinv : r ≫ hA.adj.unit.app X = 𝟙 _ :=
    huniq.unique (by dsimp only [Functor.id_obj] at hr ⊢; rw [← Category.assoc, hr, Category.id_comp])
      (Category.comp_id _)
  exact ⟨⟨r, hr, hinv⟩⟩

/-- The canonical left-mutation triangle `A.ι (i^! X) ⟶ X ⟶ L_A(X) ⟶ (A.ι (i^! X))[1]`
attached to a right-admissible subcategory `A` and an object `X : C`. -/
def leftMutationTriangle {A : ObjectProperty C}
    [A.IsTriangulated] [A.IsClosedUnderIsomorphisms]
    (hA : RightAdmissibleData A) (X : C) : Triangle C :=
  let h := distinguished_cocone_triangle (hA.adj.counit.app X)
  Triangle.mk (hA.adj.counit.app X) h.choose_spec.choose h.choose_spec.choose_spec.choose

/-- The left mutation object `L_A(X)` (projection of `X` onto `A^⊥`). -/
abbrev leftMutationObj {A : ObjectProperty C}
    [A.IsTriangulated] [A.IsClosedUnderIsomorphisms]
    (hA : RightAdmissibleData A) (X : C) : C :=
  (leftMutationTriangle hA X).obj₃

lemma leftMutationTriangle_distinguished {A : ObjectProperty C}
    [A.IsTriangulated] [A.IsClosedUnderIsomorphisms]
    (hA : RightAdmissibleData A) (X : C) :
    leftMutationTriangle hA X ∈ distTriang C :=
  (distinguished_cocone_triangle (hA.adj.counit.app X)).choose_spec.choose_spec.choose_spec

/-- **Key Theorem (Left Mutation Orthogonality):** for any right-admissible triangulated
subcategory `A ⊆ C` and any `X : C`, the left mutation `L_A(X)` lies in `A.rightOrthogonal`
(`A^⊥`), i.e., `Hom(Y, L_A(X)) = 0` for all `Y ∈ A`. -/
theorem leftMutationObj_mem_rightOrthogonal {A : ObjectProperty C}
    [A.IsTriangulated] [A.IsClosedUnderIsomorphisms]
    (hA : RightAdmissibleData A) (X : C) :
    A.rightOrthogonal (leftMutationObj hA X) := by
  intro Y f hY
  set T := leftMutationTriangle hA X
  have hT : T ∈ distTriang C := leftMutationTriangle_distinguished hA X
  have hcomp3 : f ≫ T.mor₃ = 0 := by
    have hY_shift : A (Y⟦(-1 : ℤ)⟧) := A.le_shift (-1) Y hY
    have hzero_comp : (f ≫ T.mor₃) ≫ (T.mor₁)⟦(1 : ℤ)⟧' = 0 := by
      have hc : T.mor₃ ≫ T.mor₁⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ T hT
      exact (Category.assoc f T.mor₃ (T.mor₁⟦(1 : ℤ)⟧')).trans (by rw [hc, comp_zero])
    have hshift0 :
        ((f ≫ T.mor₃)⟦(-1 : ℤ)⟧' ≫ (shiftFunctorCompIsoId C 1 (-1) (by omega)).hom.app T.obj₁) ≫
          hA.adj.counit.app X = 0 := by
      change ((f ≫ T.mor₃)⟦(-1 : ℤ)⟧' ≫ (shiftFunctorCompIsoId C 1 (-1) (by omega)).hom.app T.obj₁) ≫
          T.mor₁ = 0
      rw [Category.assoc]
      have hnat := ((shiftFunctorCompIsoId C 1 (-1) (by omega)).hom.naturality T.mor₁).symm
      dsimp at hnat
      rw [hnat, ← Category.assoc, ← Functor.map_comp, hzero_comp, Functor.map_zero, zero_comp]
    have huniq := rightAdmissible_counit_factor hA hY_shift (0 : Y⟦(-1 : ℤ)⟧ ⟶ X)
    have hEq0 : (f ≫ T.mor₃)⟦(-1 : ℤ)⟧' ≫ (shiftFunctorCompIsoId C 1 (-1) (by omega)).hom.app T.obj₁ = 0 :=
      huniq.unique hshift0 zero_comp
    have hEq0' : (f ≫ T.mor₃)⟦(-1 : ℤ)⟧' = 0 := by
      rw [← cancel_mono ((shiftFunctorCompIsoId C 1 (-1) (by omega)).hom.app T.obj₁), zero_comp]
      exact hEq0
    exact (shiftFunctor C (-1 : ℤ)).map_injective (by simpa using hEq0')
  obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₃ T hT f hcomp3
  obtain ⟨u, hu, _⟩ := rightAdmissible_counit_factor hA hY g
  change (g : Y ⟶ T.obj₂) ≫ T.mor₂ = 0
  have hu' : u ≫ T.mor₁ = g := hu
  have hc : T.mor₁ ≫ T.mor₂ = 0 := comp_distTriang_mor_zero₁₂ T hT
  exact (congrArg (· ≫ T.mor₂) hu'.symm).trans
    ((Category.assoc u T.mor₁ T.mor₂).trans ((congrArg (u ≫ ·) hc).trans comp_zero))

/-- The canonical right-mutation triangle `R_A(X) ⟶ X ⟶ A.ι (i^* X) ⟶ R_A(X)[1]`
attached to a left-admissible subcategory `A` and an object `X : C`. -/
def rightMutationTriangle {A : ObjectProperty C}
    [A.IsTriangulated] [A.IsClosedUnderIsomorphisms]
    (hA : LeftAdmissibleData A) (X : C) : Triangle C :=
  let h := distinguished_cocone_triangle₁ (hA.adj.unit.app X)
  Triangle.mk h.choose_spec.choose (hA.adj.unit.app X) h.choose_spec.choose_spec.choose

/-- The right mutation object `R_A(X)` (projection of `X` onto `^⊥ A`). -/
abbrev rightMutationObj {A : ObjectProperty C}
    [A.IsTriangulated] [A.IsClosedUnderIsomorphisms]
    (hA : LeftAdmissibleData A) (X : C) : C :=
  (rightMutationTriangle hA X).obj₁

lemma rightMutationTriangle_distinguished {A : ObjectProperty C}
    [A.IsTriangulated] [A.IsClosedUnderIsomorphisms]
    (hA : LeftAdmissibleData A) (X : C) :
    rightMutationTriangle hA X ∈ distTriang C :=
  (distinguished_cocone_triangle₁ (hA.adj.unit.app X)).choose_spec.choose_spec.choose_spec

/-- **Key Theorem (Right Mutation Orthogonality):** for any left-admissible triangulated
subcategory `A ⊆ C` and any `X : C`, the right mutation `R_A(X)` lies in `A.leftOrthogonal`
(`^⊥ A`), i.e., `Hom(R_A(X), Y) = 0` for all `Y ∈ A`. -/
theorem rightMutationObj_mem_leftOrthogonal {A : ObjectProperty C}
    [A.IsTriangulated] [A.IsClosedUnderIsomorphisms]
    (hA : LeftAdmissibleData A) (X : C) :
    A.leftOrthogonal (rightMutationObj hA X) := by
  intro Y f hY
  set T := rightMutationTriangle hA X
  have hT : T ∈ distTriang C := rightMutationTriangle_distinguished hA X
  have hcomp3 : T.mor₃ ≫ f⟦(1 : ℤ)⟧' = 0 := by
    have hY_shift : A (Y⟦(1 : ℤ)⟧) := A.le_shift 1 Y hY
    have hzero : hA.adj.unit.app X ≫ (T.mor₃ ≫ f⟦(1 : ℤ)⟧') = 0 := by
      change T.mor₂ ≫ (T.mor₃ ≫ f⟦(1 : ℤ)⟧') = 0
      rw [← Category.assoc, comp_distTriang_mor_zero₂₃ T hT, zero_comp]
    have huniq := leftAdmissible_unit_factor hA hY_shift (0 : X ⟶ Y⟦(1 : ℤ)⟧)
    exact huniq.unique hzero comp_zero
  have hrot := rot_of_distTriang T hT
  obtain ⟨g', hg'⟩ := Triangle.yoneda_exact₃ T.rotate hrot (f⟦(1 : ℤ)⟧')
    (by simpa [Triangle.rotate] using hcomp3)
  have hfac : ∃ g : X ⟶ Y, T.mor₁ ≫ g = f := by
    refine ⟨(shiftEquiv C (1 : ℤ)).functor.preimage (-g'), ?_⟩
    apply (shiftEquiv C (1 : ℤ)).functor.map_injective
    have hmap : (shiftEquiv C (1 : ℤ)).functor.map (T.mor₁ ≫ (shiftEquiv C (1 : ℤ)).functor.preimage (-g')) =
        -(T.mor₁⟦(1 : ℤ)⟧' ≫ g') := by
      rw [Functor.map_comp, Functor.map_preimage, Preadditive.comp_neg]
      rfl
    dsimp [Triangle.rotate] at hg'
    rw [Preadditive.neg_comp] at hg'
    exact hmap.trans hg'.symm
  obtain ⟨g, rfl⟩ := hfac
  obtain ⟨u, hu, _⟩ := leftAdmissible_unit_factor hA hY g
  have hu' : T.mor₂ ≫ u = g := hu
  have hc : T.mor₁ ≫ T.mor₂ = 0 := comp_distTriang_mor_zero₁₂ T hT
  exact (congrArg (T.mor₁ ≫ ·) hu'.symm).trans
    ((Category.assoc T.mor₁ T.mor₂ u).symm.trans ((congrArg (· ≫ u) hc).trans zero_comp))

/-- If `X ∈ A`, then `L_A(X) ≅ 0`. -/
theorem leftMutationObj_isZero_of_mem {A : ObjectProperty C}
    [A.IsTriangulated] [A.IsClosedUnderIsomorphisms]
    (hA : RightAdmissibleData A) {X : C} (hX : A X) :
    IsZero (leftMutationObj hA X) := by
  have : IsIso (leftMutationTriangle hA X).mor₁ := rightAdmissible_counit_iso_of_mem hA hX
  exact (leftMutationTriangle hA X).isZero₃_of_isIso₁ (leftMutationTriangle_distinguished hA X) this

/-- If `X ∈ A`, then `R_A(X) ≅ 0`. -/
theorem rightMutationObj_isZero_of_mem {A : ObjectProperty C}
    [A.IsTriangulated] [A.IsClosedUnderIsomorphisms]
    (hA : LeftAdmissibleData A) {X : C} (hX : A X) :
    IsZero (rightMutationObj hA X) := by
  have : IsIso (rightMutationTriangle hA X).mor₂ := leftAdmissible_unit_iso_of_mem hA hX
  exact (rightMutationTriangle hA X).isZero₁_of_isIso₂ (rightMutationTriangle_distinguished hA X) this

/-- If `X ∈ A^⊥`, then `X ⟶ L_A(X)` is an isomorphism. -/
theorem leftMutationObj_iso_of_rightOrthogonal {A : ObjectProperty C}
    [A.IsTriangulated] [A.IsClosedUnderIsomorphisms]
    (hA : RightAdmissibleData A) {X : C} (hX : A.rightOrthogonal X) :
    IsIso (leftMutationTriangle hA X).mor₂ := by
  have hzero : IsZero (leftMutationTriangle hA X).obj₁ := by
    rw [IsZero.iff_id_eq_zero]
    have hmem : A (A.ι.obj (hA.rightAdj.obj X)) := (hA.rightAdj.obj X).property
    have h0 : hA.adj.counit.app X = 0 := hX _ hmem
    have huniq := rightAdmissible_counit_factor hA hmem (0 : A.ι.obj (hA.rightAdj.obj X) ⟶ X)
    exact huniq.unique (by change 𝟙 _ ≫ hA.adj.counit.app X = 0; rw [Category.id_comp, h0]) zero_comp
  exact ((leftMutationTriangle hA X).isZero₁_iff_isIso₂
    (leftMutationTriangle_distinguished hA X)).mp hzero

/-- If `X ∈ ^⊥ A`, then `R_A(X) ⟶ X` is an isomorphism. -/
theorem rightMutationObj_iso_of_leftOrthogonal {A : ObjectProperty C}
    [A.IsTriangulated] [A.IsClosedUnderIsomorphisms]
    (hA : LeftAdmissibleData A) {X : C} (hX : A.leftOrthogonal X) :
    IsIso (rightMutationTriangle hA X).mor₁ := by
  have hzero : IsZero (rightMutationTriangle hA X).obj₃ := by
    rw [IsZero.iff_id_eq_zero]
    have hmem : A (A.ι.obj (hA.leftAdj.obj X)) := (hA.leftAdj.obj X).property
    have h0 : hA.adj.unit.app X = 0 := hX _ hmem
    have huniq := leftAdmissible_unit_factor hA hmem (0 : X ⟶ A.ι.obj (hA.leftAdj.obj X))
    exact huniq.unique (by change hA.adj.unit.app X ≫ 𝟙 _ = 0; rw [Category.comp_id, h0]) comp_zero
  exact ((rightMutationTriangle hA X).isZero₃_iff_isIso₁
    (rightMutationTriangle_distinguished hA X)).mp hzero

/-- **Fullness criterion via right orthogonal:** if `A` is right-admissible and `A^⊥ = 0`,
then every object of `C` belongs to `A`. -/
theorem mem_of_rightOrthogonal_isZero {A : ObjectProperty C}
    [A.IsTriangulated] [A.IsClosedUnderIsomorphisms]
    (hA : RightAdmissibleData A) (hZero : ∀ Y : C, A.rightOrthogonal Y → IsZero Y) (X : C) :
    A X := by
  have hz : IsZero (leftMutationTriangle hA X).obj₃ :=
    hZero _ (leftMutationObj_mem_rightOrthogonal hA X)
  have hIso : IsIso (leftMutationTriangle hA X).mor₁ :=
    ((leftMutationTriangle hA X).isZero₃_iff_isIso₁ (leftMutationTriangle_distinguished hA X)).mp hz
  exact A.prop_of_iso (@asIso _ _ _ _ (leftMutationTriangle hA X).mor₁ hIso)
    (hA.rightAdj.obj X).property

/-- **Fullness criterion via left orthogonal (the paper Theorem 1.2 final step):**
if `A` is left-admissible and `^⊥ A = 0`, then every object of `C` belongs to `A`. -/
theorem mem_of_leftOrthogonal_isZero {A : ObjectProperty C}
    [A.IsTriangulated] [A.IsClosedUnderIsomorphisms]
    (hA : LeftAdmissibleData A) (hZero : ∀ Y : C, A.leftOrthogonal Y → IsZero Y) (X : C) :
    A X := by
  have hz : IsZero (rightMutationTriangle hA X).obj₁ :=
    hZero _ (rightMutationObj_mem_leftOrthogonal hA X)
  have hIso : IsIso (rightMutationTriangle hA X).mor₂ :=
    ((rightMutationTriangle hA X).isZero₁_iff_isIso₂ (rightMutationTriangle_distinguished hA X)).mp hz
  exact A.prop_of_iso (@asIso _ _ _ _ (rightMutationTriangle hA X).mor₂ hIso).symm
    (hA.leftAdj.obj X).property

/-- **Mutation Inverse Equivalence (`R_A(L_A X) ≅ X` for `X ∈ ^⊥ A`):**
if `A` is admissible and `X ∈ ^⊥ A`, then applying `R_A` to `L_A(X)` recovers `X` up to
canonical isomorphism (fundamental theorem of triangulated mutations, Bondal–Kapranov [BK89]). -/
theorem rightMutation_leftMutation_iso {A : ObjectProperty C}
    [A.IsTriangulated] [A.IsClosedUnderIsomorphisms]
    (hA : AdmissibleData A) {X : C} (hX : A.leftOrthogonal X) :
    Nonempty (rightMutationObj hA.left (leftMutationObj hA.right X) ≅ X) := by
  set TL := leftMutationTriangle hA.right X
  set TR := rightMutationTriangle hA.left TL.obj₃
  have hTL : TL ∈ distTriang C := leftMutationTriangle_distinguished hA.right X
  have hTR : TR ∈ distTriang C := rightMutationTriangle_distinguished hA.left TL.obj₃
  have hA1 : A TL.rotate.obj₃ := A.le_shift 1 _ (hA.right.rightAdj.obj X).property
  have hA2 : A TR.obj₃ := (hA.left.leftAdj.obj TL.obj₃).property
  obtain ⟨α, hα, _⟩ := leftAdmissible_unit_factor hA.left hA1 TL.rotate.mor₂
  have hα' : TR.mor₂ ≫ α = TL.rotate.mor₂ := hα
  have hzero : TL.rotate.mor₁ ≫ TR.mor₂ = 0 := hX _ hA2
  obtain ⟨β, hβ⟩ := Triangle.yoneda_exact₂ TL.rotate (rot_of_distTriang TL hTL) TR.mor₂ hzero
  have hβ' : TL.rotate.mor₂ ≫ β = TR.mor₂ := hβ.symm
  have hαβ : α ≫ β = 𝟙 TR.obj₃ := by
    have huniq := leftAdmissible_unit_factor hA.left hA2 TR.mor₂
    have h1 : hA.left.adj.unit.app TL.obj₃ ≫ (α ≫ β) = TR.mor₂ := by
      exact (Category.assoc TR.mor₂ α β).symm.trans ((congrArg (· ≫ β) hα').trans hβ')
    exact huniq.unique h1 (Category.comp_id _)
  have hβα : β ≫ α = 𝟙 TL.rotate.obj₃ := by
    have hdiff : TL.rotate.mor₂ ≫ (β ≫ α - 𝟙 TL.rotate.obj₃) = 0 := by
      rw [Preadditive.comp_sub, Category.comp_id]
      have h1 : TL.rotate.mor₂ ≫ (β ≫ α) = TL.rotate.mor₂ :=
        (Category.assoc TL.rotate.mor₂ β α).symm.trans ((congrArg (· ≫ α) hβ').trans hα')
      rw [h1, sub_self]
    obtain ⟨γ, hγ⟩ := Triangle.yoneda_exact₃ TL.rotate (rot_of_distTriang TL hTL)
      (β ≫ α - 𝟙 TL.rotate.obj₃) hdiff
    have hX1 : A.leftOrthogonal (TL.rotate.obj₁⟦(1 : ℤ)⟧) := A.leftOrthogonal.le_shift 1 X hX
    have hγ0 : γ = 0 := hX1 γ hA1
    rw [hγ0, comp_zero] at hγ
    exact sub_eq_zero.mp hγ
  have hIsoα : IsIso α := ⟨⟨β, hαβ, hβα⟩⟩
  obtain ⟨u, hu₁, hu₂⟩ := complete_distinguished_triangle_morphism₁ TR TL.rotate hTR
    (rot_of_distTriang TL hTL) (𝟙 TL.obj₃) α (by
      change TR.mor₂ ≫ α = 𝟙 TL.obj₃ ≫ TL.rotate.mor₂
      rw [Category.id_comp, hα'])
  let φ : TR ⟶ TL.rotate :=
    ⟨u, 𝟙 TL.obj₃, α, hu₁, by
      change TR.mor₂ ≫ α = 𝟙 TL.obj₃ ≫ TL.rotate.mor₂
      rw [Category.id_comp, hα'], hu₂⟩
  have hIsoU : IsIso φ.hom₁ :=
    isIso₁_of_isIso₂₃ φ hTR (rot_of_distTriang TL hTL) (by change IsIso (𝟙 TL.obj₃); infer_instance)
      (by change IsIso α; exact hIsoα)
  exact ⟨@asIso _ _ _ _ u hIsoU⟩

/-- **Dual Mutation Inverse Equivalence (`L_A(R_A Y) ≅ Y` for `Y ∈ A^⊥`):** -/
theorem leftMutation_rightMutation_iso {A : ObjectProperty C}
    [A.IsTriangulated] [A.IsClosedUnderIsomorphisms]
    (hA : AdmissibleData A) {Y : C} (hY : A.rightOrthogonal Y) :
    Nonempty (leftMutationObj hA.right (rightMutationObj hA.left Y) ≅ Y) := by
  set TR := rightMutationTriangle hA.left Y
  set TL := leftMutationTriangle hA.right TR.obj₁
  have hTR : TR ∈ distTriang C := rightMutationTriangle_distinguished hA.left Y
  have hTL : TL ∈ distTriang C := leftMutationTriangle_distinguished hA.right TR.obj₁
  have hA1 : A TR.invRotate.obj₁ := A.le_shift (-1) _ (hA.left.leftAdj.obj Y).property
  have hA2 : A TL.obj₁ := (hA.right.rightAdj.obj TR.obj₁).property
  have hTRinv := inv_rot_of_distTriang TR hTR
  obtain ⟨α, hα, _⟩ := rightAdmissible_counit_factor hA.right hA1 TR.invRotate.mor₁
  have hα' : α ≫ TL.mor₁ = TR.invRotate.mor₁ := hα
  have hzero : TL.mor₁ ≫ TR.invRotate.mor₂ = 0 := hY _ hA2
  obtain ⟨β, hβ⟩ := Triangle.coyoneda_exact₂ TR.invRotate hTRinv TL.mor₁ hzero
  have hβ' : β ≫ TR.invRotate.mor₁ = TL.mor₁ := hβ.symm
  have hβα : β ≫ α = 𝟙 TL.obj₁ := by
    have huniq := rightAdmissible_counit_factor hA.right hA2 TL.mor₁
    have h1 : (β ≫ α) ≫ hA.right.adj.counit.app TR.obj₁ = TL.mor₁ :=
      (Category.assoc β α TL.mor₁).trans ((congrArg (β ≫ ·) hα').trans hβ')
    exact huniq.unique h1 (Category.id_comp _)
  have hαβ : α ≫ β = 𝟙 TR.invRotate.obj₁ := by
    have hdiff : (α ≫ β - 𝟙 TR.invRotate.obj₁) ≫ TR.invRotate.mor₁ = 0 := by
      rw [Preadditive.sub_comp, Category.id_comp]
      have h1 : (α ≫ β) ≫ TR.invRotate.mor₁ = TR.invRotate.mor₁ :=
        (Category.assoc α β TR.invRotate.mor₁).trans ((congrArg (α ≫ ·) hβ').trans hα')
      rw [h1, sub_self]
    have hdiff1 : ((α ≫ β - 𝟙 TR.invRotate.obj₁)⟦(1 : ℤ)⟧') ≫ TR.invRotate.mor₁⟦(1 : ℤ)⟧' = 0 := by
      rw [← Functor.map_comp, hdiff, Functor.map_zero]
    obtain ⟨γ, hγ⟩ := Triangle.coyoneda_exact₁ TR.invRotate hTRinv
      ((α ≫ β - 𝟙 TR.invRotate.obj₁)⟦(1 : ℤ)⟧') hdiff1
    have hA1' : A (TR.invRotate.obj₁⟦(1 : ℤ)⟧) := A.le_shift 1 _ hA1
    have hγ0 : γ = 0 := hY γ hA1'
    rw [hγ0, zero_comp] at hγ
    exact sub_eq_zero.mp ((shiftFunctor C (1 : ℤ)).map_injective (by simpa using hγ))
  have hIsoα : IsIso α := ⟨⟨β, hαβ, hβα⟩⟩
  have hcomm : TR.invRotate.mor₁ ≫ 𝟙 TR.invRotate.obj₂ = α ≫ TL.mor₁ := by
    rw [Category.comp_id, hα']
  obtain ⟨u, hu₁, hu₂⟩ := complete_distinguished_triangle_morphism TR.invRotate TL hTRinv hTL
    α (𝟙 TR.invRotate.obj₂) hcomm
  let φ : TR.invRotate ⟶ TL :=
    ⟨α, 𝟙 TR.invRotate.obj₂, u, hcomm, hu₁, hu₂⟩
  have hIsoU : IsIso φ.hom₃ :=
    isIso₃_of_isIso₁₂ φ hTRinv hTL (by change IsIso α; exact hIsoα)
      (by change IsIso (𝟙 TR.invRotate.obj₂); infer_instance)
  exact ⟨(@asIso _ _ _ _ u hIsoU).symm⟩

end AdmissibleMutations

/-! ### 3. Residual categories and Lefschetz decompositions ([KS20], for Lefschetz decompositions) -/

section LefschetzResidual

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The **residual category** `ℛ = 𝒩^⊥` of a triangulated subcategory `𝒩 ⊆ C` ([KS20]). -/
abbrev residualCategory (N : ObjectProperty C) : ObjectProperty C := N.rightOrthogonal

instance residualCategory_isTriangulated (N : ObjectProperty C) [N.IsTriangulated] :
    (residualCategory N).IsTriangulated :=
  inferInstance

/-- Image of an object property under an autoequivalence `T : C ≌ C` (e.g. twist by `𝒪(1)`). -/
def twistProp (T : C ≌ C) (P : ObjectProperty C) : ObjectProperty C :=
  fun X => P (T.inverse.obj X)

/-- A **Lefschetz decomposition** of length `m` with respect to an autoequivalence `T : C ≌ C`
(typically `- ⊗ 𝒪(1)`): a descending chain `B (m-1) ≤ ... ≤ B 1 ≤ B 0` such that the twisted
blocks `i ↦ (T^i)(B i)` form a semiorthogonal sequence. -/
def IsLefschetzDecomposition (T : C ≌ C) {m : ℕ} (B : Fin m → ObjectProperty C) : Prop :=
  (∀ i j : Fin m, i ≤ j → B j ≤ B i) ∧
  IsSemiorthogonalSequence fun i : Fin m =>
    Nat.iterate (twistProp T) i.1 (B i)

/-- A **rectangular Lefschetz decomposition**: all Lefschetz blocks coincide (`B i = B 0`). -/
def IsRectangularLefschetz (T : C ≌ C) {m : ℕ} (B : Fin m → ObjectProperty C) : Prop :=
  IsLefschetzDecomposition T B ∧ ∀ i j : Fin m, B i = B j

/-- The **induced polarization** `τ_ℛ(X) := L_{B₀}(T⁻¹(X))` on the residual category ([KS20, Thm 2.8])
for a right-admissible starting block `B₀`. -/
def inducedPolarizationObj (T : C ≌ C) {B0 : ObjectProperty C}
    [B0.IsTriangulated] [B0.IsClosedUnderIsomorphisms]
    (hB0 : RightAdmissibleData B0) (X : C) : C :=
  leftMutationObj hB0 (T.inverse.obj X)

theorem inducedPolarizationObj_mem_rightOrthogonal (T : C ≌ C) {B0 : ObjectProperty C}
    [B0.IsTriangulated] [B0.IsClosedUnderIsomorphisms]
    (hB0 : RightAdmissibleData B0) (X : C) :
    B0.rightOrthogonal (inducedPolarizationObj T hB0 X) :=
  leftMutationObj_mem_rightOrthogonal hB0 (T.inverse.obj X)

end LefschetzResidual

/-! ### 4. Concrete Compiled Examples -/

section Examples

/-- The zero subcategory `{X | IsZero X}` is admissible in any pretriangulated category. -/
def zeroProp (C : Type*) [Category C] [HasZeroObject C] : ObjectProperty C :=
  fun X => IsZero X

instance zeroProp_isClosedUnderIsomorphisms (C : Type*) [Category C] [HasZeroObject C] :
    (zeroProp C).IsClosedUnderIsomorphisms where
  of_iso e hX := IsZero.of_iso hX e.symm

instance zeroProp_containsZero (C : Type*) [Category C] [HasZeroObject C] :
    (zeroProp C).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, isZero_zero C⟩

instance zeroProp_isStableUnderShift (C : Type*) [Category C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] :
    (zeroProp C).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun _ hX => (shiftFunctor C n).map_isZero hX⟩

instance zeroProp_isTriangulatedClosed₂ (C : Type*) [Category C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] :
    (zeroProp C).IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT h₁ h₃ =>
    T.isZero₂_of_isZero₁₃ hT h₁ h₃

instance zeroProp_isTriangulated (C : Type*) [Category C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] :
    (zeroProp C).IsTriangulated where

def zeroSubcategory_rightAdmissible (C : Type*) [Category C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] :
    RightAdmissibleData (zeroProp C) where
  rightAdj := (Functor.const C).obj ⟨0, isZero_zero C⟩
  adj := Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y =>
        { toFun := fun _ => 0
          invFun := fun _ => X.property.to_ Y
          left_inv := fun _ => X.property.eq_of_src _ _
          right_inv := fun _ => (zeroProp C).ι.map_injective ((isZero_zero C).eq_of_tgt _ _) }
      homEquiv_naturality_left_symm := fun {X' _ _} _ _ => X'.property.eq_of_src _ _
      homEquiv_naturality_right := fun _ _ => by simp }

/-- Concrete verification on `DerivedCategory (ModuleCat ℚ)`: `ℚ[0]` is a genuine exceptional
object (`End(ℚ[0]) ≃ₗ[ℚ] ℚ` and `Hom(ℚ[0], ℚ[n]) = 0` for all `n ≠ 0`)! -/
theorem ratSingle0_isExceptional :
    letI := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
    letI : Linear ℚ (DerivedCategory (ModuleCat.{0} ℚ)) := inferInstance
    IsExceptional ℚ
      ((DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)) := by
  let := HasDerivedCategory.standard (ModuleCat.{0} ℚ)
  constructor
  · let F := DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0
    have hFF : F.FullyFaithful := Functor.FullyFaithful.ofFullyFaithful F
    let e1 : (F.obj (ModuleCat.of ℚ ℚ) ⟶ F.obj (ModuleCat.of ℚ ℚ)) ≃ₗ[ℚ]
        (ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) :=
      { toFun := hFF.preimage
        invFun := F.map
        left_inv := hFF.map_preimage
        right_inv := hFF.preimage_map
        map_add' := fun f g => hFF.map_injective (by simp)
        map_smul' := fun c f => hFF.map_injective (by simp) }
    let e2 : (ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) ≃ₗ[ℚ] ℚ :=
      { toFun := fun φ => φ.hom 1
        invFun := fun c => ModuleCat.ofHom (c • LinearMap.id)
        left_inv := fun φ => by
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro x
          change (φ.hom 1) • x = φ.hom x
          have hx : x = x • (1 : ℚ) := by simp
          conv_rhs => rw [hx, φ.hom.map_smul]
          simp [mul_comm]
        right_inv := fun c => by simp
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact ⟨e1.trans e2⟩
  · intro n hn
    refine subsingleton_of_forall_eq 0 fun f => ?_
    let Q := ModuleCat.of ℚ ℚ
    haveI : Projective Q := ModuleCat.projective_of_free (Module.Basis.singleton Unit ℚ)
    have hiso1 : DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{0} ℚ) 0).obj Q) ≅
        (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj Q :=
      ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{0} ℚ) 0).app Q).symm
    have hiso2 : ((DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj Q)⟦n⟧ ≅
        DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{0} ℚ) (-n)).obj Q) :=
      (((DerivedCategory.singleFunctors (ModuleCat.{0} ℚ)).shiftIso n (-n) 0 (by omega)).app Q) ≪≫
        ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{0} ℚ) (-n)).app Q)
    set φ := hiso1.hom ≫ f ≫ hiso2.hom
    suffices hφ : φ = 0 by
      have h1 : f ≫ hiso2.hom = 0 := (cancel_epi hiso1.hom).mp (by simpa [φ] using hφ)
      exact (cancel_mono hiso2.hom).mp (by simpa using h1)
    by_cases hpos : 0 < n
    · exact DerivedCategory.from_singleFunctor_obj_eq_zero_of_projective φ (-n) (by omega)
    · have hneg : 0 < -n := by omega
      have hLE : DerivedCategory.TStructure.t.IsLE
          (DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{0} ℚ) 0).obj Q)) 0 :=
        (DerivedCategory.isLE_Q_obj_iff _ 0).mpr inferInstance
      have hGE : DerivedCategory.TStructure.t.IsGE
          (DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{0} ℚ) (-n)).obj Q)) (-n) :=
        (DerivedCategory.isGE_Q_obj_iff _ (-n)).mpr inferInstance
      exact DerivedCategory.TStructure.t.zero_of_isLE_of_isGE φ 0 (-n) hneg hLE hGE

end Examples

end KPOrth.Triangulated

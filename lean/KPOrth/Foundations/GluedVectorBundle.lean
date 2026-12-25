-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Data.Rat.Defs

@[expose] public section

/-!
# Shared Algebraic-Geometry Foundation: Coherent & Locally Free Sheaves, Glued Vector Bundles
# from Čech Cocycles, `D^b_{Coh}(X)`, and Derived Pushforward / Pullback

General, pure-Mathlib `v4.37.1` sheaf and derived-category foundation supporting glued vector bundles on `OGr(k, V)` and (tautological bundles `𝒰_k, 𝒬_{N-k}, 𝒮_{N-2k}, 𝒪(H_k)` on `OGr(k, V)` and `OFl(m, k; V)`)
homogeneous vector bundles `G ×^P W` on `G/P` and `D^b_{Coh}(X)`.

## Main definitions and proved theorems

1. **Coherent and locally free `𝒪_X`-modules (Stacks Project Tag 01BV):**
   - `IsLocallyFiniteTypeOn`, `IsLocallyFreeOfRank`, `IsLocallyFreeFiniteRank`, `IsCoherent`.
2. **Čech Matrix Cocycles and Genuine Glued Vector Bundles (`gluedVectorBundle`):**
   - `CocycleData X r`: open cover `{U_i}` (`⨆ i, U_i = ⊤`) and matrix cocycle
     `g i j : Matrix (Fin r) (Fin r) Γ(X, U_i ⊓ U_j)` with `g i i = 1` and
     `res(g i j) * res(g j k) = res(g i k)` on triple overlaps.
   - `gluedVectorBundle C : X.Modules` — an ACTUAL `SheafOfModules X.ringCatSheaf` with
     **proved** `Presheaf.IsSheaf` and **proved** `gluedVectorBundle_locallyFree`
     (`IsLocallyFreeOfRank (gluedVectorBundle C) r`).
   - Functorial cocycle constructions (all cocycle laws proved):
     `CocycleData.trivial`, `CocycleData.dual`, `CocycleData.det`, `CocycleData.tensor`,
     `CocycleData.pullback`, and global bundle morphisms `CocycleData.homMorSameCover`.
3. **Bounded coherent derived category `D^b_{Coh}(X)` and genuine derived functors:**
   - `BoundedCoherentDerived X`, `IsPureVectorBundle`,
   - `derivedPushforwardPlus f` (`Rf_*` via Mathlib `Functor.rightDerivedFunctorPlus`),
   - `exactDerivedPullback f` (`Lf^*` for flat/exact `f` via Mathlib `Functor.mapDerivedCategory`).
4. **Concrete compiled examples:**
   - `structureSheaf_locallyFree`, `O_SpecQ_coherent`, `trivialBundle_SpecQ_rank2_locallyFree`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace KPOrth.Bundles

universe u

/-! ### 1. Coherent and locally free `𝒪_X`-modules (Stacks Project Tag 01BV) -/

/-- Local finite generation (Stacks Project Tag 01B4). -/
def IsLocallyFiniteTypeOn {X : Scheme.{u}} (M : X.Modules) (U : X.Opens) : Prop :=
  ∀ x ∈ U, ∃ (V : X.Opens) (_ : x ∈ V) (_ : V ≤ U) (m : ℕ) (s : Fin m → M.val.obj (Opposite.op V)),
    ∀ (W : X.Opens) (hWV : W ≤ V) (t : M.val.obj (Opposite.op W)) (y : W),
      ∃ (W' : X.Opens) (_ : y.1 ∈ W') (hW'W : W' ≤ W) (c : Fin m → Γ(X, W')),
        M.val.map (homOfLE hW'W).op t =
          ∑ i : Fin m, c i • M.val.map (homOfLE (hW'W.trans hWV)).op (s i)

/-- Locally free of finite rank `r` on `X`: every point has an open neighborhood `U` over which
all restrictions `M(V)` (`V ≤ U`) have compatible `Γ(X, V)`-bases of size `r`. -/
def IsLocallyFreeOfRank {X : Scheme.{u}} (M : X.Modules) (r : ℕ) : Prop :=
  ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (e : Fin r → M.val.obj (Opposite.op U)),
    ∀ (V : X.Opens) (hVU : V ≤ U),
      ∃ (b : Module.Basis (Fin r) Γ(X, V) (M.val.obj (Opposite.op V))),
        ∀ i : Fin r, b i = M.val.map (homOfLE hVU).op (e i)

/-- Locally free of finite rank (a vector bundle on `X`). -/
def IsLocallyFreeFiniteRank {X : Scheme.{u}} (M : X.Modules) : Prop :=
  ∃ r : ℕ, IsLocallyFreeOfRank M r

/-- Coherent `𝒪_X`-module (Stacks Project Tag 01BV). -/
def IsCoherent {X : Scheme.{u}} (M : X.Modules) : Prop :=
  IsLocallyFiniteTypeOn M ⊤ ∧
  ∀ (U : X.Opens) (m : ℕ) (s : Fin m → M.val.obj (Opposite.op U)),
    ∀ x ∈ U, ∃ (V : X.Opens) (_ : x ∈ V) (hVU : V ≤ U)
      (p : ℕ) (rels : Fin p → Fin m → Γ(X, V)),
      (∀ j : Fin p, ∑ i : Fin m, rels j i • M.val.map (homOfLE hVU).op (s i) = 0) ∧
      ∀ (W : X.Opens) (hWV : W ≤ V) (a : Fin m → Γ(X, W)),
        (∑ i : Fin m, a i • M.val.map (homOfLE (hWV.trans hVU)).op (s i) = 0) →
        ∀ y : W, ∃ (W' : X.Opens) (_ : y.1 ∈ W') (hW'W : W' ≤ W) (c : Fin p → Γ(X, W')),
          ∀ i : Fin m, X.presheaf.map (homOfLE hW'W).op (a i) =
            ∑ j : Fin p, c j * X.presheaf.map (homOfLE (hW'W.trans hWV)).op (rels j i)

/-! ### 2. Čech Matrix Cocycles and Glued Vector Bundles `gluedVectorBundle` -/

/-- Auxiliary notation for restriction of sections of `𝒪_X` along an inclusion `V ≤ U`. -/
abbrev res {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom

@[simp]
lemma res_refl {X : Scheme.{u}} (U : X.Opens) (x : Γ(X, U)) :
    res (le_rfl : U ≤ U) x = x := by
  change (X.presheaf.map (𝟙 (Opposite.op U))) x = x
  simp

lemma res_comp {X : Scheme.{u}} {U V W : X.Opens} (hWV : W ≤ V) (hVU : V ≤ U) (x : Γ(X, U)) :
    res hWV (res hVU x) = res (hWV.trans hVU) x := by
  have h : (homOfLE hVU).op ≫ (homOfLE hWV).op = (homOfLE (hWV.trans hVU)).op := rfl
  change (X.presheaf.map (homOfLE hVU).op ≫ X.presheaf.map (homOfLE hWV).op) x =
    X.presheaf.map (homOfLE (hWV.trans hVU)).op x
  rw [← Functor.map_comp, h]

/-- Matrix 1-cocycle data of rank `r` on a scheme `X`:
an open cover `{U_i}_{i ∈ I}` (`⨆ i, U_i = ⊤`) together with transition matrices
`g i j : Matrix (Fin r) (Fin r) Γ(X, U_i ⊓ U_j)` satisfying `g i i = 1` and
`res(g i j) * res(g j k) = res(g i k)` on triple overlaps `U_i ⊓ U_j ⊓ U_k`. -/
structure CocycleData (X : Scheme.{u}) (r : ℕ) where
  I : Type u
  U : I → X.Opens
  cover : ⨆ i, U i = ⊤
  g : (i j : I) → Matrix (Fin r) (Fin r) Γ(X, U i ⊓ U j)
  g_diag : ∀ i : I, g i i = 1
  g_cocycle : ∀ i j k : I,
    (g i j).map (res (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U j from inf_le_left)) *
      (g j k).map (res (show U i ⊓ U j ⊓ U k ≤ U j ⊓ U k from
        le_inf (inf_le_left.trans inf_le_right) inf_le_right)) =
    (g i k).map (res (show U i ⊓ U j ⊓ U k ≤ U i ⊓ U k from
      le_inf (inf_le_left.trans inf_le_left) inf_le_right))

namespace CocycleData

variable {X : Scheme.{u}} {r : ℕ}

/-- Every transition matrix `g i j` is invertible with inverse `g j i` (up to `inf_comm`). -/
lemma g_mul_symm (C : CocycleData X r) (i j : C.I) :
    (C.g i j) * (C.g j i).map (res (show C.U i ⊓ C.U j ≤ C.U j ⊓ C.U i from
      le_inf inf_le_right inf_le_left)) = 1 := by
  have h := C.g_cocycle i j i
  have hle : C.U i ⊓ C.U j ≤ C.U i ⊓ C.U j ⊓ C.U i :=
    le_inf le_rfl inf_le_left
  have hmap := congrArg (Matrix.map · (res hle)) h
  rw [Matrix.map_mul] at hmap
  ext a b
  have hval := congrFun (congrFun hmap a) b
  simp only [Matrix.map_apply, Matrix.mul_apply, res_comp, C.g_diag] at hval ⊢
  have h1 : ∀ c : Fin r, res (le_rfl : C.U i ⊓ C.U j ≤ C.U i ⊓ C.U j) (C.g i j a c) = C.g i j a c :=
    fun c => res_refl _ _
  have hdiag : (res (hle.trans (le_inf (inf_le_left.trans inf_le_left) inf_le_right)))
      ((1 : Matrix (Fin r) (Fin r) Γ(X, C.U i ⊓ C.U i)) a b) =
      (1 : Matrix (Fin r) (Fin r) Γ(X, C.U i ⊓ C.U j)) a b := by
    by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
  simpa only [h1, hdiag] using hval

lemma g_det_isUnit (C : CocycleData X r) (i j : C.I) : IsUnit (C.g i j).det := by
  have h := congrArg Matrix.det (C.g_mul_symm i j)
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact isUnit_iff_exists_inv.mpr ⟨_, h⟩

/-- A section of the glued vector bundle `gluedVectorBundle C` over an open `W : X.Opens`:
a family of `r`-tuples `sec i : Fin r → Γ(X, W ⊓ U_i)` satisfying the gluing transition law
`res(sec i) = res(g i j) · res(sec j)` on `W ⊓ U_i ⊓ U_j`. -/
@[ext]
structure Section (C : CocycleData X r) (W : X.Opens) where
  sec : (i : C.I) → Fin r → Γ(X, W ⊓ C.U i)
  compat : ∀ (i j : C.I) (a : Fin r),
    res (show W ⊓ C.U i ⊓ C.U j ≤ W ⊓ C.U i from inf_le_left) (sec i a) =
      ∑ b : Fin r,
        res (show W ⊓ C.U i ⊓ C.U j ≤ C.U i ⊓ C.U j from
          le_inf (inf_le_left.trans inf_le_right) inf_le_right) (C.g i j a b) *
        res (show W ⊓ C.U i ⊓ C.U j ≤ W ⊓ C.U j from
          le_inf (inf_le_left.trans inf_le_left) inf_le_right) (sec j b)

instance (C : CocycleData X r) (W : X.Opens) : Zero (Section C W) where
  zero :=
    { sec := fun _ _ => 0
      compat := fun _ _ _ => by simp }

instance (C : CocycleData X r) (W : X.Opens) : Add (Section C W) where
  add s t :=
    { sec := fun i a => s.sec i a + t.sec i a
      compat := fun i j a => by
        rw [map_add, s.compat i j a, t.compat i j a, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ => by rw [map_add, mul_add] }

instance (C : CocycleData X r) (W : X.Opens) : Neg (Section C W) where
  neg s :=
    { sec := fun i a => -s.sec i a
      compat := fun i j a => by
        rw [map_neg, s.compat i j a, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun b _ => by rw [map_neg, mul_neg] }

instance (C : CocycleData X r) (W : X.Opens) : AddCommGroup (Section C W) where
  add := (· + ·)
  zero := 0
  neg := (- ·)
  add_assoc _ _ _ := by apply Section.ext; funext i a; exact add_assoc _ _ _
  zero_add _ := by apply Section.ext; funext i a; exact zero_add _
  add_zero _ := by apply Section.ext; funext i a; exact add_zero _
  neg_add_cancel _ := by apply Section.ext; funext i a; exact neg_add_cancel _
  add_comm _ _ := by apply Section.ext; funext i a; exact add_comm _ _
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

instance (C : CocycleData X r) (W : X.Opens) : Module Γ(X, W) (Section C W) where
  smul c s :=
    { sec := fun i a => res (show W ⊓ C.U i ≤ W from inf_le_left) c * s.sec i a
      compat := fun i j a => by
        rw [map_mul, s.compat i j a, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [map_mul, res_comp, res_comp]
        ring }
  one_smul s := by
    apply Section.ext; funext i a
    change res (inf_le_left : W ⊓ C.U i ≤ W) (1 : Γ(X, W)) * s.sec i a = s.sec i a
    simp
  mul_smul c d s := by
    apply Section.ext; funext i a
    change res (inf_le_left : W ⊓ C.U i ≤ W) (c * d) * s.sec i a =
      res (inf_le_left : W ⊓ C.U i ≤ W) c * (res (inf_le_left : W ⊓ C.U i ≤ W) d * s.sec i a)
    rw [map_mul, mul_assoc]
  smul_zero c := by
    apply Section.ext; funext i a
    change res (inf_le_left : W ⊓ C.U i ≤ W) c * 0 = 0
    exact mul_zero _
  smul_add c s t := by
    apply Section.ext; funext i a
    change res (inf_le_left : W ⊓ C.U i ≤ W) c * (s.sec i a + t.sec i a) =
      res (inf_le_left : W ⊓ C.U i ≤ W) c * s.sec i a + res (inf_le_left : W ⊓ C.U i ≤ W) c * t.sec i a
    exact mul_add _ _ _
  add_smul c d s := by
    apply Section.ext; funext i a
    change res (inf_le_left : W ⊓ C.U i ≤ W) (c + d) * s.sec i a =
      res (inf_le_left : W ⊓ C.U i ≤ W) c * s.sec i a + res (inf_le_left : W ⊓ C.U i ≤ W) d * s.sec i a
    rw [map_add, add_mul]
  zero_smul s := by
    apply Section.ext; funext i a
    change res (inf_le_left : W ⊓ C.U i ≤ W) (0 : Γ(X, W)) * s.sec i a = 0
    rw [map_zero, zero_mul]

/-- Restriction map on glued sections along `V ≤ W`. -/
def resSection (C : CocycleData X r) {W V : X.Opens} (h : V ≤ W) (s : Section C W) :
    Section C V where
  sec i a := res (inf_le_inf_right (C.U i) h) (s.sec i a)
  compat i j a := by
    have hcomp := congrArg (res (inf_le_inf_right (C.U j) (inf_le_inf_right (C.U i) h))) (s.compat i j a)
    rw [res_comp, map_sum] at hcomp
    rw [res_comp]
    refine hcomp.trans (Finset.sum_congr rfl fun b _ => ?_)
    rw [map_mul, res_comp, res_comp, res_comp]

instance (C : CocycleData X r) (W : (X.Opens)ᵒᵖ) :
    Module (X.ringCatSheaf.obj.obj W) (Section C W.unop) :=
  inferInstanceAs (Module Γ(X, W.unop) (Section C W.unop))

/-- The presheaf of `𝒪_X`-modules associated to `CocycleData X r`. -/
def toPresheafOfModules (C : CocycleData X r) : X.PresheafOfModules where
  obj W := ModuleCat.of (X.ringCatSheaf.obj.obj W) (Section C W.unop)
  map {W V} f :=
    ModuleCat.ofHom (R := X.ringCatSheaf.obj.obj W)
      (X := ModuleCat.of (X.ringCatSheaf.obj.obj W) (Section C W.unop))
      (Y := (ModuleCat.restrictScalars (X.ringCatSheaf.obj.map f).hom).obj
        (ModuleCat.of (X.ringCatSheaf.obj.obj V) (Section C V.unop)))
      { toFun := resSection C (leOfHom f.unop)
        map_add' := fun s t => by apply Section.ext; funext i a; exact map_add _ _ _
        map_smul' := fun c s => by
          apply Section.ext; funext i a
          change res _ (res _ c * s.sec i a) = res _ (res (leOfHom f.unop) c) * res _ (s.sec i a)
          rw [map_mul, res_comp, res_comp] }
  map_id W := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext; intro s
    apply Section.ext; funext i a
    exact res_refl _ _
  map_comp {W V U} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext; intro s
    apply Section.ext; funext i a
    exact (res_comp _ _ _).symm

/-- **Proved sheaf condition:** `C.toPresheafOfModules` is a genuine sheaf of `𝒪_X`-modules
(proved directly from `X.sheaf.2` via `isSheaf_iff_isSheafUniqueGluing`)! -/
theorem toPresheafOfModules_isSheaf (C : CocycleData X r) :
    TopCat.Presheaf.IsSheaf C.toPresheafOfModules.presheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  let sf' : ∀ k : ι, Section C (U k) := sf
  have hO := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mp X.sheaf.2
  have hsup : ∀ i : C.I, (⨆ k : ι, U k ⊓ C.U i) = (⨆ k : ι, U k) ⊓ C.U i := by
    intro i; ext x; simp [Opens.mem_iSup]
  have hglue_i : ∀ (i : C.I) (a : Fin r),
      ∃! t : Γ(X, (⨆ k, U k) ⊓ C.U i),
        ∀ k : ι, res (inf_le_inf_right (C.U i) (le_iSup U k)) t = (sf' k).sec i a := by
    intro i a
    have hcomp : TopCat.Presheaf.IsCompatible X.presheaf (fun k : ι => U k ⊓ C.U i)
        (fun k => (sf' k).sec i a) := by
      intro k₁ k₂
      have h12' : resSection C (inf_le_left : U k₁ ⊓ U k₂ ≤ U k₁) (sf' k₁) =
          resSection C (inf_le_right : U k₁ ⊓ U k₂ ≤ U k₂) (sf' k₂) := hsf k₁ k₂
      have h12 := congrArg (fun s : Section C (U k₁ ⊓ U k₂) => s.sec i a) h12'
      have hL : res (show (U k₁ ⊓ C.U i) ⊓ (U k₂ ⊓ C.U i) ≤ U k₁ ⊓ C.U i from inf_le_left)
          ((sf' k₁).sec i a) =
          res (show (U k₁ ⊓ C.U i) ⊓ (U k₂ ⊓ C.U i) ≤ (U k₁ ⊓ U k₂) ⊓ C.U i from
            le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
              (inf_le_left.trans inf_le_right))
            (res (inf_le_inf_right (C.U i) inf_le_left) ((sf' k₁).sec i a)) :=
        (res_comp _ _ _).symm
      have hR : res (show (U k₁ ⊓ C.U i) ⊓ (U k₂ ⊓ C.U i) ≤ U k₂ ⊓ C.U i from inf_le_right)
          ((sf' k₂).sec i a) =
          res (show (U k₁ ⊓ C.U i) ⊓ (U k₂ ⊓ C.U i) ≤ (U k₁ ⊓ U k₂) ⊓ C.U i from
            le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
              (inf_le_left.trans inf_le_right))
            (res (inf_le_inf_right (C.U i) inf_le_right) ((sf' k₂).sec i a)) :=
        (res_comp _ _ _).symm
      change res (inf_le_left : (U k₁ ⊓ C.U i) ⊓ (U k₂ ⊓ C.U i) ≤ U k₁ ⊓ C.U i) ((sf' k₁).sec i a) =
        res (inf_le_right : (U k₁ ⊓ C.U i) ⊓ (U k₂ ⊓ C.U i) ≤ U k₂ ⊓ C.U i) ((sf' k₂).sec i a)
      rw [hL, hR]
      exact congrArg _ h12
    obtain ⟨t0, ht0, huniq0⟩ := hO (fun k : ι => U k ⊓ C.U i) (fun k => (sf' k).sec i a) hcomp
    let e : (⨆ k : ι, U k ⊓ C.U i) = (⨆ k : ι, U k) ⊓ C.U i := hsup i
    refine ⟨res (le_of_eq e.symm) t0, ?_, ?_⟩
    · intro k
      rw [res_comp]
      exact ht0 k
    · intro t ht
      have h1 : res (le_of_eq e) t = t0 := by
        apply huniq0
        intro k
        change res (le_iSup (fun k => U k ⊓ C.U i) k) (res (le_of_eq e) t) = (sf' k).sec i a
        rw [res_comp]
        exact ht k
      calc t = res le_rfl t := (res_refl _ _).symm
        _ = res (le_of_eq e.symm) (res (le_of_eq e) t) := (res_comp _ _ _).symm
        _ = res (le_of_eq e.symm) t0 := congrArg _ h1
  let secGlued : (i : C.I) → Fin r → Γ(X, (⨆ k, U k) ⊓ C.U i) :=
    fun i a => (hglue_i i a).choose
  have hsecGlued : ∀ i a k, res (inf_le_inf_right (C.U i) (le_iSup U k)) (secGlued i a) = (sf' k).sec i a :=
    fun i a => (hglue_i i a).choose_spec.1
  have hcompat : ∀ (i j : C.I) (a : Fin r),
      res (show (⨆ k, U k) ⊓ C.U i ⊓ C.U j ≤ (⨆ k, U k) ⊓ C.U i from inf_le_left) (secGlued i a) =
        ∑ b : Fin r,
          res (show (⨆ k, U k) ⊓ C.U i ⊓ C.U j ≤ C.U i ⊓ C.U j from
            le_inf (inf_le_left.trans inf_le_right) inf_le_right) (C.g i j a b) *
          res (show (⨆ k, U k) ⊓ C.U i ⊓ C.U j ≤ (⨆ k, U k) ⊓ C.U j from
            le_inf (inf_le_left.trans inf_le_left) inf_le_right) (secGlued j b) := by
    intro i j a
    have hcov : (⨆ k : ι, U k ⊓ C.U i ⊓ C.U j) = (⨆ k : ι, U k) ⊓ C.U i ⊓ C.U j := by
      ext x; simp [Opens.mem_iSup]
    set lhs := res (show (⨆ k, U k) ⊓ C.U i ⊓ C.U j ≤ (⨆ k, U k) ⊓ C.U i from inf_le_left) (secGlued i a)
    set rhs := ∑ b : Fin r,
      res (show (⨆ k, U k) ⊓ C.U i ⊓ C.U j ≤ C.U i ⊓ C.U j from
        le_inf (inf_le_left.trans inf_le_right) inf_le_right) (C.g i j a b) *
      res (show (⨆ k, U k) ⊓ C.U i ⊓ C.U j ≤ (⨆ k, U k) ⊓ C.U j from
        le_inf (inf_le_left.trans inf_le_left) inf_le_right) (secGlued j b)
    have hloc : ∀ k : ι,
        res (show U k ⊓ C.U i ⊓ C.U j ≤ (⨆ k, U k) ⊓ C.U i ⊓ C.U j from
          inf_le_inf_right _ (inf_le_inf_right _ (le_iSup U k))) lhs =
        res (show U k ⊓ C.U i ⊓ C.U j ≤ (⨆ k, U k) ⊓ C.U i ⊓ C.U j from
          inf_le_inf_right _ (inf_le_inf_right _ (le_iSup U k))) rhs := by
      intro k
      dsimp only [lhs, rhs]
      rw [res_comp, map_sum]
      have hL : res (show U k ⊓ C.U i ⊓ C.U j ≤ (⨆ k, U k) ⊓ C.U i from
          inf_le_left.trans (inf_le_inf_right (C.U i) (le_iSup U k))) (secGlued i a) =
          res (show U k ⊓ C.U i ⊓ C.U j ≤ U k ⊓ C.U i from inf_le_left) ((sf' k).sec i a) := by
        rw [← hsecGlued i a k, res_comp]
      rw [hL, (sf' k).compat i j a]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul, res_comp, res_comp, ← hsecGlued j b k, res_comp]
    have huniq := hO (fun k : ι => U k ⊓ C.U i ⊓ C.U j)
      (fun k => res (inf_le_inf_right _ (inf_le_inf_right _ (le_iSup U k))) lhs)
      (by
        intro k₁ k₂
        change res _ (res _ lhs) = res _ (res _ lhs)
        exact (res_comp _ _ lhs).trans (res_comp _ _ lhs).symm)
    have heq : res (le_of_eq hcov) lhs = res (le_of_eq hcov) rhs := by
      have h1 : res (le_of_eq hcov) lhs = huniq.choose :=
        huniq.choose_spec.2 _ (fun k => by change res _ (res _ lhs) = _; rw [res_comp])
      have h2 : res (le_of_eq hcov) rhs = huniq.choose :=
        huniq.choose_spec.2 _ (fun k => by change res _ (res _ rhs) = _; rw [res_comp]; exact (hloc k).symm)
      exact h1.trans h2.symm
    calc lhs = res (le_of_eq hcov.symm) (res (le_of_eq hcov) lhs) := by rw [res_comp, res_refl]
      _ = res (le_of_eq hcov.symm) (res (le_of_eq hcov) rhs) := congrArg _ heq
      _ = rhs := by rw [res_comp, res_refl]
  let glued : Section C (⨆ k, U k) := ⟨secGlued, hcompat⟩
  refine ⟨glued, ?_, ?_⟩
  · intro k
    apply Section.ext; funext i a
    exact hsecGlued i a k
  · intro t ht
    let t' : Section C (⨆ k, U k) := t
    change t' = glued
    exact Section.ext (funext fun i => funext fun a =>
      (hglue_i i a).choose_spec.2 (t'.sec i a) fun k =>
        congrArg (fun s : Section C (U k) => s.sec i a) (ht k))

/-- **The global glued vector bundle `gluedVectorBundle C : X.Modules`** associated to any
rank-`r` matrix cocycle `C : CocycleData X r` on a scheme `X`. -/
def gluedVectorBundle (C : CocycleData X r) : X.Modules where
  val := C.toPresheafOfModules
  isSheaf := C.toPresheafOfModules_isSheaf

/-- Over any open `V ≤ C.U k`, evaluation at chart `k` gives an explicit `Γ(X, V)`-linear
isomorphism `Γ(gluedVectorBundle C, V) ≃ₗ[Γ(X, V)] (Fin r → Γ(X, V))`. -/
def localTrivialization (C : CocycleData X r) (k : C.I) {V : X.Opens} (hVk : V ≤ C.U k) :
    ((gluedVectorBundle C).val.obj (Opposite.op V)) ≃ₗ[Γ(X, V)] (Fin r → Γ(X, V)) where
  toFun s a := res (le_inf le_rfl hVk) (s.sec k a)
  invFun v :=
    { sec := fun i a =>
        ∑ b : Fin r,
          res (show V ⊓ C.U i ≤ C.U i ⊓ C.U k from le_inf inf_le_right (inf_le_left.trans hVk))
            (C.g i k a b) *
          res (show V ⊓ C.U i ≤ V from inf_le_left) (v b)
      compat := fun i j a => by
        rw [map_sum]
        have hcoc := C.g_cocycle i j k
        have hle : V ⊓ C.U i ⊓ C.U j ≤ C.U i ⊓ C.U j ⊓ C.U k :=
          le_inf (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
            ((inf_le_left.trans inf_le_left).trans hVk)
        calc ∑ b : Fin r,
              res (show V ⊓ C.U i ⊓ C.U j ≤ V ⊓ C.U i from inf_le_left)
                (res (le_inf inf_le_right (inf_le_left.trans hVk)) (C.g i k a b) *
                  res inf_le_left (v b))
            = ∑ b : Fin r,
                res (hle.trans (le_inf (inf_le_left.trans inf_le_left) inf_le_right)) (C.g i k a b) *
                res (inf_le_left.trans inf_le_left) (v b) := by
                  refine Finset.sum_congr rfl fun b _ => ?_
                  rw [map_mul, res_comp, res_comp]
          _ = ∑ b : Fin r,
                (∑ c : Fin r,
                  res (hle.trans inf_le_left) (C.g i j a c) *
                  res (hle.trans (le_inf (inf_le_left.trans inf_le_right) inf_le_right)) (C.g j k c b)) *
                res (inf_le_left.trans inf_le_left) (v b) := by
                  refine Finset.sum_congr rfl fun b _ => congrArg (· * _) ?_
                  have hval := congrArg (res hle) (congrFun (congrFun hcoc a) b)
                  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul, res_comp] at hval
                  exact hval.symm
          _ = ∑ c : Fin r,
                res (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (C.g i j a c) *
                res (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
                  (∑ b : Fin r,
                    res (le_inf inf_le_right (inf_le_left.trans hVk)) (C.g j k c b) *
                    res inf_le_left (v b)) := by
                  simp only [Finset.sum_mul, mul_assoc]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun c _ => ?_
                  rw [map_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun b _ => ?_
                  rw [map_mul, res_comp, res_comp] }
  left_inv s := by
    apply Section.ext; funext i a
    have hcomp := s.compat i k a
    have hle : V ⊓ C.U i ≤ V ⊓ C.U i ⊓ C.U k := le_inf le_rfl (inf_le_left.trans hVk)
    have h1 := congrArg (res hle) hcomp
    rw [res_comp, res_refl, map_sum] at h1
    symm
    refine h1.trans (Finset.sum_congr rfl fun b _ => ?_)
    rw [map_mul, res_comp, res_comp, res_comp]
  right_inv v := by
    funext a
    change res (le_inf le_rfl hVk)
      (∑ b : Fin r,
        res (le_inf inf_le_right (inf_le_left.trans hVk)) (C.g k k a b) *
        res inf_le_left (v b)) = v a
    rw [map_sum]
    have hdiag : ∀ b : Fin r,
        res (le_inf le_rfl hVk)
          (res (le_inf inf_le_right (inf_le_left.trans hVk)) (C.g k k a b) *
            res inf_le_left (v b)) =
          if a = b then v b else 0 := by
      intro b
      rw [map_mul, res_comp, res_comp, res_refl, C.g_diag]
      by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
    simp [hdiag]
  map_add' s t := by funext a; exact map_add _ _ _
  map_smul' c s := by
    funext a
    change res _ (res _ c * s.sec k a) = c * res _ (s.sec k a)
    rw [map_mul, res_comp, res_refl]

/-- **Proved local freeness:** for EVERY matrix cocycle `C : CocycleData X r`,
`gluedVectorBundle C` is locally free of rank `r`! -/
theorem gluedVectorBundle_locallyFree (C : CocycleData X r) :
    IsLocallyFreeOfRank (gluedVectorBundle C) r := by
  intro x
  have hx : x ∈ (⊤ : X.Opens) := trivial
  rw [← C.cover, Opens.mem_iSup] at hx
  obtain ⟨k, hxk⟩ := hx
  let trivU := C.localTrivialization k (le_rfl : C.U k ≤ C.U k)
  let e : Fin r → (gluedVectorBundle C).val.obj (Opposite.op (C.U k)) :=
    fun a => trivU.symm (Pi.single a 1)
  refine ⟨C.U k, hxk, e, fun V hVU => ?_⟩
  let trivV := C.localTrivialization k hVU
  let b : Module.Basis (Fin r) Γ(X, V) ((gluedVectorBundle C).val.obj (Opposite.op V)) :=
    (Pi.basisFun Γ(X, V) (Fin r)).map trivV.symm
  refine ⟨b, fun a => ?_⟩
  apply trivV.injective
  have hL : trivV (b a) = Pi.single a (1 : Γ(X, V)) := by
    change trivV (trivV.symm (Pi.basisFun Γ(X, V) (Fin r) a)) = Pi.single a 1
    rw [trivV.apply_symm_apply]
    simp [Pi.basisFun_apply]
  have hR : trivV ((gluedVectorBundle C).val.map (homOfLE hVU).op (e a)) = Pi.single a (1 : Γ(X, V)) := by
    funext c
    have htriv : trivU (e a) = Pi.single a (1 : Γ(X, C.U k)) := trivU.apply_symm_apply _
    have htriv_c : trivU (e a) c = (Pi.single a (1 : Γ(X, C.U k)) : Fin r → Γ(X, C.U k)) c :=
      congrFun htriv c
    change res (le_inf le_rfl hVU) (res (inf_le_inf_right (C.U k) hVU) ((e a).sec k c)) =
      (Pi.single a (1 : Γ(X, V)) : Fin r → Γ(X, V)) c
    rw [res_comp]
    have hEq : res (le_inf le_rfl hVU |>.trans (inf_le_inf_right (C.U k) hVU)) ((e a).sec k c) =
        res hVU (trivU (e a) c) := by
      change res _ ((e a).sec k c) = res hVU (res (le_inf le_rfl le_rfl) ((e a).sec k c))
      rw [res_comp]
    rw [hEq, htriv_c]
    by_cases hca : c = a <;> simp [Pi.single_apply, hca]
  exact hL.trans hR.symm

/-! ### 3. Functorial Operations on Cocycles: Trivial, Dual, Det, Tensor, Pullback, Morphisms -/

/-- The trivial rank-`r` cocycle (`𝒪_X^⊕r`) over the single open `⊤`. -/
def trivial (X : Scheme.{u}) (r : ℕ) : CocycleData X r where
  I := PUnit
  U _ := ⊤
  cover := by ext x; simp [Opens.mem_iSup]
  g _ _ := 1
  g_diag _ := rfl
  g_cocycle _ _ _ := by
    simp [Matrix.map_one]

/-- The dual cocycle `C.dual`: transition matrix `((g i j)ᵀ)⁻¹ = (g j i)ᵀ`! -/
def dual (C : CocycleData X r) : CocycleData X r where
  I := C.I
  U := C.U
  cover := C.cover
  g i j := Matrix.transpose ((C.g j i).map (res (le_inf inf_le_right inf_le_left)))
  g_diag i := by
    ext a b
    change res (le_inf inf_le_right inf_le_left) ((C.g i i) b a) =
      (1 : Matrix (Fin r) (Fin r) _) a b
    rw [C.g_diag]
    by_cases hab : a = b
    · subst hab; simp [Matrix.one_apply]
    · have hba : b ≠ a := Ne.symm hab
      simp [Matrix.one_apply, hab, hba]
  g_cocycle i j k := by
    have h := C.g_cocycle k j i
    have hle : C.U i ⊓ C.U j ⊓ C.U k ≤ C.U k ⊓ C.U j ⊓ C.U i :=
      le_inf (le_inf inf_le_right (inf_le_left.trans inf_le_right)) (inf_le_left.trans inf_le_left)
    have ht := congrArg (fun M => Matrix.transpose (M.map (res hle))) h
    rw [Matrix.map_mul, Matrix.transpose_mul] at ht
    ext a b
    have hval := congrFun (congrFun ht a) b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, res_comp] at hval ⊢
    exact hval

/-- The determinant line-bundle cocycle `C.det : CocycleData X 1` (`det(E)`). -/
def det (C : CocycleData X r) : CocycleData X 1 where
  I := C.I
  U := C.U
  cover := C.cover
  g i j := Matrix.of fun _ _ => (C.g i j).det
  g_diag i := by
    ext a b; fin_cases a; fin_cases b
    change (C.g i i).det = 1
    rw [C.g_diag, Matrix.det_one]
  g_cocycle i j k := by
    ext a b; fin_cases a; fin_cases b
    have h := congrArg Matrix.det (C.g_cocycle i j k)
    rw [Matrix.det_mul] at h
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.map_apply, Matrix.of_apply]
    have hd1 : (res (show C.U i ⊓ C.U j ⊓ C.U k ≤ C.U i ⊓ C.U j from inf_le_left)) (C.g i j).det =
        ((C.g i j).map (res _)).det := RingHom.map_det _ _
    have hd2 : (res (show C.U i ⊓ C.U j ⊓ C.U k ≤ C.U j ⊓ C.U k from
        le_inf (inf_le_left.trans inf_le_right) inf_le_right)) (C.g j k).det =
        ((C.g j k).map (res _)).det := RingHom.map_det _ _
    have hd3 : (res (show C.U i ⊓ C.U j ⊓ C.U k ≤ C.U i ⊓ C.U k from
        le_inf (inf_le_left.trans inf_le_left) inf_le_right)) (C.g i k).det =
        ((C.g i k).map (res _)).det := RingHom.map_det _ _
    rw [hd1, hd2, hd3]
    exact h

/-- Kronecker product tensor cocycle `C₁.tensor C₂` on the refined cover `U₁_i ⊓ U₂_p`
representing `E₁ ⊗ E₂` of rank `r₁ * r₂`! -/
def tensor {r₁ r₂ : ℕ} (C₁ : CocycleData X r₁) (C₂ : CocycleData X r₂) :
    CocycleData X (r₁ * r₂) where
  I := C₁.I × C₂.I
  U p := C₁.U p.1 ⊓ C₂.U p.2
  cover := by
    ext x
    constructor
    · intro _; trivial
    · intro _
      change x ∈ ⨆ p : C₁.I × C₂.I, C₁.U p.1 ⊓ C₂.U p.2
      rw [Opens.mem_iSup]
      have h1 : x ∈ ⨆ i, C₁.U i := by rw [C₁.cover]; trivial
      have h2 : x ∈ ⨆ j, C₂.U j := by rw [C₂.cover]; trivial
      rw [Opens.mem_iSup] at h1 h2
      obtain ⟨i, hi⟩ := h1
      obtain ⟨j, hj⟩ := h2
      exact ⟨(i, j), hi, hj⟩
  g p q := Matrix.of fun a b =>
    let a' := finProdFinEquiv.symm a
    let b' := finProdFinEquiv.symm b
    res (show (C₁.U p.1 ⊓ C₂.U p.2) ⊓ (C₁.U q.1 ⊓ C₂.U q.2) ≤ C₁.U p.1 ⊓ C₁.U q.1 from
      le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)) (C₁.g p.1 q.1 a'.1 b'.1) *
    res (show (C₁.U p.1 ⊓ C₂.U p.2) ⊓ (C₁.U q.1 ⊓ C₂.U q.2) ≤ C₂.U p.2 ⊓ C₂.U q.2 from
      le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)) (C₂.g p.2 q.2 a'.2 b'.2)
  g_diag p := by
    ext a b
    simp only [Matrix.of_apply, C₁.g_diag, C₂.g_diag]
    by_cases hab : a = b
    · subst hab
      change res _ ((1 : Matrix (Fin r₁) (Fin r₁) _) _ _) *
        res _ ((1 : Matrix (Fin r₂) (Fin r₂) _) _ _) = (1 : Matrix _ _ _) a a
      simp [Matrix.one_apply]
    · have hne : finProdFinEquiv.symm a ≠ finProdFinEquiv.symm b :=
        fun h => hab (finProdFinEquiv.symm.injective h)
      have hne' : (finProdFinEquiv.symm a).1 ≠ (finProdFinEquiv.symm b).1 ∨
          (finProdFinEquiv.symm a).2 ≠ (finProdFinEquiv.symm b).2 := by
        by_contra h
        exact hne (Prod.ext (by_contra fun h1 => h (Or.inl h1)) (by_contra fun h2 => h (Or.inr h2)))
      change res _ ((1 : Matrix (Fin r₁) (Fin r₁) _) _ _) *
        res _ ((1 : Matrix (Fin r₂) (Fin r₂) _) _ _) = (1 : Matrix _ _ _) a b
      rcases hne' with h1 | h2
      · rw [Matrix.one_apply_ne h1, map_zero, zero_mul, Matrix.one_apply_ne hab]
      · rw [Matrix.one_apply_ne h2, map_zero, mul_zero, Matrix.one_apply_ne hab]
  g_cocycle p q s := by
    ext a b
    set a' := finProdFinEquiv.symm a
    set b' := finProdFinEquiv.symm b
    have h1 := congrFun (congrFun (C₁.g_cocycle p.1 q.1 s.1) a'.1) b'.1
    have h2 := congrFun (congrFun (C₂.g_cocycle p.2 q.2 s.2) a'.2) b'.2
    have hle1 : (C₁.U p.1 ⊓ C₂.U p.2) ⊓ (C₁.U q.1 ⊓ C₂.U q.2) ⊓ (C₁.U s.1 ⊓ C₂.U s.2) ≤
        C₁.U p.1 ⊓ C₁.U q.1 ⊓ C₁.U s.1 :=
      le_inf (le_inf ((inf_le_left.trans inf_le_left).trans inf_le_left)
        ((inf_le_left.trans inf_le_right).trans inf_le_left)) (inf_le_right.trans inf_le_left)
    have hle2 : (C₁.U p.1 ⊓ C₂.U p.2) ⊓ (C₁.U q.1 ⊓ C₂.U q.2) ⊓ (C₁.U s.1 ⊓ C₂.U s.2) ≤
        C₂.U p.2 ⊓ C₂.U q.2 ⊓ C₂.U s.2 :=
      le_inf (le_inf ((inf_le_left.trans inf_le_left).trans inf_le_right)
        ((inf_le_left.trans inf_le_right).trans inf_le_right)) (inf_le_right.trans inf_le_right)
    have hr1 := congrArg (res hle1) h1
    have hr2 := congrArg (res hle2) h2
    simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul, res_comp] at hr1 hr2 ⊢
    simp only [Matrix.of_apply, map_mul, res_comp]
    rw [← hr1, ← hr2, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    rw [← Equiv.sum_comp finProdFinEquiv]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Equiv.symm_apply_apply]
    ring

/-- Pullback of a matrix cocycle along ANY scheme morphism `f : Y ⟶ X`! -/
def pullback {Y : Scheme.{u}} (f : Y ⟶ X) (C : CocycleData X r) : CocycleData Y r where
  I := C.I
  U i := f ⁻¹ᵁ C.U i
  cover := by
    ext y
    constructor
    · intro _; trivial
    · intro _
      change y ∈ ⨆ i : C.I, f ⁻¹ᵁ C.U i
      rw [Opens.mem_iSup]
      have hx : f.base y ∈ ⨆ i, C.U i := by rw [C.cover]; trivial
      rw [Opens.mem_iSup] at hx
      exact hx
  g i j := (C.g i j).map ((f.app (C.U i ⊓ C.U j)).hom)
  g_diag i := by
    ext a b
    change (f.app (C.U i ⊓ C.U i)).hom ((C.g i i) a b) = (1 : Matrix (Fin r) (Fin r) _) a b
    rw [C.g_diag]
    by_cases hab : a = b
    · subst hab; rw [Matrix.one_apply_eq, map_one, Matrix.one_apply_eq]
    · rw [Matrix.one_apply_ne hab, map_zero, Matrix.one_apply_ne hab]
  g_cocycle i j k := by
    have h := congrArg (Matrix.map · (f.app (C.U i ⊓ C.U j ⊓ C.U k)).hom) (C.g_cocycle i j k)
    rw [Matrix.map_mul] at h
    ext a b
    have hval := congrFun (congrFun h a) b
    simp only [Matrix.mul_apply, Matrix.map_apply] at hval ⊢
    have hnat : ∀ {U V : X.Opens} (hVU : V ≤ U) (s : Γ(X, U)),
        res (show f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U from fun _ hx => hVU hx) ((f.app U).hom s) =
        (f.app V).hom (res hVU s) := by
      intro U V hVU s
      have hn := Scheme.Hom.naturality f (homOfLE hVU).op
      exact (congrArg (fun φ : Γ(X, U) ⟶ Γ(Y, f ⁻¹ᵁ V) => φ.hom s) hn).symm
    change ∑ c : Fin r,
      res (show f ⁻¹ᵁ C.U i ⊓ f ⁻¹ᵁ C.U j ⊓ f ⁻¹ᵁ C.U k ≤ f ⁻¹ᵁ C.U i ⊓ f ⁻¹ᵁ C.U j from inf_le_left)
        ((f.app (C.U i ⊓ C.U j)).hom (C.g i j a c)) *
      res (show f ⁻¹ᵁ C.U i ⊓ f ⁻¹ᵁ C.U j ⊓ f ⁻¹ᵁ C.U k ≤ f ⁻¹ᵁ C.U j ⊓ f ⁻¹ᵁ C.U k from
        le_inf (inf_le_left.trans inf_le_right) inf_le_right)
        ((f.app (C.U j ⊓ C.U k)).hom (C.g j k c b)) =
      res (show f ⁻¹ᵁ C.U i ⊓ f ⁻¹ᵁ C.U j ⊓ f ⁻¹ᵁ C.U k ≤ f ⁻¹ᵁ C.U i ⊓ f ⁻¹ᵁ C.U k from
        le_inf (inf_le_left.trans inf_le_left) inf_le_right)
        ((f.app (C.U i ⊓ C.U k)).hom (C.g i k a b))
    have h1 : ∀ c : Fin r,
        res (show f ⁻¹ᵁ C.U i ⊓ f ⁻¹ᵁ C.U j ⊓ f ⁻¹ᵁ C.U k ≤ f ⁻¹ᵁ C.U i ⊓ f ⁻¹ᵁ C.U j from inf_le_left)
          ((f.app (C.U i ⊓ C.U j)).hom (C.g i j a c)) =
        (f.app (C.U i ⊓ C.U j ⊓ C.U k)).hom (res (show C.U i ⊓ C.U j ⊓ C.U k ≤ C.U i ⊓ C.U j from inf_le_left) (C.g i j a c)) :=
      fun c => hnat (show C.U i ⊓ C.U j ⊓ C.U k ≤ C.U i ⊓ C.U j from inf_le_left) (C.g i j a c)
    have h2 : ∀ c : Fin r,
        res (show f ⁻¹ᵁ C.U i ⊓ f ⁻¹ᵁ C.U j ⊓ f ⁻¹ᵁ C.U k ≤ f ⁻¹ᵁ C.U j ⊓ f ⁻¹ᵁ C.U k from
          le_inf (inf_le_left.trans inf_le_right) inf_le_right)
          ((f.app (C.U j ⊓ C.U k)).hom (C.g j k c b)) =
        (f.app (C.U i ⊓ C.U j ⊓ C.U k)).hom
          (res (show C.U i ⊓ C.U j ⊓ C.U k ≤ C.U j ⊓ C.U k from le_inf (inf_le_left.trans inf_le_right) inf_le_right) (C.g j k c b)) :=
      fun c => hnat (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (C.g j k c b)
    have h3 :
        res (show f ⁻¹ᵁ C.U i ⊓ f ⁻¹ᵁ C.U j ⊓ f ⁻¹ᵁ C.U k ≤ f ⁻¹ᵁ C.U i ⊓ f ⁻¹ᵁ C.U k from
          le_inf (inf_le_left.trans inf_le_left) inf_le_right)
          ((f.app (C.U i ⊓ C.U k)).hom (C.g i k a b)) =
        (f.app (C.U i ⊓ C.U j ⊓ C.U k)).hom
          (res (show C.U i ⊓ C.U j ⊓ C.U k ≤ C.U i ⊓ C.U k from le_inf (inf_le_left.trans inf_le_left) inf_le_right) (C.g i k a b)) :=
      hnat (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (C.g i k a b)
    rw [h3]
    refine (Finset.sum_congr rfl fun c _ => congrArg₂ (· * ·) (h1 c) (h2 c)).trans hval

/-- Construct a global morphism `gluedVectorBundle C₁ ⟶ gluedVectorBundle C₂` between two
glued vector bundles sharing the same open cover `(I, U)` from chartwise matrices
`T i : Matrix (Fin r₂) (Fin r₁) Γ(X, U i)` intertwining the cocycles:
`res(T i) * g₁ i j = g₂ i j * res(T j)` on `U_i ⊓ U_j`. -/
def homMorSameCover {I : Type u} {U : I → X.Opens} {cover : ⨆ i, U i = ⊤}
    {r₁ r₂ : ℕ}
    {g₁ : (i j : I) → Matrix (Fin r₁) (Fin r₁) Γ(X, U i ⊓ U j)}
    {g₁d g₁c}
    {g₂ : (i j : I) → Matrix (Fin r₂) (Fin r₂) Γ(X, U i ⊓ U j)}
    {g₂d g₂c}
    (T : (i : I) → Matrix (Fin r₂) (Fin r₁) Γ(X, U i))
    (hT : ∀ i j : I,
      (T i).map (res (show U i ⊓ U j ≤ U i from inf_le_left)) * g₁ i j =
      g₂ i j * (T j).map (res (show U i ⊓ U j ≤ U j from inf_le_right))) :
    gluedVectorBundle ⟨I, U, cover, g₁, g₁d, g₁c⟩ ⟶
      gluedVectorBundle ⟨I, U, cover, g₂, g₂d, g₂c⟩ :=
  let C₁ : CocycleData X r₁ := ⟨I, U, cover, g₁, g₁d, g₁c⟩
  let C₂ : CocycleData X r₂ := ⟨I, U, cover, g₂, g₂d, g₂c⟩
  ⟨⟨fun W => ModuleCat.ofHom
    { toFun := fun s =>
        { sec := fun i a =>
            ∑ b : Fin r₁,
              res (show W.unop ⊓ U i ≤ U i from inf_le_right) (T i a b) * s.sec i b
          compat := fun i j a => by
            rw [map_sum]
            have hTij := hT i j
            have h1 : ∀ b : Fin r₁,
                res (show W.unop ⊓ U i ⊓ U j ≤ W.unop ⊓ U i from inf_le_left)
                  (res inf_le_right (T i a b) * s.sec i b) =
                ∑ c : Fin r₁,
                  (res (show W.unop ⊓ U i ⊓ U j ≤ U i from inf_le_left.trans inf_le_right) (T i a b) *
                    res (show W.unop ⊓ U i ⊓ U j ≤ U i ⊓ U j from le_inf (inf_le_left.trans inf_le_right) inf_le_right) (g₁ i j b c)) *
                  res (show W.unop ⊓ U i ⊓ U j ≤ W.unop ⊓ U j from le_inf (inf_le_left.trans inf_le_left) inf_le_right) (s.sec j c) := by
              intro b
              rw [map_mul, res_comp, s.compat i j b, Finset.mul_sum]
              exact Finset.sum_congr rfl fun c _ => by ring
            calc ∑ b : Fin r₁,
                  res inf_le_left (res inf_le_right (T i a b) * s.sec i b)
                = ∑ c : Fin r₁,
                    (∑ b : Fin r₁,
                      res (inf_le_left.trans inf_le_right) (T i a b) *
                      res (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (g₁ i j b c)) *
                    res (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (s.sec j c) := by
                      simp_rw [h1]
                      rw [Finset.sum_comm]
                      exact Finset.sum_congr rfl fun c _ => (Finset.sum_mul _ _ _).symm
              _ = ∑ c : Fin r₁,
                    (∑ d : Fin r₂,
                      res (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (g₂ i j a d) *
                      res inf_le_right (T j d c)) *
                    res (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (s.sec j c) := by
                      refine Finset.sum_congr rfl fun c _ => congrArg (· * _) ?_
                      have hv := congrArg (res (show W.unop ⊓ U i ⊓ U j ≤ U i ⊓ U j from
                        le_inf (inf_le_left.trans inf_le_right) inf_le_right))
                        (congrFun (congrFun hTij a) c)
                      simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul, res_comp] at hv
                      exact hv
              _ = ∑ d : Fin r₂,
                    res (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (g₂ i j a d) *
                    res (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
                      (∑ c : Fin r₁, res inf_le_right (T j d c) * s.sec j c) := by
                      simp only [Finset.sum_mul, mul_assoc]
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun d _ => ?_
                      rw [map_sum, Finset.mul_sum]
                      refine Finset.sum_congr rfl fun c _ => ?_
                      rw [map_mul, res_comp] }
      map_add' := fun s t => by
        apply Section.ext; funext i a
        change ∑ b, _ * (s.sec i b + t.sec i b) = (∑ b, _ * s.sec i b) + (∑ b, _ * t.sec i b)
        simp only [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c s => by
        apply Section.ext; funext i a
        change ∑ b, _ * (res _ c * s.sec i b) = res _ c * ∑ b, _ * s.sec i b
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring },
    fun {W V} f => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext; intro s
      apply Section.ext; funext i a
      change ∑ b, res _ (T i a b) * res _ (s.sec i b) = res _ (∑ b, res _ (T i a b) * s.sec i b)
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul, res_comp]⟩⟩

end CocycleData

/-! ### 4. Bounded Coherent Derived Category `D^b_{Coh}(X)` and Derived Pushforward / Pullback -/

/-- Standard `HasDerivedCategory` instance on `X.Modules`. -/
abbrev schemeHasDerivedCategory (X : Scheme.{u}) : HasDerivedCategory.{u + 1} X.Modules :=
  HasDerivedCategory.standard X.Modules

/-- Object predicate cutting out `D^b_{Coh}(X) ⊂ D(𝒪_X)`. -/
def isBoundedCoherent (X : Scheme.{u}) :
    letI := schemeHasDerivedCategory X
    ObjectProperty (DerivedCategory X.Modules) :=
  letI := schemeHasDerivedCategory X
  fun K =>
    (∀ i : ℤ, IsCoherent ((DerivedCategory.homologyFunctor X.Modules i).obj K)) ∧
    (∃ a b : ℤ, ∀ i : ℤ, i < a ∨ b < i →
      IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj K))

/-- The bounded derived category of coherent sheaves `D^b_{Coh}(X)` inside Mathlib's
`DerivedCategory X.Modules`. -/
abbrev BoundedCoherentDerived (X : Scheme.{u}) :=
  letI := schemeHasDerivedCategory X
  (isBoundedCoherent X).FullSubcategory

/-- A complex `K ∈ D^b_{Coh}(X)` is a **pure vector bundle** iff `H^i(K) = 0` for `i ≠ 0`
and `H^0(K)` is locally free of finite rank. -/
def IsPureVectorBundle (X : Scheme.{u}) (K : BoundedCoherentDerived X) : Prop :=
  letI := schemeHasDerivedCategory X
  (∀ i : ℤ, i ≠ 0 → IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj K.obj)) ∧
  IsLocallyFreeFiniteRank ((DerivedCategory.homologyFunctor X.Modules 0).obj K.obj)

/-- **Genuine Total Right Derived Pushforward `Rf_* : D^+(X.Modules) ⥤ D^+(Y.Modules)`**
for ANY morphism of schemes `f : X ⟶ Y`, constructed unconditionally from Mathlib's
`Functor.rightDerivedFunctorPlus` using `IsGrothendieckAbelian X.Modules` (`EnoughInjectives`). -/
def derivedPushforwardPlus {X Y : Scheme.{u}} (f : X ⟶ Y) :
    letI := schemeHasDerivedCategory X
    letI := schemeHasDerivedCategory Y
    DerivedCategory.Plus X.Modules ⥤ DerivedCategory.Plus Y.Modules :=
  letI := schemeHasDerivedCategory X
  letI := schemeHasDerivedCategory Y
  (Scheme.Modules.pushforward f).rightDerivedFunctorPlus

/-- **Genuine Derived Pullback `Lf^* : D(Y.Modules) ⥤ D(X.Modules)`** for any flat/exact
morphism `f : X ⟶ Y` (where `Scheme.Modules.pullback f` preserves finite limits),
constructed directly from Mathlib's `Functor.mapDerivedCategory`. -/
def exactDerivedPullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    [PreservesFiniteLimits (Scheme.Modules.pullback f)] :
    letI := schemeHasDerivedCategory X
    letI := schemeHasDerivedCategory Y
    DerivedCategory Y.Modules ⥤ DerivedCategory X.Modules :=
  letI := schemeHasDerivedCategory X
  letI := schemeHasDerivedCategory Y
  (Scheme.Modules.pullback f).mapDerivedCategory

/-! ### 5. Concrete Compiled Examples -/

/-- The structure sheaf `𝒪_X : X.Modules`. -/
abbrev structureSheaf (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

theorem structureSheaf_locallyFree (X : Scheme.{u}) :
    IsLocallyFreeOfRank (structureSheaf X) 1 := by
  intro x
  refine ⟨⊤, trivial, fun _ => (1 : Γ(X, ⊤)), fun V hVU => ?_⟩
  refine ⟨Module.Basis.singleton (Fin 1) Γ(X, V), fun i => ?_⟩
  fin_cases i
  have h1 : (Module.Basis.singleton (Fin 1) Γ(X, V)) 0 = (1 : Γ(X, V)) :=
    Module.Basis.singleton_apply (Fin 1) Γ(X, V) 0
  have h2 : (structureSheaf X).val.map (homOfLE hVU).op (1 : Γ(X, ⊤)) = (1 : Γ(X, V)) :=
    map_one (X.presheaf.map (homOfLE hVU).op).hom
  exact h1.trans h2.symm

theorem structureSheaf_locallyFiniteType (X : Scheme.{u}) :
    IsLocallyFiniteTypeOn (structureSheaf X) ⊤ := by
  intro x _
  refine ⟨⊤, trivial, le_rfl, 1, fun _ => (1 : Γ(X, ⊤)), fun W hWV t y => ?_⟩
  let t' : Γ(X, W) := t
  refine ⟨W, y.2, le_rfl, fun _ => t', ?_⟩
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have h1 : (structureSheaf X).val.map (homOfLE le_rfl).op t = t' := by
    change X.presheaf.map (𝟙 _) t' = t'; simp
  have h2 : (structureSheaf X).val.map (homOfLE (le_rfl.trans hWV)).op (1 : Γ(X, ⊤)) = (1 : Γ(X, W)) :=
    map_one (X.presheaf.map (homOfLE hWV).op).hom
  rw [h1, h2]
  exact (mul_one t').symm

lemma specQ_open_eq_top (U : (Spec (.of ℚ)).Opens) (x : Spec (.of ℚ)) (hx : x ∈ U) : U = ⊤ := by
  ext y
  have hxy : y = x := Subsingleton.elim y x
  simpa [hxy] using hx

theorem O_SpecQ_coherent : IsCoherent (structureSheaf (Spec (.of ℚ))) := by
  refine ⟨structureSheaf_locallyFiniteType (Spec (.of ℚ)), ?_⟩
  intro U m s x hx
  have hU : U = ⊤ := specQ_open_eq_top U x hx
  subst hU
  let R := Γ(Spec (.of ℚ), ⊤)
  let eR : R ≃+* ℚ := (Scheme.ΓSpecIso (.of ℚ)).commRingCatIsoToRingEquiv
  have : IsNoetherianRing R := isNoetherianRing_of_ringEquiv ℚ eR.symm
  let f : (Fin m → R) →ₗ[R]
      ((ModuleCat.restrictScalars (RingCat.Hom.hom ((Spec (.of ℚ)).ringCatSheaf.obj.map
        (homOfLE (le_rfl : (⊤ : (Spec (.of ℚ)).Opens) ≤ ⊤)).op))).obj
        ((structureSheaf (Spec (.of ℚ))).val.obj (Opposite.op ⊤))) :=
    { toFun := fun a => ∑ i : Fin m, a i • (structureSheaf (Spec (.of ℚ))).val.map (homOfLE le_rfl).op (s i)
      map_add' := fun a b => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a => by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian (LinearMap.ker f)
  let p := S.card
  let eS : Fin p ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let rels : Fin p → Fin m → R := fun j => (eS j).1
  refine ⟨⊤, trivial, le_rfl, p, rels, ?_, ?_⟩
  · intro j
    have hmem : rels j ∈ LinearMap.ker f := by rw [← hS]; exact Submodule.subset_span (eS j).2
    exact hmem
  · intro W _ a ha y
    have hW : W = ⊤ := specQ_open_eq_top W y.1 y.2
    subst hW
    have ha_ker : a ∈ LinearMap.ker f := ha
    rw [← hS, Submodule.mem_span_finset] at ha_ker
    obtain ⟨g, _, hg⟩ := ha_ker
    refine ⟨⊤, trivial, le_rfl, fun j => g (eS j).1, fun i => ?_⟩
    have hgi := congrFun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hgi
    have hsum : (∑ j : Fin p, g (eS j).1 * rels j i) = ∑ x ∈ S, g x * x i := by
      calc ∑ j : Fin p, g (eS j).1 * rels j i
          = ∑ x : S, g x.1 * x.1 i := Equiv.sum_comp eS (fun x : S => g x.1 * x.1 i)
        _ = ∑ x ∈ S, g x * x i := Finset.sum_coe_sort S (fun x => g x * x i)
    change a i = ∑ j : Fin p, g (eS j).1 * rels j i
    rw [hsum]
    exact hgi.symm

/-- Concrete compiled example: the glued rank-2 vector bundle on `Spec ℚ` from
`CocycleData.trivial` is locally free of rank 2! -/
theorem trivialBundle_SpecQ_rank2_locallyFree :
    IsLocallyFreeOfRank (CocycleData.gluedVectorBundle (CocycleData.trivial (Spec (.of ℚ)) 2)) 2 :=
  CocycleData.gluedVectorBundle_locallyFree (CocycleData.trivial (Spec (.of ℚ)) 2)

end KPOrth.Bundles

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.Bialgebra.Hom
public import Mathlib.RingTheory.Bialgebra.Convolution
public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Rat.Defs
public import KPOrth.Foundations.GluedVectorBundle

@[expose] public section

/-!
# Shared Algebraic-Geometry Foundation: Affine Group Schemes, Equivariant Modules `Coh_G(X)`,
# Algebraic Representations, Principal `G`-Bundles, Associated Vector Bundles `G ×^P W`,
# and Homogeneous Fibrations `𝒢 ×^G F ⟶ S`

General, pure-Mathlib `v4.37.1` foundation supporting equivariant vector bundles on
`OGr(k, V)` under `Spin(V)`, parabolic/Levi homogeneous bundles `𝒰^{(λ;μ)}`, and Corollary 1.3
relative `OGr`-fibrations, and homogeneous vector bundle functors
`Rep(P) → Vect(G/P)` on rational homogeneous varieties `G/P` such as `E₆/P₂`).

## Main definitions and proved theorems

1. **Affine group schemes over a base ring `k` (`AffineGroupScheme k`):**
   - Commutative `HopfAlgebra k H` with `scheme := Spec (.of H)`, `toBase`, `one`, `mulSpec`,
     convolution product `convMul`, convolution unit `convOne`, and contravariant homomorphisms
     `GroupSchemeHom G₁ G₂` (`BialgHom k G₂.H G₁.H`).
   - Concrete compiled example: `GmGroupScheme k` (`k[T, T⁻¹]` via `LaurentPolynomial.instHopfAlgebra`).
2. **Group-scheme actions & `G`-equivariant modules (`GroupActionData`, `EquivariantModule`):**
   - Genuine `Category (EquivariantModule A)`, `Preadditive (EquivariantModule A)`,
     `HasZeroObject (EquivariantModule A)`, faithful additive forgetful functor
     `EquivariantModule.forget : EquivariantModule A ⥤ A.X.Modules`,
     and equivariant coherence / local freeness predicates.
   - Concrete compiled example: `trivialEquivariantModule` on `Spec ℚ` with genuine `IsPullback` witnesses.
3. **Algebraic matrix representations (`AlgebraicRep G r`):**
   - Matrix comodules `mat : Matrix (Fin r) (Fin r) G.H` with `comul(M_{ab}) = ∑_c M_{ac} ⊗ M_{cb}`
     and `counit(M_{ab}) = δ_{ab}`.
   - **Proved** `eval_convOne` and `eval_convMul` (evaluation on `R`-points is a group homomorphism
     into `GL_r(R)`!).
   - Functorial operations: `trivial`, `restrict` along `P ⟶ G`, `tensor` (Kronecker product),
     `det` (1-dim determinant character).
   - Concrete compiled example: `GmWeightChar k n` (`t ↦ t^n` for `n : ℤ`).
4. **Principal `G`-bundles (`PrincipalBundle G S toBase`) & Associated Vector Bundles (`assocVectorBundle`):**
   - Zariski-locally trivial principal `G`-bundles over a `k`-scheme `S`.
   - **Proved** `assocCocycle 𝒫 W : CocycleData S r` and **`assocVectorBundle 𝒫 W : S.Modules`**
     with **proved `assocVectorBundle_locallyFree`** (`IsLocallyFreeOfRank (assocVectorBundle 𝒫 W) r`).
   - `PrincipalBundle.pullback` along any `k`-scheme morphism `f : T ⟶ S`.
   - **`HomogeneousQuotient P G`** (`G/P` with its principal `P`-bundle `G ⟶ G/P` and `G`-action)
     and **`homogeneousVectorBundle Q W : Q.X.Modules`** (`G ×^P W`), proved locally free of rank `r`!
   - **`AssociatedFibrationData`**: Zariski-locally trivial homogeneous fibration `𝒢 ×^G F ⟶ S`
     glued via Mathlib's `Scheme.GlueData`, yielding a genuine scheme `totalSpace` and projection `proj`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TensorProduct Coalgebra Bialgebra HopfAlgebra
open scoped ZeroObject

namespace KPOrth.GroupScheme

universe u

/-! ### 1. Affine Group Schemes & Convolution Multiplication -/

/-- An affine group scheme `G = Spec H` over a commutative ring `k`, given by a commutative
Hopf algebra `H` over `k`. -/
structure AffineGroupScheme (k : Type u) [CommRing k] where
  H : Type u
  [commRing : CommRing H]
  [hopf : HopfAlgebra k H]

attribute [instance] AffineGroupScheme.commRing AffineGroupScheme.hopf

namespace AffineGroupScheme

variable {k : Type u} [CommRing k]

/-- The underlying scheme `Spec H`. -/
def scheme (G : AffineGroupScheme k) : Scheme.{u} :=
  Spec (.of G.H)

/-- Structure morphism `G ⟶ Spec k`. -/
def toBase (G : AffineGroupScheme k) : G.scheme ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k G.H))

/-- Identity section `e : Spec k ⟶ G` induced by the counit `ε : H →ₐ[k] k`. -/
def one (G : AffineGroupScheme k) : Spec (.of k) ⟶ G.scheme :=
  Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom k G.H).toRingHom)

/-- Multiplication morphism `Spec (H ⊗_k H) ⟶ G` induced by comultiplication `Δ : H →ₐ[k] H ⊗_k H`. -/
def mulSpec (G : AffineGroupScheme k) :
    Spec (.of (TensorProduct k G.H G.H)) ⟶ G.scheme :=
  Spec.map (CommRingCat.ofHom (Bialgebra.comulAlgHom k G.H).toRingHom)

/-- Convolution unit in `Hom_{k-Alg}(H, R)` (`G(R)`): the counit composed with `k → R`. -/
def convOne (G : AffineGroupScheme k) (R : Type u) [CommRing R] [Algebra k R] :
    G.H →ₐ[k] R :=
  (Algebra.ofId k R).comp (Bialgebra.counitAlgHom k G.H)

/-- Convolution product of two `R`-points `f, g : G.H →ₐ[k] R` (`f * g = μ_R ∘ (f ⊗ g) ∘ Δ`). -/
def convMul (G : AffineGroupScheme k) {R : Type u} [CommRing R] [Algebra k R]
    (f g : G.H →ₐ[k] R) : G.H →ₐ[k] R :=
  (Algebra.TensorProduct.lmul' k (S := R)).comp
    ((Algebra.TensorProduct.map f g).comp (Bialgebra.comulAlgHom k G.H))

@[simp]
lemma convOne_apply (G : AffineGroupScheme k) {R : Type u} [CommRing R] [Algebra k R] (x : G.H) :
    G.convOne R x = algebraMap k R (Coalgebra.counit (R := k) x) := rfl

lemma convMul_apply (G : AffineGroupScheme k) {R : Type u} [CommRing R] [Algebra k R]
    (f g : G.H →ₐ[k] R) (x : G.H) :
    G.convMul f g x =
      Algebra.TensorProduct.lmul' k (S := R)
        (Algebra.TensorProduct.map f g (Coalgebra.comul (R := k) x)) := rfl

/-- Postcomposition with any `k`-algebra map preserves `convOne`. -/
lemma comp_convOne (G : AffineGroupScheme k) {R S : Type u}
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (φ : R →ₐ[k] S) :
    φ.comp (G.convOne R) = G.convOne S := by
  ext x
  simp [convOne_apply]

/-- Postcomposition with any `k`-algebra map preserves `convMul`. -/
lemma comp_convMul (G : AffineGroupScheme k) {R S : Type u}
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) (f g : G.H →ₐ[k] R) :
    φ.comp (G.convMul f g) = G.convMul (φ.comp f) (φ.comp g) := by
  ext x
  change φ (Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map f g (Coalgebra.comul (R := k) x))) =
    Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map (φ.comp f) (φ.comp g) (Coalgebra.comul (R := k) x))
  generalize Coalgebra.comul (R := k) x = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add t₁ t₂ h₁ h₂ => simp [map_add, h₁, h₂]

end AffineGroupScheme

/-- A morphism of affine group schemes `G₁ ⟶ G₂` over `k`, represented contravariantly by a
`k`-bialgebra homomorphism `f* : 𝒪(G₂) →ₐc[k] 𝒪(G₁)` (automatically preserving antipode on
Hopf algebras). -/
structure GroupSchemeHom {k : Type u} [CommRing k] (G₁ G₂ : AffineGroupScheme k) where
  comap : BialgHom k G₂.H G₁.H

namespace GroupSchemeHom

variable {k : Type u} [CommRing k]

/-- The induced scheme morphism `G₁.scheme ⟶ G₂.scheme`. -/
def toSchemeHom {G₁ G₂ : AffineGroupScheme k} (φ : GroupSchemeHom G₁ G₂) :
    G₁.scheme ⟶ G₂.scheme :=
  Spec.map (CommRingCat.ofHom φ.comap.toAlgHom.toRingHom)

/-- Identity group scheme morphism. -/
def id (G : AffineGroupScheme k) : GroupSchemeHom G G where
  comap := BialgHom.id k G.H

/-- Composition of group scheme morphisms. -/
def comp {G₁ G₂ G₃ : AffineGroupScheme k}
    (φ : GroupSchemeHom G₁ G₂) (ψ : GroupSchemeHom G₂ G₃) : GroupSchemeHom G₁ G₃ where
  comap := φ.comap.comp ψ.comap

end GroupSchemeHom

/-- **Concrete compiled example:** the multiplicative group scheme `𝔾ₘ = Spec k[T, T⁻¹]`
over any commutative ring `k`, using Mathlib's `LaurentPolynomial.instHopfAlgebra`. -/
def GmGroupScheme (k : Type u) [CommRing k] : AffineGroupScheme k where
  H := LaurentPolynomial k
  commRing := inferInstance
  hopf := inferInstance

/-! ### 2. Group-Scheme Actions & Genuine Category of `G`-Equivariant Modules `Coh_G(X)` -/

/-- A `G`-action on `X` over a base scheme `S`, with explicit `IsPullback` witnesses certifying
that `GX ≅ G ×_S X` and `GGX ≅ G ×_S (G ×_S X)` (Stacks Project Tag 03LF). -/
structure GroupActionData (S : Scheme.{u}) where
  G : Scheme.{u}
  X : Scheme.{u}
  G_to_S : G ⟶ S
  X_to_S : X ⟶ S
  GX : Scheme.{u}
  pr₁ : GX ⟶ G
  pr₂ : GX ⟶ X
  GX_isPullback : IsPullback pr₁ pr₂ G_to_S X_to_S
  GGX : Scheme.{u}
  p₁ : GGX ⟶ G
  pr₂₃ : GGX ⟶ GX
  GGX_isPullback : IsPullback p₁ pr₂₃ G_to_S (pr₁ ≫ G_to_S)
  act : GX ⟶ X
  m_act : GGX ⟶ GX
  act₂ : GGX ⟶ GX
  e_X : X ⟶ GX
  h_assoc : m_act ≫ act = act₂ ≫ act
  h_mid : act₂ ≫ pr₂ = pr₂₃ ≫ act
  h_proj : m_act ≫ pr₂ = pr₂₃ ≫ pr₂
  h_unit_act : e_X ≫ act = 𝟙 X
  h_unit_pr₂ : e_X ≫ pr₂ = 𝟙 X

/-- A `G`-equivariant `𝒪_X`-module on `X` (Stacks Project Tag 03LF). -/
structure EquivariantModule {S : Scheme.{u}} (A : GroupActionData S) where
  module : A.X.Modules
  iso : (Scheme.Modules.pullback A.act).obj module ≅ (Scheme.Modules.pullback A.pr₂).obj module
  cocycle :
    (Scheme.Modules.pullbackComp A.m_act A.act).hom.app module ≫
      (Scheme.Modules.pullbackCongr A.h_assoc).hom.app module ≫
      (Scheme.Modules.pullbackComp A.act₂ A.act).inv.app module ≫
      (Scheme.Modules.pullback A.act₂).map iso.hom ≫
      (Scheme.Modules.pullbackComp A.act₂ A.pr₂).hom.app module ≫
      (Scheme.Modules.pullbackCongr A.h_mid).hom.app module ≫
      (Scheme.Modules.pullbackComp A.pr₂₃ A.act).inv.app module ≫
      (Scheme.Modules.pullback A.pr₂₃).map iso.hom ≫
      (Scheme.Modules.pullbackComp A.pr₂₃ A.pr₂).hom.app module ≫
      (Scheme.Modules.pullbackCongr A.h_proj.symm).hom.app module ≫
      (Scheme.Modules.pullbackComp A.m_act A.pr₂).inv.app module =
    (Scheme.Modules.pullback A.m_act).map iso.hom
  unit_law :
    (Scheme.Modules.pullbackComp A.e_X A.act).hom.app module ≫
      (Scheme.Modules.pullbackCongr A.h_unit_act).hom.app module ≫
      (Scheme.Modules.pullbackId A.X).hom.app module =
    (Scheme.Modules.pullback A.e_X).map iso.hom ≫
      (Scheme.Modules.pullbackComp A.e_X A.pr₂).hom.app module ≫
      (Scheme.Modules.pullbackCongr A.h_unit_pr₂).hom.app module ≫
      (Scheme.Modules.pullbackId A.X).hom.app module

/-- Morphisms of `G`-equivariant `𝒪_X`-modules. -/
@[ext]
structure EquivariantHom {S : Scheme.{u}} {A : GroupActionData S}
    (M N : EquivariantModule A) where
  hom : M.module ⟶ N.module
  comm : (Scheme.Modules.pullback A.act).map hom ≫ N.iso.hom =
    M.iso.hom ≫ (Scheme.Modules.pullback A.pr₂).map hom

namespace EquivariantModule

variable {S : Scheme.{u}} {A : GroupActionData S}

/-- Genuine `Category` instance on `EquivariantModule A`. -/
instance : Category (EquivariantModule A) where
  Hom M N := EquivariantHom M N
  id M :=
    { hom := 𝟙 M.module
      comm := by simp }
  comp f g :=
    { hom := f.hom ≫ g.hom
      comm := by
        rw [Functor.map_comp, Category.assoc, g.comm, ← Category.assoc, f.comm,
          Category.assoc, ← Functor.map_comp] }
  id_comp f := by ext; simp
  comp_id f := by ext; simp
  assoc f g h := by ext; simp

@[simp] lemma id_hom (M : EquivariantModule A) : (𝟙 M : M ⟶ M).hom = 𝟙 M.module := rfl
@[simp] lemma comp_hom {M N P : EquivariantModule A} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

instance (M N : EquivariantModule A) : Zero (M ⟶ N) where
  zero :=
    { hom := 0
      comm := by simp }

instance (M N : EquivariantModule A) : Add (M ⟶ N) where
  add f g :=
    { hom := f.hom + g.hom
      comm := by
        rw [Functor.map_add, Preadditive.add_comp, f.comm, g.comm,
          ← Preadditive.comp_add, ← Functor.map_add] }

instance (M N : EquivariantModule A) : Neg (M ⟶ N) where
  neg f :=
    { hom := -f.hom
      comm := by
        rw [Functor.map_neg, Preadditive.neg_comp, f.comm,
          ← Preadditive.comp_neg, ← Functor.map_neg] }

instance (M N : EquivariantModule A) : AddCommGroup (M ⟶ N) where
  add := (· + ·)
  zero := 0
  neg := (- ·)
  add_assoc _ _ _ := EquivariantHom.ext (add_assoc _ _ _)
  zero_add _ := EquivariantHom.ext (zero_add _)
  add_zero _ := EquivariantHom.ext (add_zero _)
  neg_add_cancel _ := EquivariantHom.ext (neg_add_cancel _)
  add_comm _ _ := EquivariantHom.ext (add_comm _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Genuine `Preadditive` structure on `EquivariantModule A`. -/
instance : Preadditive (EquivariantModule A) where
  add_comp _ _ _ _ _ _ := EquivariantHom.ext (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := EquivariantHom.ext (Preadditive.comp_add _ _ _ _ _ _)

/-- The zero `G`-equivariant module. -/
def zeroObj (A : GroupActionData S) : EquivariantModule A where
  module := (0 : A.X.Modules)
  iso :=
    (Functor.mapZeroObject (Scheme.Modules.pullback A.act)).trans
      (Functor.mapZeroObject (Scheme.Modules.pullback A.pr₂)).symm
  cocycle := by
    apply Limits.IsZero.eq_of_src
    exact Functor.map_isZero (Scheme.Modules.pullback A.m_act)
      (Functor.map_isZero (Scheme.Modules.pullback A.act) (isZero_zero A.X.Modules))
  unit_law := by
    apply Limits.IsZero.eq_of_src
    exact Functor.map_isZero (Scheme.Modules.pullback A.e_X)
      (Functor.map_isZero (Scheme.Modules.pullback A.act) (isZero_zero A.X.Modules))

instance : HasZeroObject (EquivariantModule A) :=
  ⟨⟨zeroObj A, (Limits.IsZero.iff_id_eq_zero (zeroObj A)).mpr
    (EquivariantHom.ext (Limits.IsZero.eq_of_src (isZero_zero A.X.Modules) _ _))⟩⟩

/-- Faithful additive forgetful functor `EquivariantModule A ⥤ A.X.Modules`. -/
def forget (A : GroupActionData S) : EquivariantModule A ⥤ A.X.Modules where
  obj M := M.module
  map f := f.hom

instance (A : GroupActionData S) : (forget A).Faithful where
  map_injective h := EquivariantHom.ext h

instance (A : GroupActionData S) : (forget A).Additive where
  map_add := rfl

/-- A `G`-equivariant coherent sheaf (`Coh_G(X)`). -/
def IsCoherent (M : EquivariantModule A) : Prop :=
  KPOrth.Bundles.IsCoherent M.module

/-- A `G`-equivariant vector bundle of rank `r` (`Vect^G_r(X)`). -/
def IsLocallyFreeOfRank (M : EquivariantModule A) (r : ℕ) : Prop :=
  KPOrth.Bundles.IsLocallyFreeOfRank M.module r

end EquivariantModule

/-- Trivial action of the trivial group `Spec ℚ` on `Spec ℚ` (with genuine `IsPullback` proofs). -/
def trivialActionSpecQ : GroupActionData (Spec (.of ℚ)) where
  G := Spec (.of ℚ)
  X := Spec (.of ℚ)
  G_to_S := 𝟙 _
  X_to_S := 𝟙 _
  GX := Spec (.of ℚ)
  pr₁ := 𝟙 _
  pr₂ := 𝟙 _
  GX_isPullback := IsPullback.of_id_fst
  GGX := Spec (.of ℚ)
  p₁ := 𝟙 _
  pr₂₃ := 𝟙 _
  GGX_isPullback := IsPullback.of_id_fst
  act := 𝟙 _
  m_act := 𝟙 _
  act₂ := 𝟙 _
  e_X := 𝟙 _
  h_assoc := rfl
  h_mid := rfl
  h_proj := rfl
  h_unit_act := rfl
  h_unit_pr₂ := rfl

/-- Concrete compiled example: `𝒪_{Spec ℚ}` equipped with the trivial equivariant structure. -/
def trivialEquivariantModule : EquivariantModule trivialActionSpecQ where
  module := KPOrth.Bundles.structureSheaf (Spec (.of ℚ))
  iso := Iso.refl _
  cocycle := by
    let F := KPOrth.Bundles.structureSheaf (Spec (.of ℚ))
    change (Scheme.Modules.pullbackComp (𝟙 _) (𝟙 _)).hom.app F ≫
      (Scheme.Modules.pullbackCongr rfl).hom.app F ≫
      (Scheme.Modules.pullbackComp (𝟙 _) (𝟙 _)).inv.app F ≫
      (Scheme.Modules.pullback (𝟙 _)).map (𝟙 _) ≫
      (Scheme.Modules.pullbackComp (𝟙 _) (𝟙 _)).hom.app F ≫
      (Scheme.Modules.pullbackCongr rfl).hom.app F ≫
      (Scheme.Modules.pullbackComp (𝟙 _) (𝟙 _)).inv.app F ≫
      (Scheme.Modules.pullback (𝟙 _)).map (𝟙 _) ≫
      (Scheme.Modules.pullbackComp (𝟙 _) (𝟙 _)).hom.app F ≫
      (Scheme.Modules.pullbackCongr rfl).hom.app F ≫
      (Scheme.Modules.pullbackComp (𝟙 _) (𝟙 _)).inv.app F =
      (Scheme.Modules.pullback (𝟙 _)).map (𝟙 _)
    simp [Scheme.Modules.pullbackCongr]
  unit_law := by
    let F := KPOrth.Bundles.structureSheaf (Spec (.of ℚ))
    change (Scheme.Modules.pullbackComp (𝟙 _) (𝟙 _)).hom.app F ≫
      (Scheme.Modules.pullbackCongr (Category.id_comp _)).hom.app F ≫
      (Scheme.Modules.pullbackId _).hom.app F =
      (Scheme.Modules.pullback (𝟙 _)).map (𝟙 _) ≫
      (Scheme.Modules.pullbackComp (𝟙 _) (𝟙 _)).hom.app F ≫
      (Scheme.Modules.pullbackCongr (Category.id_comp _)).hom.app F ≫
      (Scheme.Modules.pullbackId _).hom.app F
    simp

/-! ### 3. Algebraic Representations (`AlgebraicRep G r`) & Functorial Operations -/

/-- A rank-`r` algebraic (matrix comodule) representation of an affine group scheme
`G = Spec H` over `k`: an `r × r` matrix `mat` over `H` satisfying the comodule identities
`Δ(mat_{ab}) = ∑_c mat_{ac} ⊗ mat_{cb}` and `ε(mat_{ab}) = δ_{ab}`. -/
structure AlgebraicRep {k : Type u} [CommRing k] (G : AffineGroupScheme k) (r : ℕ) where
  mat : Matrix (Fin r) (Fin r) G.H
  comul_mat : ∀ a b : Fin r,
    Coalgebra.comul (R := k) (mat a b) = ∑ c : Fin r, mat a c ⊗ₜ[k] mat c b
  counit_mat : ∀ a b : Fin r,
    Coalgebra.counit (R := k) (mat a b) = (1 : Matrix (Fin r) (Fin r) k) a b

namespace AlgebraicRep

variable {k : Type u} [CommRing k]

/-- Evaluate a matrix representation `W` at an `R`-point `g : G.H →ₐ[k] R`,
yielding a matrix in `Matrix (Fin r) (Fin r) R`. -/
def eval {G : AffineGroupScheme k} {r : ℕ} (W : AlgebraicRep G r)
    {R : Type u} [CommRing R] [Algebra k R] (g : G.H →ₐ[k] R) :
    Matrix (Fin r) (Fin r) R :=
  W.mat.map g

/-- **Proved identity law:** evaluating `W` at the identity point `convOne` gives `1`. -/
theorem eval_convOne {G : AffineGroupScheme k} {r : ℕ} (W : AlgebraicRep G r)
    (R : Type u) [CommRing R] [Algebra k R] :
    W.eval (G.convOne R) = 1 := by
  ext a b
  simp only [eval, Matrix.map_apply, AffineGroupScheme.convOne_apply, W.counit_mat]
  by_cases hab : a = b
  · subst hab; simp [Matrix.one_apply]
  · simp [Matrix.one_apply, hab]

/-- **Proved multiplicativity:** evaluating `W` at the convolution product `f * g`
equals the matrix product `W.eval f * W.eval g`! -/
theorem eval_convMul {G : AffineGroupScheme k} {r : ℕ} (W : AlgebraicRep G r)
    {R : Type u} [CommRing R] [Algebra k R] (f g : G.H →ₐ[k] R) :
    W.eval (G.convMul f g) = W.eval f * W.eval g := by
  ext a b
  simp only [eval, Matrix.map_apply, Matrix.mul_apply, AffineGroupScheme.convMul_apply,
    W.comul_mat, map_sum, Algebra.TensorProduct.map_tmul]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp

/-- Evaluation commutes with any `k`-algebra homomorphism `φ : R →ₐ[k] S`. -/
lemma eval_comp {G : AffineGroupScheme k} {r : ℕ} (W : AlgebraicRep G r)
    {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) (g : G.H →ₐ[k] R) :
    W.eval (φ.comp g) = (W.eval g).map φ := rfl

/-- The trivial `r`-dimensional representation of `G`. -/
def trivial (G : AffineGroupScheme k) (r : ℕ) : AlgebraicRep G r where
  mat := 1
  comul_mat a b := by
    by_cases hab : a = b
    · subst hab
      rw [Matrix.one_apply_eq, Bialgebra.comul_one]
      symm
      rw [Finset.sum_eq_single a]
      · simp [Matrix.one_apply, Algebra.TensorProduct.one_def]
      · intro c _ hca; simp [Matrix.one_apply, hca.symm]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · rw [Matrix.one_apply_ne hab, map_zero]
      symm
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hac : a = c
      · subst hac; simp [Matrix.one_apply, hab]
      · simp [Matrix.one_apply, hac]
  counit_mat a b := by
    by_cases hab : a = b
    · subst hab; simp [Matrix.one_apply]
    · simp [Matrix.one_apply, hab]

/-- Restriction of an algebraic representation of `G` along a group-scheme homomorphism `P ⟶ G`. -/
def restrict {P G : AffineGroupScheme k} {r : ℕ}
    (φ : GroupSchemeHom P G) (W : AlgebraicRep G r) : AlgebraicRep P r where
  mat := W.mat.map φ.comap
  comul_mat a b := by
    change Coalgebra.comul (R := k) (φ.comap (W.mat a b)) =
      ∑ c : Fin r, φ.comap (W.mat a c) ⊗ₜ[k] φ.comap (W.mat c b)
    have h := congrArg (fun f : G.H →ₗ[k] P.H ⊗[k] P.H => f (W.mat a b)) φ.comap.map_comp_comul
    simp only [LinearMap.comp_apply, W.comul_mat, map_sum, TensorProduct.map_tmul] at h
    exact h.symm
  counit_mat a b := by
    change Coalgebra.counit (R := k) (φ.comap (W.mat a b)) = (1 : Matrix (Fin r) (Fin r) k) a b
    have h := congrArg (fun f : G.H →ₗ[k] k => f (W.mat a b)) φ.comap.counit_comp
    simp only [LinearMap.comp_apply, W.counit_mat] at h
    exact h

/-- Tensor product (Kronecker product) of two algebraic representations `W₁ ⊗ W₂`. -/
def tensor {G : AffineGroupScheme k} {r₁ r₂ : ℕ}
    (W₁ : AlgebraicRep G r₁) (W₂ : AlgebraicRep G r₂) : AlgebraicRep G (r₁ * r₂) where
  mat := Matrix.of fun a b =>
    let a' := finProdFinEquiv.symm a
    let b' := finProdFinEquiv.symm b
    W₁.mat a'.1 b'.1 * W₂.mat a'.2 b'.2
  comul_mat a b := by
    set a' := finProdFinEquiv.symm a
    set b' := finProdFinEquiv.symm b
    change Coalgebra.comul (R := k) (W₁.mat a'.1 b'.1 * W₂.mat a'.2 b'.2) = _
    rw [Bialgebra.comul_mul, W₁.comul_mat a'.1 b'.1, W₂.comul_mat a'.2 b'.2]
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← Equiv.sum_comp finProdFinEquiv]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Matrix.of_apply, Equiv.symm_apply_apply, Algebra.TensorProduct.tmul_mul_tmul]
    rfl
  counit_mat a b := by
    set a' := finProdFinEquiv.symm a
    set b' := finProdFinEquiv.symm b
    change Coalgebra.counit (R := k) (W₁.mat a'.1 b'.1 * W₂.mat a'.2 b'.2) = _
    rw [Bialgebra.counit_mul, W₁.counit_mat, W₂.counit_mat]
    by_cases hab : a = b
    · subst hab
      have h1 : (1 : Matrix (Fin r₁) (Fin r₁) k) a'.1 a'.1 = 1 := Matrix.one_apply_eq _
      have h2 : (1 : Matrix (Fin r₂) (Fin r₂) k) a'.2 a'.2 = 1 := Matrix.one_apply_eq _
      rw [show b' = a' from rfl, h1, h2, mul_one, Matrix.one_apply_eq]
    · have hne : a' ≠ b' := fun h => hab (finProdFinEquiv.symm.injective h)
      have hne' : a'.1 ≠ b'.1 ∨ a'.2 ≠ b'.2 := by
        by_contra h
        exact hne (Prod.ext (by_contra fun h1 => h (Or.inl h1)) (by_contra fun h2 => h (Or.inr h2)))
      rcases hne' with h1 | h2
      · rw [Matrix.one_apply_ne h1, zero_mul, Matrix.one_apply_ne hab]
      · rw [Matrix.one_apply_ne h2, mul_zero, Matrix.one_apply_ne hab]

/-- 1-dimensional determinant representation `det(W)` of `W : AlgebraicRep G r`. -/
def det {G : AffineGroupScheme k} {r : ℕ} (W : AlgebraicRep G r) : AlgebraicRep G 1 where
  mat := Matrix.of fun _ _ => W.mat.det
  comul_mat a b := by
    fin_cases a; fin_cases b
    simp only [Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hdet : Coalgebra.comul (R := k) W.mat.det =
        (W.mat.map (Bialgebra.comulAlgHom k G.H).toRingHom).det :=
      RingHom.map_det (Bialgebra.comulAlgHom k G.H).toRingHom W.mat
    rw [hdet]
    have hmat : W.mat.map (Bialgebra.comulAlgHom k G.H).toRingHom =
        W.mat.map (Algebra.TensorProduct.includeLeft : G.H →ₐ[k] G.H ⊗[k] G.H).toRingHom *
        W.mat.map (Algebra.TensorProduct.includeRight : G.H →ₐ[k] G.H ⊗[k] G.H).toRingHom := by
      ext i j
      simp only [Matrix.map_apply, Matrix.mul_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      exact W.comul_mat i j
    have hL : (W.mat.map (Algebra.TensorProduct.includeLeft : G.H →ₐ[k] G.H ⊗[k] G.H).toRingHom).det =
        (Algebra.TensorProduct.includeLeft : G.H →ₐ[k] G.H ⊗[k] G.H) W.mat.det :=
      (RingHom.map_det _ _).symm
    have hR : (W.mat.map (Algebra.TensorProduct.includeRight : G.H →ₐ[k] G.H ⊗[k] G.H).toRingHom).det =
        (Algebra.TensorProduct.includeRight : G.H →ₐ[k] G.H ⊗[k] G.H) W.mat.det :=
      (RingHom.map_det _ _).symm
    rw [hmat, Matrix.det_mul, hL, hR]
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  counit_mat a b := by
    fin_cases a; fin_cases b
    simp only [Matrix.of_apply]
    have hdet : Coalgebra.counit (R := k) W.mat.det =
        (W.mat.map (Bialgebra.counitAlgHom k G.H).toRingHom).det :=
      RingHom.map_det (Bialgebra.counitAlgHom k G.H).toRingHom W.mat
    rw [hdet]
    have h1 : W.mat.map (Bialgebra.counitAlgHom k G.H).toRingHom = 1 := by
      ext i j
      exact W.counit_mat i j
    rw [h1, Matrix.det_one]
    rfl

/-- **Concrete compiled example:** the 1-dimensional weight-`n` character `χ_n : 𝔾ₘ → GL₁`
(`t ↦ t^n`) for any `n : ℤ` over any commutative ring `k`. -/
def GmWeightChar (k : Type u) [CommRing k] (n : ℤ) : AlgebraicRep (GmGroupScheme k) 1 where
  mat := Matrix.of fun _ _ => LaurentPolynomial.T n
  comul_mat a b := by
    fin_cases a; fin_cases b
    simp only [Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    change Coalgebra.comul (R := k) (AddMonoidAlgebra.single n (1 : k)) =
      AddMonoidAlgebra.single n (1 : k) ⊗ₜ[k] AddMonoidAlgebra.single n (1 : k)
    simp [AddMonoidAlgebra.comul_single]
  counit_mat a b := by
    fin_cases a; fin_cases b
    change Coalgebra.counit (R := k) (AddMonoidAlgebra.single n (1 : k)) = 1
    simp [AddMonoidAlgebra.counit_single]

end AlgebraicRep

/-! ### 4. Principal `G`-Bundles & Associated Vector Bundles `G ×^P W` -/

/-- Canonical `k`-algebra structure on `Γ(S, U)` for a `k`-scheme `toBase : S ⟶ Spec k`. -/
def sectionAlgebra {k : Type u} [CommRing k] {S : Scheme.{u}}
    (toBase : S ⟶ Spec (.of k)) (U : S.Opens) : Algebra k Γ(S, U) :=
  ((S.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.comp
    ((toBase.app ⊤).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)).toAlgebra

/-- Restriction `Γ(S, U) →ₐ[k] Γ(S, V)` as a `k`-algebra homomorphism for `V ≤ U`. -/
def resAlgHom {k : Type u} [CommRing k] {S : Scheme.{u}}
    (toBase : S ⟶ Spec (.of k)) {U V : S.Opens} (h : V ≤ U) :
    @AlgHom k Γ(S, U) Γ(S, V) _ _ _ (sectionAlgebra toBase U) (sectionAlgebra toBase V) :=
  letI := sectionAlgebra toBase U
  letI := sectionAlgebra toBase V
  { toRingHom := KPOrth.Bundles.res h
    commutes' := fun r => by
      change KPOrth.Bundles.res h (KPOrth.Bundles.res (le_top : U ≤ ⊤) _) =
        KPOrth.Bundles.res (le_top : V ≤ ⊤) _
      rw [KPOrth.Bundles.res_comp] }

/-- Pullback of sections `Γ(S, U) →ₐ[k] Γ(T, f⁻¹ U)` as a `k`-algebra hom for a `k`-scheme
morphism `f : T ⟶ S` (`hf : f ≫ toBaseS = toBaseT`). -/
def pullbackAlgHom {k : Type u} [CommRing k] {S T : Scheme.{u}}
    {toBaseS : S ⟶ Spec (.of k)} {toBaseT : T ⟶ Spec (.of k)}
    (f : T ⟶ S) (hf : f ≫ toBaseS = toBaseT) (U : S.Opens) :
    @AlgHom k Γ(S, U) Γ(T, f ⁻¹ᵁ U) _ _ _
      (sectionAlgebra toBaseS U) (sectionAlgebra toBaseT (f ⁻¹ᵁ U)) :=
  letI := sectionAlgebra toBaseS U
  letI := sectionAlgebra toBaseT (f ⁻¹ᵁ U)
  { toRingHom := (f.app U).hom
    commutes' := fun r => by
      change (f.app U).hom (KPOrth.Bundles.res (le_top : U ≤ ⊤)
        ((toBaseS.appTop).hom ((Scheme.ΓSpecIso (.of k)).inv.hom r))) =
        KPOrth.Bundles.res (le_top : f ⁻¹ᵁ U ≤ ⊤)
        ((toBaseT.appTop).hom ((Scheme.ΓSpecIso (.of k)).inv.hom r))
      have hnat := Scheme.Hom.naturality f (homOfLE (le_top : U ≤ ⊤)).op
      have h1 : (f.app U).hom (KPOrth.Bundles.res (le_top : U ≤ ⊤)
          ((toBaseS.appTop).hom ((Scheme.ΓSpecIso (.of k)).inv.hom r))) =
          KPOrth.Bundles.res (le_top : f ⁻¹ᵁ U ≤ ⊤)
            ((f.appTop).hom ((toBaseS.appTop).hom ((Scheme.ΓSpecIso (.of k)).inv.hom r))) :=
        congrArg (fun φ : Γ(S, ⊤) ⟶ Γ(T, f ⁻¹ᵁ U) => φ.hom _) hnat
      rw [h1]
      have h2 : (f.appTop).hom ((toBaseS.appTop).hom ((Scheme.ΓSpecIso (.of k)).inv.hom r)) =
          (toBaseT.appTop).hom ((Scheme.ΓSpecIso (.of k)).inv.hom r) := by
        have hEq := congrArg (fun g : T ⟶ Spec (.of k) =>
          (g.appTop).hom ((Scheme.ΓSpecIso (.of k)).inv.hom r)) hf
        exact hEq
      rw [h2] }

/-- A Zariski-locally trivial **principal `G`-bundle (torsor)** over a `k`-scheme `S`:
an open cover `{U_i}` of `S` and `G`-valued transition cocycles
`g i j : G.H →ₐ[k] Γ(S, U_i ⊓ U_j)` satisfying `g i i = 1` and the convolution cocycle law
`res(g i j) * res(g j l) = res(g i l)` on triple overlaps `U_i ⊓ U_j ⊓ U_l`. -/
structure PrincipalBundle {k : Type u} [CommRing k] (G : AffineGroupScheme k)
    (S : Scheme.{u}) (toBase : S ⟶ Spec (.of k)) where
  I : Type u
  U : I → S.Opens
  cover : ⨆ i, U i = ⊤
  g : (i j : I) → @AlgHom k G.H Γ(S, U i ⊓ U j) _ _ _ _ (sectionAlgebra toBase (U i ⊓ U j))
  g_diag : ∀ i : I,
    g i i = @AffineGroupScheme.convOne k _ G Γ(S, U i ⊓ U i) _ (sectionAlgebra toBase (U i ⊓ U i))
  g_cocycle : ∀ i j l : I,
    letI := sectionAlgebra toBase (U i ⊓ U j ⊓ U l)
    letI := sectionAlgebra toBase (U i ⊓ U j)
    letI := sectionAlgebra toBase (U j ⊓ U l)
    letI := sectionAlgebra toBase (U i ⊓ U l)
    G.convMul
      ((resAlgHom toBase (show U i ⊓ U j ⊓ U l ≤ U i ⊓ U j from inf_le_left)).comp (g i j))
      ((resAlgHom toBase (show U i ⊓ U j ⊓ U l ≤ U j ⊓ U l from
        le_inf (inf_le_left.trans inf_le_right) inf_le_right)).comp (g j l)) =
      (resAlgHom toBase (show U i ⊓ U j ⊓ U l ≤ U i ⊓ U l from
        le_inf (inf_le_left.trans inf_le_left) inf_le_right)).comp (g i l)

namespace PrincipalBundle

variable {k : Type u} [CommRing k] {G : AffineGroupScheme k}
variable {S : Scheme.{u}} {toBase : S ⟶ Spec (.of k)}

/-- The trivial principal `G`-bundle over `S`. -/
def trivial (G : AffineGroupScheme k) (S : Scheme.{u}) (toBase : S ⟶ Spec (.of k)) :
    PrincipalBundle G S toBase where
  I := PUnit
  U _ := ⊤
  cover := by ext x; simp
  g _ _ :=
    letI := sectionAlgebra toBase (⊤ ⊓ ⊤)
    G.convOne Γ(S, ⊤ ⊓ ⊤)
  g_diag _ := rfl
  g_cocycle _ _ _ := by
    letI := sectionAlgebra toBase ((⊤ : S.Opens) ⊓ ⊤ ⊓ ⊤)
    letI := sectionAlgebra toBase ((⊤ : S.Opens) ⊓ ⊤)
    rw [G.comp_convOne]
    exact congrArg WithConv.ofConv
      (one_mul (1 : WithConv (G.H →ₐ[k] Γ(S, (⊤ : S.Opens) ⊓ ⊤ ⊓ ⊤))))

/-- **Associated matrix 1-cocycle** `assocCocycle P W : CocycleData S r` attached to a
principal `G`-bundle `P` and a rank-`r` algebraic representation `W : AlgebraicRep G r`. -/
def assocCocycle (P : PrincipalBundle G S toBase) {r : ℕ} (W : AlgebraicRep G r) :
    KPOrth.Bundles.CocycleData S r where
  I := P.I
  U := P.U
  cover := P.cover
  g i j :=
    letI := sectionAlgebra toBase (P.U i ⊓ P.U j)
    W.eval (P.g i j)
  g_diag i := by
    letI := sectionAlgebra toBase (P.U i ⊓ P.U i)
    change W.eval (P.g i i) = 1
    rw [P.g_diag i]
    exact W.eval_convOne _
  g_cocycle i j l := by
    letI := sectionAlgebra toBase (P.U i ⊓ P.U j ⊓ P.U l)
    letI := sectionAlgebra toBase (P.U i ⊓ P.U j)
    letI := sectionAlgebra toBase (P.U j ⊓ P.U l)
    letI := sectionAlgebra toBase (P.U i ⊓ P.U l)
    have h1 := W.eval_comp (resAlgHom toBase (show P.U i ⊓ P.U j ⊓ P.U l ≤ P.U i ⊓ P.U j from inf_le_left)) (P.g i j)
    have h2 := W.eval_comp (resAlgHom toBase (show P.U i ⊓ P.U j ⊓ P.U l ≤ P.U j ⊓ P.U l from
      le_inf (inf_le_left.trans inf_le_right) inf_le_right)) (P.g j l)
    have h3 := W.eval_comp (resAlgHom toBase (show P.U i ⊓ P.U j ⊓ P.U l ≤ P.U i ⊓ P.U l from
      le_inf (inf_le_left.trans inf_le_left) inf_le_right)) (P.g i l)
    have hmul := W.eval_convMul
      ((resAlgHom toBase (show P.U i ⊓ P.U j ⊓ P.U l ≤ P.U i ⊓ P.U j from inf_le_left)).comp (P.g i j))
      ((resAlgHom toBase (show P.U i ⊓ P.U j ⊓ P.U l ≤ P.U j ⊓ P.U l from
        le_inf (inf_le_left.trans inf_le_right) inf_le_right)).comp (P.g j l))
    rw [P.g_cocycle i j l] at hmul
    change (W.eval (P.g i j)).map (resAlgHom toBase (show P.U i ⊓ P.U j ⊓ P.U l ≤ P.U i ⊓ P.U j from inf_le_left)) *
        (W.eval (P.g j l)).map (resAlgHom toBase (show P.U i ⊓ P.U j ⊓ P.U l ≤ P.U j ⊓ P.U l from
          le_inf (inf_le_left.trans inf_le_right) inf_le_right)) =
      (W.eval (P.g i l)).map (resAlgHom toBase (show P.U i ⊓ P.U j ⊓ P.U l ≤ P.U i ⊓ P.U l from
        le_inf (inf_le_left.trans inf_le_left) inf_le_right))
    rw [← h1, ← h2, ← h3]
    exact hmul.symm

/-- **Associated Vector Bundle Functor `P ×^G W : S.Modules`** — a genuine `SheafOfModules`
on `S` glued from the representation `W` along the principal `G`-bundle `P`! -/
def assocVectorBundle (P : PrincipalBundle G S toBase) {r : ℕ} (W : AlgebraicRep G r) :
    S.Modules :=
  (P.assocCocycle W).gluedVectorBundle

/-- **Proved local freeness:** `assocVectorBundle P W` is locally free of rank `r`! -/
theorem assocVectorBundle_locallyFree (P : PrincipalBundle G S toBase) {r : ℕ}
    (W : AlgebraicRep G r) :
    KPOrth.Bundles.IsLocallyFreeOfRank (P.assocVectorBundle W) r :=
  (P.assocCocycle W).gluedVectorBundle_locallyFree

/-- Pullback of a principal `G`-bundle along any `k`-scheme morphism `f : T ⟶ S`. -/
def pullback {T : Scheme.{u}} {toBaseT : T ⟶ Spec (.of k)}
    (f : T ⟶ S) (hf : f ≫ toBase = toBaseT)
    (P : PrincipalBundle G S toBase) : PrincipalBundle G T toBaseT where
  I := P.I
  U i := f ⁻¹ᵁ P.U i
  cover := by
    ext t
    constructor
    · intro _; trivial
    · intro _
      change t ∈ ⨆ i : P.I, f ⁻¹ᵁ P.U i
      rw [Opens.mem_iSup]
      have hs : f.base t ∈ ⨆ i, P.U i := by rw [P.cover]; trivial
      rw [Opens.mem_iSup] at hs
      exact hs
  g i j :=
    letI (U : S.Opens) : Algebra k Γ(S, U) := sectionAlgebra toBase U
    letI (V : T.Opens) : Algebra k Γ(T, V) := sectionAlgebra toBaseT V
    (pullbackAlgHom f hf (P.U i ⊓ P.U j)).comp (P.g i j)
  g_diag i := by
    letI (U : S.Opens) : Algebra k Γ(S, U) := sectionAlgebra toBase U
    letI (V : T.Opens) : Algebra k Γ(T, V) := sectionAlgebra toBaseT V
    change (pullbackAlgHom f hf (P.U i ⊓ P.U i)).comp (P.g i i) = G.convOne _
    rw [P.g_diag i, G.comp_convOne]
  g_cocycle i j l := by
    letI (U : S.Opens) : Algebra k Γ(S, U) := sectionAlgebra toBase U
    letI (V : T.Opens) : Algebra k Γ(T, V) := sectionAlgebra toBaseT V
    let φ : Γ(S, P.U i ⊓ P.U j ⊓ P.U l) →ₐ[k] Γ(T, f ⁻¹ᵁ P.U i ⊓ f ⁻¹ᵁ P.U j ⊓ f ⁻¹ᵁ P.U l) :=
      pullbackAlgHom f hf (P.U i ⊓ P.U j ⊓ P.U l)
    have h1 : (resAlgHom toBaseT (show f ⁻¹ᵁ P.U i ⊓ f ⁻¹ᵁ P.U j ⊓ f ⁻¹ᵁ P.U l ≤ f ⁻¹ᵁ P.U i ⊓ f ⁻¹ᵁ P.U j from inf_le_left)).comp
        ((pullbackAlgHom f hf (P.U i ⊓ P.U j)).comp (P.g i j)) =
        φ.comp ((resAlgHom toBase (show P.U i ⊓ P.U j ⊓ P.U l ≤ P.U i ⊓ P.U j from inf_le_left)).comp (P.g i j)) := by
      ext x
      have hn := Scheme.Hom.naturality f (homOfLE (show P.U i ⊓ P.U j ⊓ P.U l ≤ P.U i ⊓ P.U j from inf_le_left)).op
      exact (congrArg (fun ψ : Γ(S, P.U i ⊓ P.U j) ⟶ _ => ψ.hom (P.g i j x)) hn).symm
    have h2 : (resAlgHom toBaseT (show f ⁻¹ᵁ P.U i ⊓ f ⁻¹ᵁ P.U j ⊓ f ⁻¹ᵁ P.U l ≤ f ⁻¹ᵁ P.U j ⊓ f ⁻¹ᵁ P.U l from
        le_inf (inf_le_left.trans inf_le_right) inf_le_right)).comp
        ((pullbackAlgHom f hf (P.U j ⊓ P.U l)).comp (P.g j l)) =
        φ.comp ((resAlgHom toBase (show P.U i ⊓ P.U j ⊓ P.U l ≤ P.U j ⊓ P.U l from
          le_inf (inf_le_left.trans inf_le_right) inf_le_right)).comp (P.g j l)) := by
      ext x
      have hn := Scheme.Hom.naturality f (homOfLE (show P.U i ⊓ P.U j ⊓ P.U l ≤ P.U j ⊓ P.U l from
        le_inf (inf_le_left.trans inf_le_right) inf_le_right)).op
      exact (congrArg (fun ψ : Γ(S, P.U j ⊓ P.U l) ⟶ _ => ψ.hom (P.g j l x)) hn).symm
    have h3 : (resAlgHom toBaseT (show f ⁻¹ᵁ P.U i ⊓ f ⁻¹ᵁ P.U j ⊓ f ⁻¹ᵁ P.U l ≤ f ⁻¹ᵁ P.U i ⊓ f ⁻¹ᵁ P.U l from
        le_inf (inf_le_left.trans inf_le_left) inf_le_right)).comp
        ((pullbackAlgHom f hf (P.U i ⊓ P.U l)).comp (P.g i l)) =
        φ.comp ((resAlgHom toBase (show P.U i ⊓ P.U j ⊓ P.U l ≤ P.U i ⊓ P.U l from
          le_inf (inf_le_left.trans inf_le_left) inf_le_right)).comp (P.g i l)) := by
      ext x
      have hn := Scheme.Hom.naturality f (homOfLE (show P.U i ⊓ P.U j ⊓ P.U l ≤ P.U i ⊓ P.U l from
        le_inf (inf_le_left.trans inf_le_left) inf_le_right)).op
      exact (congrArg (fun ψ : Γ(S, P.U i ⊓ P.U l) ⟶ _ => ψ.hom (P.g i l x)) hn).symm
    rw [h1, h2, h3]
    exact (G.comp_convMul φ _ _).symm.trans (congrArg φ.comp (P.g_cocycle i j l))

end PrincipalBundle

/-! ### 5. Homogeneous Quotients `G/P` & Associated Homogeneous Vector Bundles `G ×^P W` -/

/-- A rational homogeneous quotient `X = G/P` over `k`, carrying:
1. A subgroup homomorphism `incl : P ⟶ G`,
2. The quotient scheme `X` over `Spec k`,
3. The Zariski-locally trivial principal `P`-bundle `G ⟶ G/P` (`principal`), and
4. The left `G`-action on `X` (`action`, with `action.G = G.scheme` and `action.X = X`).

This structure applies to `Spin(V)/P_k ≅ OGr(k, V)` and general homogeneous spaces `G/P`. -/
structure HomogeneousQuotient {k : Type u} [CommRing k]
    (P G : AffineGroupScheme k) where
  incl : GroupSchemeHom P G
  X : Scheme.{u}
  toBase : X ⟶ Spec (.of k)
  principal : PrincipalBundle P X toBase
  action : GroupActionData (Spec (.of k))
  hG : action.G = G.scheme
  hX : action.X = X

/-- **The Associated Homogeneous Vector Bundle Functor `G ×^P W` on `G/P`** (`Rep(P) → Vect(G/P)`):
maps every algebraic representation `W : AlgebraicRep P r` to a genuine locally free
`𝒪_{G/P}`-module of rank `r`! -/
def homogeneousVectorBundle {k : Type u} [CommRing k] {P G : AffineGroupScheme k}
    (Q : HomogeneousQuotient P G) {r : ℕ} (W : AlgebraicRep P r) : Q.X.Modules :=
  Q.principal.assocVectorBundle W

theorem homogeneousVectorBundle_locallyFree {k : Type u} [CommRing k]
    {P G : AffineGroupScheme k} (Q : HomogeneousQuotient P G) {r : ℕ} (W : AlgebraicRep P r) :
    KPOrth.Bundles.IsLocallyFreeOfRank (homogeneousVectorBundle Q W) r :=
  Q.principal.assocVectorBundle_locallyFree W

/-! ### 6. Associated Homogeneous Fibrations `𝒢 ×^G F ⟶ S` via `Scheme.GlueData` -/

/-- Gluing data for a Zariski-locally trivial **associated homogeneous fibration**
`π : 𝒢 ×^G F ⟶ S` with typical fiber `F` over a base scheme `S`:
a `Scheme.GlueData` whose charts `U i` carry compatible projections `projChart i : U i ⟶ S`
agreeing along the gluing transition isomorphisms `t i j`. -/
structure AssociatedFibrationData (S : Scheme.{u}) where
  glue : Scheme.GlueData.{u}
  projChart : (i : glue.J) → glue.U i ⟶ S
  proj_compat : ∀ i j : glue.J,
    glue.t i j ≫ glue.f j i ≫ projChart j = glue.f i j ≫ projChart i

namespace AssociatedFibrationData

variable {S : Scheme.{u}}

/-- The genuine glued total space scheme `𝒢 ×^G F` (`D.glue.glued`). -/
def totalSpace (D : AssociatedFibrationData S) : Scheme.{u} :=
  D.glue.glued

/-- The genuine global fibration projection morphism `π : 𝒢 ×^G F ⟶ S` glued from `projChart`. -/
def proj (D : AssociatedFibrationData S) : D.totalSpace ⟶ S :=
  Multicoequalizer.desc D.glue.toGlueData.diagram S D.projChart (by
    rintro ⟨i, j⟩
    exact (D.proj_compat i j).symm)

/-- On every local trivialization chart `i`, the global projection `D.proj` restricts to `D.projChart i`. -/
lemma ι_comp_proj (D : AssociatedFibrationData S) (i : D.glue.J) :
    D.glue.ι i ≫ D.proj = D.projChart i :=
  Multicoequalizer.π_desc D.glue.toGlueData.diagram S D.projChart _ i

end AssociatedFibrationData

/-! ### 7. Concrete Compiled Examples on `Spec ℚ` -/

/-- Concrete compiled example: the rank-1 vector bundle on `Spec ℚ` associated to the
trivial `𝔾ₘ`-torsor and weight-`n` character `χ_n` is locally free of rank 1! -/
theorem Gm_assocBundle_SpecQ_locallyFree (n : ℤ) :
    KPOrth.Bundles.IsLocallyFreeOfRank
      ((PrincipalBundle.trivial (GmGroupScheme ℚ) (Spec (.of ℚ)) (𝟙 _)).assocVectorBundle
        (AlgebraicRep.GmWeightChar ℚ n)) 1 :=
  PrincipalBundle.assocVectorBundle_locallyFree _ _

end KPOrth.GroupScheme

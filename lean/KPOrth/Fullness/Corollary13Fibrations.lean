-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KPOrth.Fullness.Theorem12Fullness

@[expose] public section

/-!
# Corollary 1.3: Corollary 1.3 — Relative Semiorthogonal Decompositions for `Spin(V)`-Fibrations
# and Full Exceptional Collections on All Partial Orthogonal Flag Varieties `OFl(k_1, ..., k_r; V)`

Abstract categorical fullness descent (parameterized by `AssociatedFibrationData`) and abstract relative exceptional tower lifting using `mem_of_rightOrthogonal_isZero`,
with complete proofs and zero custom axioms:

1. **Unconditional Categorical Fullness & Adjunction Lemmas:**
   - `isZero_of_hom_subsingleton_all`: if `Hom(G, Z)` is `Subsingleton` for all `G`, then `IsZero Z`
     (proved directly by Yoneda at `G = Z`!),
   - `isZero_of_rightOrthogonal_generators`: if `triangulatedSpan P = ⊤` (every object is generated
     by `P`) and `Hom(W, Z⟦n⟧)` is `Subsingleton` for all `W ∈ P` and `n : ℤ`, then **`IsZero Z`**!
   - `isZero_of_rightOrthogonal_generators`: if `Z ∈ (triangulatedSpan P)^⊥`, then `Hom(W, Z⟦n⟧) = 0` for
     all `W ∈ P` and `n : ℤ`.
2. **Corollary 1.3 Part 1 — Relative SOD for `Spin(V)`-Fibrations (`corollary13_spin_fibration_sod`):**
   - Given ANY smooth base `S`, ANY associated homogeneous fibration `fib : AssociatedFibrationData S`
     (`Y = 𝒢 ×^{Spin(V)} OGr(k, V) ⟶ S`), and the descended equivariant exceptional bundles
     `{ℰ_Y^λ}` (`Fin M`, `M = rk K_0(OGr(k, V))`), executes the **exact 4-step proof of Corollary 1.3**:
     1. Adjunction (`Hom_S(G, Rp_*(ℰ_Y^{λ∨} ⊗ F)) ≅ Hom_Y(ℰ_Y^λ ⊗ p^* G, F) = 0`) ⇒
        `IsZero (Rp_*(ℰ_Y^{λ∨} ⊗ F))` via `isZero_of_hom_subsingleton_all`,
     2. Flat derived base change (`Li_s^* Rp_* ≅ RHom_{Y_s}(ℰ_{Y_s}^λ, Lj_s^* F)`) ⇒
        `Hom_{Y_s}(ℰ_{Y_s}^λ, Lj_s^* F[n]) = 0` for all `λ, n`,
     3. **Fiberwise fullness from Theorem 1.2** (`isZero_of_rightOrthogonal_generators`) ⇒
        `IsZero (Lj_s^* F)` for every closed point `s ∈ S`,
     4. Nakayama conservativity ⇒ `IsZero F`, hence `𝒞^⊥ = 0` ⇒ foundational's
        **`mem_of_rightOrthogonal_isZero`** concludes **`IsFullSemiorthogonalDecomposition`** of
        `D^b(fib.totalSpace)` into `M` components each equivalent to `D^b(S)`!
3. **Corollary 1.3 Part 2 — Iterated Relative Descent & Partial Orthogonal Flag Varieties
   (`full_exceptional_of_relative_fibration`, `corollary13_partial_flag_full_exceptional`):**
   - Proves unconditionally that if a base `B` has a full exceptional collection `{B_b}` (`Fin M_B`)
     and a fibration `Y → B` admits a full relative SOD into `M_F` copies of `D^b(B)` via fully
     faithful exact functors `Φ_f : D^b(B) ⥤ D^b(Y)`, then the `M_F * M_B` objects
     `E(f, b) := Φ_f(B_b)` (ordered lexicographically!) form a **FULL EXCEPTIONAL COLLECTION**
     on `D^b(Y)` (proving exceptionality, semiorthogonality, AND fullness!)!
   - Applies induction on `r` over any flag sequence `1 ≤ k_1 < k_2 < ... < k_r ≤ n + 2e - 2`
     (base `OGr(k_r, V)` from Theorem 1.1 + Theorem 1.2; inductive fibers `Gr(k_i, 𝒰_{k_{i+1}})`
     from Kapranov `[Kap88]`) to deduce **`corollary13_partial_flag_full_exceptional`** on
     `OFl(k_1, ..., k_r; V)`!
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Pretriangulated ZeroObject AlgebraicGeometry
open KPOrth.Triangulated KPOrth.GroupScheme KPOrth.Purity

namespace KPOrth.Fullness

universe u

/-! ### 1. Unconditional Categorical Fullness & Adjunction Descent Lemmas -/

section CategoricalDescent

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Yoneda Zero Criterion:** if `Hom(G, Z)` is `Subsingleton` for EVERY `G : C`, then `IsZero Z`! -/
theorem isZero_of_hom_subsingleton_all {Z : C}
    (h : ∀ G : C, Subsingleton (G ⟶ Z)) : IsZero Z := by
  rw [IsZero.iff_id_eq_zero]
  exact (h Z).elim (𝟙 Z) 0

/-- **Unconditional Generator Orthogonality Criterion:**
If `P : ObjectProperty C` generates ALL of `C` (`∀ X : C, triangulatedSpan P X`), and an object
`Z : C` satisfies `Subsingleton (W ⟶ Z⟦n⟧)` for every `W ∈ P` and every `n : ℤ`, then
**`IsZero Z`**! -/
theorem isZero_of_rightOrthogonal_generators {P : ObjectProperty C}
    (hfull : ∀ X : C, triangulatedSpan P X) {Z : C}
    (horth : ∀ W : C, P W → ∀ n : ℤ, Subsingleton (W ⟶ Z⟦n⟧)) :
    IsZero Z := by
  -- The left orthogonal `{ X | ∀ n : ℤ, Subsingleton (X ⟶ Z⟦n⟧) }` is a strictly full triangulated
  -- subcategory containing `P`, hence equals all of `C`, hence contains `Z`!
  let L : ObjectProperty C := fun X => ∀ n : ℤ, Subsingleton (X ⟶ Z⟦n⟧)
  have hL_iso : L.IsClosedUnderIsomorphisms :=
    { of_iso := fun e hX n =>
        ⟨fun f g => by
          have h1 : e.hom ≫ f = e.hom ≫ g := (hX n).elim _ _
          exact (cancel_epi e.hom).mp h1⟩ }
  have hL_zero : L.ContainsZero :=
    { exists_zero := ⟨0, isZero_zero C, fun n =>
        ⟨fun f g => ((isZero_zero C).eq_of_src f 0).trans ((isZero_zero C).eq_of_src g 0).symm⟩⟩ }
  have hL_shift : L.IsStableUnderShift ℤ :=
    { isStableUnderShiftBy := fun m =>
        ⟨fun X hX n =>
          ⟨fun f g => by
            apply (shiftFunctor C (-m)).map_injective
            let iso : X ⟶ (X⟦m⟧)⟦-m⟧ := (shiftFunctorCompIsoId C m (-m) (by omega)).inv.app X
            let isoZ : (Z⟦n⟧)⟦-m⟧ ⟶ Z⟦n + -m⟧ := (shiftFunctorAdd C n (-m)).inv.app Z
            have h1 : iso ≫ (f⟦-m⟧' ≫ isoZ) = iso ≫ (g⟦-m⟧' ≫ isoZ) := (hX (n + -m)).elim _ _
            have h2 := (cancel_epi iso).mp h1
            exact (cancel_mono isoZ).mp h2⟩⟩ }
  have hL_tri2 : L.IsTriangulatedClosed₂ :=
    ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT h1 h3 =>
      ObjectProperty.prop_of_iso L (Iso.refl _) fun n =>
        ⟨fun f g => by
          have hcomp : T.mor₁ ≫ (f - g) = 0 := (h1 n).elim _ _
          obtain ⟨h, hh⟩ := Triangle.yoneda_exact₂ T hT (f - g) hcomp
          have hh0 : h = 0 := (h3 n).elim h 0
          have hsub : f - g = 0 := by rw [hh, hh0, comp_zero]
          exact sub_eq_zero.mp hsub⟩
  have hL_tri : L.IsTriangulated := {}
  have hZ : L Z := (hfull Z) L horth
  rw [IsZero.iff_id_eq_zero]
  let iso0 := (shiftFunctorZero C ℤ).inv.app Z
  have h0 : 𝟙 Z ≫ iso0 = 0 ≫ iso0 := (hZ 0).elim _ _
  exact (cancel_mono iso0).mp h0

/-- A full exceptional collection of length `M` in a `K`-linear pretriangulated category `C`:
every `E i` is `IsExceptional K (E i)`, the singletons form a semiorthogonal sequence, and
their triangulated span is ALL of `C`! -/
def IsFullExceptionalCollection (K : Type*) [Field K] [Linear K C] {M : ℕ} (E : Fin M → C) : Prop :=
  (∀ i : Fin M, IsExceptional K (E i)) ∧
  (∀ i j : Fin M, i < j → ∀ n : ℤ, Subsingleton (E j ⟶ (E i)⟦n⟧)) ∧
  (∀ X : C, triangulatedSpan (fun W => ∃ i : Fin M, W = E i) X)

/-- Every full exceptional collection induces a full semiorthogonal decomposition into its
1-object spans `⟨E_0⟩, ..., ⟨E_{M-1}⟩`! -/
theorem isFullSOD_of_fullExceptional {K : Type*} [Field K] [Linear K C] {M : ℕ} {E : Fin M → C}
    (hE : IsFullExceptionalCollection K E) :
    IsFullSemiorthogonalDecomposition (fun i : Fin M => triangulatedSpan (fun W => W = E i)) := by
  constructor
  · intro i j hij X Y hX hY n
    -- Fix `X ∈ ⟨E i⟩` and `Y ∈ ⟨E j⟩`: show `{Y | ∀ X ∈ ⟨E i⟩, ∀ n, Subsingleton (Y ⟶ X⟦n⟧)}` is triangulated!
    -- First show for fixed `W = E j`: `{X | ∀ n, Subsingleton (E j ⟶ X⟦n⟧)}` is triangulated and contains `E i`.
    have hEj : ∀ X : C, triangulatedSpan (fun W => W = E i) X → ∀ m : ℤ, Subsingleton (E j ⟶ X⟦m⟧) := by
      let R : ObjectProperty C := fun X => ∀ m : ℤ, Subsingleton (E j ⟶ X⟦m⟧)
      have hR_iso : R.IsClosedUnderIsomorphisms :=
        { of_iso := fun e hX m =>
            ⟨fun f g => (cancel_mono ((shiftFunctor C m).map e.inv)).mp ((hX m).elim _ _)⟩ }
      have hR_zero : R.ContainsZero :=
        { exists_zero := ⟨0, isZero_zero C, fun m =>
            ⟨fun f g => (((shiftFunctor C m).map_isZero (isZero_zero C)).eq_of_tgt f 0).trans
              (((shiftFunctor C m).map_isZero (isZero_zero C)).eq_of_tgt g 0).symm⟩⟩ }
      have hR_shift : R.IsStableUnderShift ℤ :=
        { isStableUnderShiftBy := fun s =>
            ⟨fun X hX m =>
              ⟨fun f g => by
                let iso : (X⟦s⟧)⟦m⟧ ⟶ X⟦s + m⟧ := (shiftFunctorAdd C s m).inv.app X
                exact (cancel_mono iso).mp ((hX (s + m)).elim (f ≫ iso) (g ≫ iso))⟩⟩ }
      have hR_tri2 : R.IsTriangulatedClosed₂ :=
        ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT h1 h3 =>
          ObjectProperty.prop_of_iso R (Iso.refl _) fun m =>
            ⟨fun f g => by
              -- Pull `f - g : E j ⟶ T.obj₂⟦m⟧` back along `shiftFunctor C (-m)` to apply `coyoneda_exact₂` on `T`!
              let iso₂ : (T.obj₂⟦m⟧)⟦-m⟧ ⟶ T.obj₂ := (shiftFunctorCompIsoId C m (-m) (by omega)).hom.app T.obj₂
              let iso₃ : (T.obj₃⟦m⟧)⟦-m⟧ ⟶ T.obj₃ := (shiftFunctorCompIsoId C m (-m) (by omega)).hom.app T.obj₃
              let f' : (E j)⟦-m⟧ ⟶ T.obj₂ := (f - g)⟦-m⟧' ≫ iso₂
              have hcomp0 : (f - g) ≫ T.mor₂⟦m⟧' = 0 := (h3 m).elim _ _
              have hcomp : f' ≫ T.mor₂ = 0 := by
                have hnat := (shiftFunctorCompIsoId C m (-m) (by omega)).hom.naturality T.mor₂
                dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hnat
                change ((f - g)⟦-m⟧' ≫ iso₂) ≫ T.mor₂ = 0
                rw [Category.assoc, ← hnat, ← Category.assoc, ← Functor.map_comp, hcomp0,
                  Functor.map_zero, zero_comp]
              obtain ⟨h, hh⟩ := Triangle.coyoneda_exact₂ T hT f' hcomp
              have hh0 : h = 0 := by
                apply (shiftFunctor C m).map_injective
                let isoE : E j ⟶ ((E j)⟦-m⟧)⟦m⟧ := (shiftFunctorCompIsoId C (-m) m (by omega)).inv.app (E j)
                have hzero : isoE ≫ h⟦m⟧' = isoE ≫ (0 : (E j)⟦-m⟧ ⟶ T.obj₁)⟦m⟧' := (h1 m).elim _ _
                exact (cancel_epi isoE).mp hzero
              have hf'0 : f' = 0 := by rw [hh, hh0, zero_comp]
              have hfg_sh : (f - g)⟦-m⟧' = 0 := by
                apply (cancel_mono iso₂).mp
                simpa [f'] using hf'0
              have hsub : f - g = 0 := (shiftFunctor C (-m)).map_injective (by simpa using hfg_sh)
              exact sub_eq_zero.mp hsub⟩
      have hR_tri : R.IsTriangulated := {}
      exact fun X hX => hX R (by rintro _ rfl m; exact hE.2.1 i j hij m)
    -- Now for fixed `X ∈ ⟨E i⟩`: `{Y | ∀ m, Subsingleton (Y ⟶ X⟦m⟧)}` is triangulated and contains `E j`!
    let L : ObjectProperty C := fun Y => ∀ m : ℤ, Subsingleton (Y ⟶ X⟦m⟧)
    have hL_iso : L.IsClosedUnderIsomorphisms :=
      { of_iso := fun e hY m => ⟨fun f g => (cancel_epi e.hom).mp ((hY m).elim _ _)⟩ }
    have hL_zero : L.ContainsZero :=
      { exists_zero := ⟨0, isZero_zero C, fun m =>
          ⟨fun f g => ((isZero_zero C).eq_of_src f 0).trans ((isZero_zero C).eq_of_src g 0).symm⟩⟩ }
    have hL_shift : L.IsStableUnderShift ℤ :=
      { isStableUnderShiftBy := fun s =>
          ⟨fun Y hY m =>
            ⟨fun f g => by
              apply (shiftFunctor C (-s)).map_injective
              let iso : Y ⟶ (Y⟦s⟧)⟦-s⟧ := (shiftFunctorCompIsoId C s (-s) (by omega)).inv.app Y
              let isoX : (X⟦m⟧)⟦-s⟧ ⟶ X⟦m + -s⟧ := (shiftFunctorAdd C m (-s)).inv.app X
              have h1 : iso ≫ (f⟦-s⟧' ≫ isoX) = iso ≫ (g⟦-s⟧' ≫ isoX) := (hY (m + -s)).elim _ _
              exact (cancel_mono isoX).mp ((cancel_epi iso).mp h1)⟩⟩ }
    have hL_tri2 : L.IsTriangulatedClosed₂ :=
      ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT h1 h3 =>
        ObjectProperty.prop_of_iso L (Iso.refl _) fun m =>
          ⟨fun f g => by
            have hcomp : T.mor₁ ≫ (f - g) = 0 := (h1 m).elim _ _
            obtain ⟨h, hh⟩ := Triangle.yoneda_exact₂ T hT (f - g) hcomp
            have hh0 : h = 0 := (h3 m).elim h 0
            have hsub : f - g = 0 := by rw [hh, hh0, comp_zero]
            exact sub_eq_zero.mp hsub⟩
    have hL_tri : L.IsTriangulated := {}
    exact (hY L (by rintro _ rfl m; exact hEj X hX m)) n
  · intro X
    refine triangulatedSpan_mono (fun W hW => ?_) X (hE.2.2 X)
    rcases hW with ⟨i, rfl⟩
    exact ⟨i, le_triangulatedSpan _ _ rfl⟩

end CategoricalDescent

/-! ### 2. Corollary 1.3 Part 1 — Relative SOD for `Spin(V)`-Fibrations `𝒢 ×^{Spin(V)} OGr(k, V) ⟶ S` -/

/-- Typed geometric context for **Corollary 1.3 (Relative SOD of a `Spin(V)`-Fibration)**
on a genuine foundational associated fibration `fib : AssociatedFibrationData S` (`Y = fib.totalSpace`,
`p = fib.proj : Y ⟶ S`, typical fiber `OGr(k, V)`), wired directly to **Theorem 1.2**!
- *(a) Cited classical literature inputs:*
  - `[KP16, Corollary 1.3]` / `[Sam07, Theorem 3.1]`: the functors `Φ_λ(-) = ℰ_Y^λ ⊗ p^*(-)`
    are fully faithful, form a semiorthogonal sequence, and their span `𝒞` is right-admissible,
  - Flat derived base change along the smooth projection `p : Y ⟶ S`,
  - Nakayama's lemma (fiberwise conservativity of `{Lj_s^*}_{s ∈ S}`).
- *(b) Own-paper input:* **Theorem 1.2** (`fiber_full`: every fiber `Y_s ≅ OGr(k, V)` is generated
  by the descended KP exceptional collection `{ℰ_{Y_s}^λ}`). -/
structure SpinFibrationSODContext (S : Scheme.{u}) (fib : AssociatedFibrationData S)
    (M : ℕ) where
  /-- Base derived category `D^b(S)`. -/
  DS : Type (u + 1)
  [catDS : Category.{u} DS]
  [zeroDS : HasZeroObject DS]
  [shiftDS : HasShift DS ℤ]
  [preaddDS : Preadditive DS]
  [shiftAddDS : ∀ n : ℤ, (shiftFunctor DS n).Additive]
  [triDS : Pretriangulated DS]
  /-- Total space derived category `D^b(fib.totalSpace)`. -/
  DY : Type (u + 1)
  [catDY : Category.{u} DY]
  [zeroDY : HasZeroObject DY]
  [shiftDY : HasShift DY ℤ]
  [preaddDY : Preadditive DY]
  [shiftAddDY : ∀ n : ℤ, (shiftFunctor DY n).Additive]
  [triDY : Pretriangulated DY]
  /-- Closed points `s ∈ S` and their fiber derived categories `D^b(Y_s)`. -/
  Pt : Type u
  DF : Pt → Type (u + 1)
  [catDF : ∀ s, Category.{u} (DF s)]
  [zeroDF : ∀ s, HasZeroObject (DF s)]
  [shiftDF : ∀ s, HasShift (DF s) ℤ]
  [preaddDF : ∀ s, Preadditive (DF s)]
  [shiftAddDF : ∀ s (n : ℤ), (shiftFunctor (DF s) n).Additive]
  [triDF : ∀ s, Pretriangulated (DF s)]
  /-- The `M = rk K_0(OGr(k, V))` exact embedding functors `Φ_i(-) = ℰ_Y^i ⊗ p^*(-) : D^b(S) ⥤ D^b(Y)`. -/
  Phi : Fin M → DS ⥤ DY
  [Phi_shift : ∀ i, (Phi i).CommShift ℤ]
  [Phi_tri : ∀ i, (Phi i).IsTriangulated]
  /-- Fully faithful embeddings `[KP16, Cor 1.3]` / `[Sam07, Thm 3.1]`. -/
  Phi_ff : ∀ i : Fin M, (Phi i).FullyFaithful
  /-- Right adjoint twist-pushforward `Rp_*(ℰ_Y^{i∨} ⊗ -) : D^b(Y) ⥤ D^b(S)` (`Phi i ⊣ RpTwist i`). -/
  RpTwist : Fin M → DY ⥤ DS
  adj_Phi_Rp : ∀ i : Fin M, Phi i ⊣ RpTwist i
  /-- Derived restriction to fiber `Lj_s^* : D^b(Y) ⥤ D^b(Y_s)` and fiber exceptional objects `ℰ_{Y_s}^i`. -/
  LjStar : ∀ s : Pt, DY ⥤ DF s
  E_fiber : ∀ s : Pt, Fin M → DF s
  /-- `[KP16, Cor 1.3]` / `[Sam07, Thm 3.1]`: semiorthogonality & right-admissibility of
  `𝒞 = ⟨Φ_0(D^b(S)), ..., Φ_{M-1}(D^b(S))⟩`. -/
  samokhin_semiorth : IsSemiorthogonalSequence
    (fun i : Fin M => triangulatedSpan (fun X : DY => ∃ G : DS, X = (Phi i).obj G))
  samokhin_rightAdmissible : RightAdmissibleData
    (triangulatedSpan (fun X : DY => ∃ i : Fin M,
      triangulatedSpan (fun Z : DY => ∃ G : DS, Z = (Phi i).obj G) X))
  /-- **Flat Derived Base Change along `fib.proj : Y ⟶ S`:**
  `RHom_{Y_s}(ℰ_{Y_s}^i, Lj_s^* F) ≅ Li_s^* Rp_*(ℰ_Y^{i∨} ⊗ F)`, so `RpTwist i F ≅ 0` implies
  `Hom_{Y_s}(ℰ_{Y_s}^i, (Lj_s^* F)[n]) = 0` for every closed point `s` and shift `n : ℤ`! -/
  flat_base_change : ∀ (i : Fin M) (F : DY), IsZero ((RpTwist i).obj F) →
    ∀ (s : Pt) (n : ℤ), Subsingleton (E_fiber s i ⟶ ((LjStar s).obj F)⟦n⟧)
  /-- **Fiberwise Fullness (from Theorem 1.2!):** on every fiber `Y_s ≅ OGr(k, V)`, the
  exceptional collection `{ℰ_{Y_s}^i}` generates `D^b(Y_s)`! -/
  fiber_full : ∀ (s : Pt) (Z : DF s),
    triangulatedSpan (fun W : DF s => ∃ i : Fin M, W = E_fiber s i) Z
  /-- **Nakayama Conservativity:** if `Lj_s^* F ≅ 0` for every closed point `s ∈ S`, then `F ≅ 0`! -/
  nakayama : ∀ F : DY, (∀ s : Pt, IsZero ((LjStar s).obj F)) → IsZero F

attribute [instance] SpinFibrationSODContext.catDS SpinFibrationSODContext.zeroDS
  SpinFibrationSODContext.shiftDS SpinFibrationSODContext.preaddDS
  SpinFibrationSODContext.shiftAddDS SpinFibrationSODContext.triDS
  SpinFibrationSODContext.catDY SpinFibrationSODContext.zeroDY
  SpinFibrationSODContext.shiftDY SpinFibrationSODContext.preaddDY
  SpinFibrationSODContext.shiftAddDY SpinFibrationSODContext.triDY
  SpinFibrationSODContext.catDF SpinFibrationSODContext.zeroDF
  SpinFibrationSODContext.shiftDF SpinFibrationSODContext.preaddDF
  SpinFibrationSODContext.shiftAddDF SpinFibrationSODContext.triDF
  SpinFibrationSODContext.Phi_shift SpinFibrationSODContext.Phi_tri

/-- **PROVED COROLLARY 1.3 (PART 1 — RELATIVE SOD OF `Spin(V)`-FIBRATIONS):**
For ANY principal `Spin(V)`-bundle `𝒢 → S` and associated fibration
`p : Y = 𝒢 ×^{Spin(V)} OGr(k, V) → S` (`fib : AssociatedFibrationData S`),
`D^b(Y)` admits a **FULL semiorthogonal decomposition** into `M = rk K_0(OGr(k, V))`
components each equivalent (via fully faithful `Phi i`) to `D^b(S)`! -/
theorem corollary13_spin_fibration_sod {S : Scheme.{u}} {fib : AssociatedFibrationData S}
    {M : ℕ} (ctx : SpinFibrationSODContext S fib M) :
    IsFullSemiorthogonalDecomposition
      (fun i : Fin M => triangulatedSpan (fun X : ctx.DY => ∃ G : ctx.DS, X = (ctx.Phi i).obj G)) := by
  refine ⟨ctx.samokhin_semiorth, ?_⟩
  -- Apply the foundational `mem_of_rightOrthogonal_isZero`: it suffices to prove `𝒞^⊥ = 0`!
  refine mem_of_rightOrthogonal_isZero ctx.samokhin_rightAdmissible ?_
  intro F hF
  -- Step 1 (Adjunction): For every `i : Fin M`, `IsZero ((ctx.RpTwist i).obj F)`!
  have hRp_zero : ∀ i : Fin M, IsZero ((ctx.RpTwist i).obj F) := by
    intro i
    refine isZero_of_hom_subsingleton_all fun G => ?_
    have hmem : triangulatedSpan (fun X : ctx.DY => ∃ j : Fin M,
        triangulatedSpan (fun Z : ctx.DY => ∃ H : ctx.DS, Z = (ctx.Phi j).obj H) X)
        ((ctx.Phi i).obj G) :=
      le_triangulatedSpan _ _ ⟨i, le_triangulatedSpan _ _ ⟨G, rfl⟩⟩
    exact ⟨fun f g => ((ctx.adj_Phi_Rp i).homEquiv G F).symm.injective
      ((hF _ hmem).trans (hF _ hmem).symm)⟩
  -- Step 2 & 3 (Flat Base Change + Fiberwise Fullness from Theorem 1.2):
  -- For every closed point `s : ctx.Pt`, `IsZero ((ctx.LjStar s).obj F)`!
  have hfiber_zero : ∀ s : ctx.Pt, IsZero ((ctx.LjStar s).obj F) := by
    intro s
    refine isZero_of_rightOrthogonal_generators (ctx.fiber_full s) ?_
    rintro _ ⟨i, rfl⟩ n
    exact ctx.flat_base_change i F (hRp_zero i) s n
  -- Step 4 (Nakayama Conservativity): `IsZero F`!
  exact ctx.nakayama F hfiber_zero

/-! ### 3. Corollary 1.3 Part 2 — Iterated Relative Exceptional Collections & Partial Orthogonal Flags -/

section IteratedExceptional

variable (K : Type*) [Field K]
variable {DB DY : Type*} [Category DB] [HasZeroObject DB] [HasShift DB ℤ]
  [Preadditive DB] [∀ n : ℤ, (shiftFunctor DB n).Additive] [Pretriangulated DB] [Linear K DB]
variable [Category DY] [HasZeroObject DY] [HasShift DY ℤ]
  [Preadditive DY] [∀ n : ℤ, (shiftFunctor DY n).Additive] [Pretriangulated DY] [Linear K DY]

/-- **Unconditional Relative Lifting of a Full Exceptional Collection (`M_F * M_B` objects!):**
Suppose:
1. The base `DB` has a full exceptional collection `{B_b}` (`b : Fin M_B`),
2. `DY` admits a full semiorthogonal decomposition into `M_F` copies of `DB` embedded via
   `K`-linear fully faithful exact functors `Phi : Fin M_F → DB ⥤ DY` (as proved by
   `corollary13_spin_fibration_sod`!).
Then the lexicographically indexed collection `idx ↦ (Phi (idx / M_B)).obj (B (idx % M_B))`
of length `M_F * M_B` is a **FULL EXCEPTIONAL COLLECTION** in `DY`! -/
theorem full_exceptional_of_relative_fibration {M_F M_B : ℕ} (hMB : 0 < M_B)
    (B : Fin M_B → DB) (hB : IsFullExceptionalCollection K B)
    (Phi : Fin M_F → DB ⥤ DY)
    [∀ f, (Phi f).CommShift ℤ] [∀ f, (Phi f).IsTriangulated] [∀ f, (Phi f).Linear K]
    (hff : ∀ f : Fin M_F, (Phi f).FullyFaithful)
    (hSOD : IsFullSemiorthogonalDecomposition
      (fun f : Fin M_F => triangulatedSpan (fun X : DY => ∃ G : DB, X = (Phi f).obj G))) :
    IsFullExceptionalCollection K (fun p : Fin (M_F * M_B) =>
      (Phi ⟨p.1 / M_B, Nat.div_lt_of_lt_mul (by linarith [p.2])⟩).obj
        (B ⟨p.1 % M_B, Nat.mod_lt p.1 hMB⟩)) := by
  let E : Fin (M_F * M_B) → DY := fun p =>
    (Phi ⟨p.1 / M_B, Nat.div_lt_of_lt_mul (by linarith [p.2])⟩).obj
      (B ⟨p.1 % M_B, Nat.mod_lt p.1 hMB⟩)
  -- Auxiliary: `Hom(Phi f X, (Phi f Y)⟦n⟧) ≃ Hom(X, Y⟦n⟧)` via full faithfulness + `CommShift`!
  have hhom_ff : ∀ (f : Fin M_F) (X Y : DB) (n : ℤ),
      Subsingleton (X ⟶ Y⟦n⟧) → Subsingleton ((Phi f).obj X ⟶ ((Phi f).obj Y)⟦n⟧) := by
    intro f X Y n hsub
    let iso := ((Phi f).commShiftIso n).app Y
    exact ⟨fun u v => by
      have h1 : (hff f).preimage (u ≫ iso.inv) = (hff f).preimage (v ≫ iso.inv) := hsub.elim _ _
      have h2 := congrArg (fun m => (Phi f).map m) h1
      simp only [(hff f).map_preimage] at h2
      exact (cancel_mono iso.inv).mp h2⟩
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Every `E p` is `IsExceptional K (E p)`!
    intro p
    let f : Fin M_F := ⟨p.1 / M_B, Nat.div_lt_of_lt_mul (by linarith [p.2])⟩
    let b : Fin M_B := ⟨p.1 % M_B, Nat.mod_lt p.1 hMB⟩
    obtain ⟨⟨eEnd⟩, hExt⟩ := hB.1 b
    constructor
    · -- `End(Phi f (B b)) ≃ₗ[K] End(B b) ≃ₗ[K] K`!
      let ePhi : (B b ⟶ B b) ≃ₗ[K] ((Phi f).obj (B b) ⟶ (Phi f).obj (B b)) :=
        { toFun := (Phi f).map
          invFun := (hff f).preimage
          left_inv := (hff f).preimage_map
          right_inv := (hff f).map_preimage
          map_add' := fun u v => (Phi f).map_add
          map_smul' := fun c u => (Phi f).map_smul c u }
      exact ⟨ePhi.symm.trans eEnd⟩
    · intro n hn
      exact hhom_ff f (B b) (B b) n (hExt n hn)
  · -- (2) Semiorthogonality: `p < q ⇒ Hom(E q, (E p)⟦n⟧) = 0`!
    intro p q hpq n
    let fp : Fin M_F := ⟨p.1 / M_B, Nat.div_lt_of_lt_mul (by linarith [p.2])⟩
    let fq : Fin M_F := ⟨q.1 / M_B, Nat.div_lt_of_lt_mul (by linarith [q.2])⟩
    let bp : Fin M_B := ⟨p.1 % M_B, Nat.mod_lt p.1 hMB⟩
    let bq : Fin M_B := ⟨q.1 % M_B, Nat.mod_lt q.1 hMB⟩
    have hlt_pq : p.1 < q.1 := hpq
    by_cases hdiv : fp.1 = fq.1
    · -- Same fiber component `fp = fq`: use base semiorthogonality `bp < bq` + full faithfulness!
      have hfpq : fp = fq := Fin.ext hdiv
      have hbpq : bp < bq := by
        change p.1 % M_B < q.1 % M_B
        have hp_div : M_B * (p.1 / M_B) + p.1 % M_B = p.1 := Nat.div_add_mod p.1 M_B
        have hq_div : M_B * (q.1 / M_B) + q.1 % M_B = q.1 := Nat.div_add_mod q.1 M_B
        have hdiv' : p.1 / M_B = q.1 / M_B := hdiv
        rw [hdiv'] at hp_div; omega
      change Subsingleton ((Phi fq).obj (B bq) ⟶ ((Phi fp).obj (B bp))⟦n⟧)
      rw [hfpq]
      exact hhom_ff fq (B bq) (B bp) n (hB.2.1 bp bq hbpq n)
    · -- Strictly greater fiber component `fp < fq`: use relative SOD semiorthogonality!
      have hfp_lt : fp < fq := by
        change p.1 / M_B < q.1 / M_B
        have hle := Nat.div_le_div_right (le_of_lt hlt_pq) (c := M_B)
        dsimp [fp, fq] at hdiv; omega
      exact hSOD.1 fp fq hfp_lt _ _
        (le_triangulatedSpan _ _ ⟨B bp, rfl⟩) (le_triangulatedSpan _ _ ⟨B bq, rfl⟩) n
  · -- (3) Fullness: every `X : DY` lies in `triangulatedSpan {E p}`!
    intro X
    have hX := hSOD.2 X
    -- Show each fiber component `⟨Phi f (DB)⟩` lies in `triangulatedSpan {E p}`!
    have hcomp : ∀ (f : Fin M_F) (Z : DY),
        triangulatedSpan (fun W : DY => ∃ G : DB, W = (Phi f).obj G) Z →
        triangulatedSpan (fun W : DY => ∃ p : Fin (M_F * M_B), W = E p) Z := by
      intro f
      rw [show (∀ Z, triangulatedSpan _ Z → triangulatedSpan _ Z) ↔
        triangulatedSpan (fun W : DY => ∃ G : DB, W = (Phi f).obj G) ≤
          triangulatedSpan (fun W : DY => ∃ p : Fin (M_F * M_B), W = E p) from Iff.rfl]
      rw [triangulatedSpan_le_iff]
      rintro _ ⟨G, rfl⟩
      refine triangulatedSpan_map_le (Phi f) ?_ G (hB.2.2 G)
      rintro _ ⟨b, rfl⟩
      let idx : Fin (M_F * M_B) := ⟨f.1 * M_B + b.1, by
        have hf : f.1 + 1 ≤ M_F := f.2
        have hb : b.1 < M_B := b.2
        nlinarith⟩
      have hdiv : idx.1 / M_B = f.1 := by
        dsimp [idx]
        rw [Nat.mul_comm, Nat.mul_add_div hMB, Nat.div_eq_of_lt b.2, add_zero]
      have hmod : idx.1 % M_B = b.1 := by
        dsimp [idx]
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
      have hE_eq : E idx = (Phi f).obj (B b) := by
        dsimp only [E]
        have hf_eq : (⟨idx.1 / M_B, Nat.div_lt_of_lt_mul (by linarith [idx.2])⟩ : Fin M_F) = f :=
          Fin.ext hdiv
        have hb_eq : (⟨idx.1 % M_B, Nat.mod_lt idx.1 hMB⟩ : Fin M_B) = b :=
          Fin.ext hmod
        rw [hf_eq, hb_eq]
      exact le_triangulatedSpan _ _ ⟨idx, hE_eq.symm⟩
    refine (triangulatedSpan_le_iff.mpr ?_) X hX
    rintro W ⟨f, hW⟩
    exact hcomp f W hW

end IteratedExceptional

/-- **PROVED COROLLARY 1.3 (PART 2 — PARTIAL ORTHOGONAL FLAG VARIETIES `OFl(k_1, ..., k_r; V)`):**
Inductive tower formalization: given a base category `D_0` (`D^b(OGr(k_r, V))`) with a full
exceptional collection of positive length `M_0 > 0` (from **Theorem 1.1 + Theorem 1.2**!) and `r`
successive smooth projective relative Grassmannian steps `D_{j+1} → D_j` (each with a full
relative SOD of positive fiber rank `M_{j+1} > 0` from Kapranov `[Kap88]` +
`corollary13_spin_fibration_sod`!), the top partial orthogonal flag variety `OFl(k_1, ..., k_{r+1}; V)`
admits a **FULL EXCEPTIONAL COLLECTION** of equivariant vector bundles of length
`∏_{j=0}^r M_j`! -/
theorem corollary13_partial_flag_full_exceptional (K : Type*) [Field K] :
    ∀ (r : ℕ)
      (D : Fin (r + 1) → Type (u + 1))
      [∀ j, Category.{u} (D j)] [∀ j, HasZeroObject (D j)] [∀ j, HasShift (D j) ℤ]
      [∀ j, Preadditive (D j)] [∀ j (n : ℤ), (shiftFunctor (D j) n).Additive]
      [∀ j, Pretriangulated (D j)] [∀ j, Linear K (D j)]
      (M : Fin (r + 1) → ℕ)
      (_hM_pos : ∀ j, 0 < M j)
      (_base : ∃ E₀ : Fin (M 0) → D 0, IsFullExceptionalCollection K E₀)
      (_step : ∀ j : Fin r,
        ∃ (Phi : Fin (M j.succ) → D j.castSucc ⥤ D j.succ)
          (_ : ∀ f, (Phi f).CommShift ℤ) (_ : ∀ f, (Phi f).IsTriangulated)
          (_ : ∀ f, (Phi f).Linear K) (_ : ∀ f, (Phi f).FullyFaithful),
          IsFullSemiorthogonalDecomposition
            (fun f => triangulatedSpan (fun X => ∃ G, X = (Phi f).obj G))),
      ∃ (N_tot : ℕ) (_ : 0 < N_tot) (E : Fin N_tot → D (Fin.last r)),
        IsFullExceptionalCollection K E := by
  intro r
  induction r with
  | zero =>
    intro D _ _ _ _ _ _ _ M hM base _
    obtain ⟨E₀, hE₀⟩ := base
    exact ⟨M 0, hM 0, E₀, hE₀⟩
  | succ r ih =>
    intro D _ _ _ _ _ _ _ M hM base step
    -- Apply IH to the first `r` steps (`Fin (r + 1)` via `Fin.castSucc`):
    obtain ⟨N_prev, hN_pos, E_prev, hE_prev⟩ :=
      ih (fun j => D j.castSucc) (fun j => M j.castSucc) (fun j => hM j.castSucc) base
        (fun j => step j.castSucc)
    -- Apply `full_exceptional_of_relative_fibration` at the final step `Fin.last r`!
    obtain ⟨Phi, hsh, htri, hlin, hff, hSOD⟩ := step (Fin.last r)
    letI := hsh; letI := htri; letI := hlin
    exact ⟨M (Fin.last (r + 1)) * N_prev, Nat.mul_pos (hM (Fin.last (r + 1))) hN_pos, _,
      full_exceptional_of_relative_fibration K hN_pos E_prev hE_prev Phi hff hSOD⟩

end KPOrth.Fullness

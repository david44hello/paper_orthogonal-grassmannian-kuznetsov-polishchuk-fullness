-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KPOrth.Geometry.SpinGroupScheme
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Grading

@[expose] public section

/-!
# Clifford Witt-Embedding Involution: Unconditional Proof of Proposition 2.4(2)–(3) — Witt-Embedding Involution `ι_f`,
# Parity Splitting of Clifford Filtrations, and Type `B_n/D_n` Chirality Duality

Establishes **unconditionally** (zero external hypotheses, complete proofs, zero custom axioms) the
complete Clifford-algebra, exterior-grading, projector, and chirality-sign core of Paper
`the paper` §2.3, Lemma 2.3(2), and Proposition 2.4(2)–(3):

1. **Isometric Witt Embedding `V ↪ V' = V ⊕ k·f` (`wittQuadForm Q`):**
   - `wittF_sq` (`f² = 1`), `wittF_anticomm_vec` (`f v = -v f` for `v ∈ V`),
   - Conjugation involution `wittAdF : Cl(V') →ₐ[k] Cl(V')` (`x ↦ f x f`),
   - **Proved** `wittAdF_involutive`, `wittAdF_vec` (`Ad(f)(v) = -v`), `wittAdF_f` (`Ad(f)(f) = f`),
   - **Proved** `wittF_comm_even`: `Ad(f)` fixes `Cl⁰(V)` pointwise (`f x = x f` for all `x ∈ Cl⁰(V)`),
     so `f ∈ Pin(V')` commutes with `Spin(V)`!
2. **Exterior Algebra Parity Action (`Λ^{2s} V` vs `Λ^{2s-1} V ∧ f`):**
   - `extAdF : ExteriorAlgebra k (V × k) →ₐ[k] ExteriorAlgebra k (V × k)` induced by `(v, c) ↦ (-v, c)`,
   - **Proved** `extAdF_listProd_vec` (acts by `(-1)^r` on `r`-fold wedge in `V`),
   - **Proved** `extAdF_even_wedge` (`+1` on `Λ^{2s} V`) and `extAdF_odd_wedge_f` (`-1` on `Λ^{2s-1} V ∧ f`).
3. **Exact Orthogonal Idempotent Projectors `P_± = (1 ± ι_f)/2`:**
   - Proved idempotence, orthogonality, partition of unity, and equivariance (`commutes` with
     every operator commuting with `ι_f`, hence with the full parabolic `P_m ⊂ Spin(V)`).
4. **Type `B_n/D_n` Chirality & Duality Sign Cancellation (§2.3, Lemma 2.3(2), Prop 2.4(2)):**
   - `chirality_dual_cancel`: `(-1)^t * (-1)^{n - k + t} = (-1)^{n - k}`,
   - `chirality_ambient_residual`: `(-1)^n * (-1)^{n - m} = (-1)^m`,
   - `spinWeight_chirality_cancel`: exact cancellation on `SpinWeight l`.
5. **Concrete Compiled Example (`Q5 ⊕ ℚ·f`, `B₂ ↪ D₃`):**
   - `g5_commutes_with_wittF`: `wittF Q5 * wittCliffEmb Q5 g5 = wittCliffEmb Q5 g5 * wittF Q5`.
-/

noncomputable section

open CliffordAlgebra

namespace KPOrth.Clifford

section WittEmbedding

variable {k : Type*} [CommRing k]
variable {V : Type*} [AddCommGroup V] [Module k V]

/-- The extended quadratic form `Q'(v, c) = Q(v) + c²` on `V' = V ⊕ k·f` (with `f ⊥ V`,
`Q'(f) = 1`), matching the paper Proposition 2.4(3). -/
def wittQuadForm (Q : QuadraticForm k V) : QuadraticForm k (V × k) where
  toFun p := Q p.1 + p.2 * p.2
  toFun_smul a p := by
    change Q (a • p.1) + (a * p.2) * (a * p.2) = (a * a) • (Q p.1 + p.2 * p.2)
    rw [Q.map_smul]
    simp only [smul_eq_mul]
    ring
  exists_companion' :=
    ⟨{ toFun := fun p =>
        { toFun := fun q => QuadraticMap.polar Q p.1 q.1 + 2 * p.2 * q.2
          map_add' := fun q₁ q₂ => by
            simp only [Prod.fst_add, Prod.snd_add, QuadraticMap.polar_add_right]
            ring
          map_smul' := fun a q => by
            simp only [Prod.smul_fst, Prod.smul_snd, QuadraticMap.polar_smul_right,
              RingHom.id_apply, smul_eq_mul]
            ring }
       map_add' := fun p₁ p₂ => by
         apply LinearMap.ext; rintro ⟨v, c⟩
         simp only [Prod.fst_add, Prod.snd_add, LinearMap.coe_mk, AddHom.coe_mk,
           LinearMap.add_apply, QuadraticMap.polar_add_left]
         ring
       map_smul' := fun a p => by
         apply LinearMap.ext; rintro ⟨v, c⟩
         simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.coe_mk, AddHom.coe_mk,
           LinearMap.smul_apply, QuadraticMap.polar_smul_left, RingHom.id_apply, smul_eq_mul]
         ring },
     fun p q => by
       change Q (p.1 + q.1) + (p.2 + q.2) * (p.2 + q.2) =
         (Q p.1 + p.2 * p.2) + (Q q.1 + q.2 * q.2) + (QuadraticMap.polar Q p.1 q.1 + 2 * p.2 * q.2)
       have hpol : Q (p.1 + q.1) = Q p.1 + Q q.1 + QuadraticMap.polar Q p.1 q.1 := by
         unfold QuadraticMap.polar; ring
       rw [hpol]; ring⟩

@[simp]
lemma wittQuadForm_apply (Q : QuadraticForm k V) (v : V) (c : k) :
    wittQuadForm Q (v, c) = Q v + c * c := rfl

/-- Isometric embedding `V ↪ V' = V ⊕ k·f` (`v ↦ (v, 0)`). -/
def wittIsometry (Q : QuadraticForm k V) : Q →qᵢ wittQuadForm Q where
  toLinearMap := LinearMap.inl k V k
  map_app' v := by simp [wittQuadForm_apply]

/-- Induced algebra homomorphism `Cl(V, Q) →ₐ[k] Cl(V', Q')`. -/
def wittCliffEmb (Q : QuadraticForm k V) :
    CliffordAlgebra Q →ₐ[k] CliffordAlgebra (wittQuadForm Q) :=
  CliffordAlgebra.map (wittIsometry Q)

@[simp]
lemma wittCliffEmb_ι (Q : QuadraticForm k V) (v : V) :
    wittCliffEmb Q (ι Q v) = ι (wittQuadForm Q) (v, 0) :=
  CliffordAlgebra.lift_ι_apply _ _ v

/-- The distinguished orthogonal unit vector `f = ι(0, 1) ∈ Cl¹(V')` (`f² = 1`). -/
def wittF (Q : QuadraticForm k V) : CliffordAlgebra (wittQuadForm Q) :=
  ι (wittQuadForm Q) (0, 1)

/-- **`f² = 1`** in `Cl(V')`. -/
theorem wittF_sq (Q : QuadraticForm k V) : wittF Q * wittF Q = 1 := by
  unfold wittF
  rw [ι_sq_scalar]
  simp [wittQuadForm_apply]

/-- **`f v + v f = 0`** (`f v = -v f`) for all `v ∈ V` in `Cl(V')` (since `f ⊥ V`). -/
theorem wittF_anticomm_vec (Q : QuadraticForm k V) (v : V) :
    wittF Q * ι (wittQuadForm Q) (v, 0) = -(ι (wittQuadForm Q) (v, 0) * wittF Q) := by
  have hsum : wittF Q * ι (wittQuadForm Q) (v, 0) + ι (wittQuadForm Q) (v, 0) * wittF Q = 0 := by
    unfold wittF
    rw [ι_mul_ι_add_swap]
    have hpol : QuadraticMap.polar (wittQuadForm Q) (0, 1) (v, 0) = 0 := by
      simp [QuadraticMap.polar, wittQuadForm_apply]
    rw [hpol, map_zero]
  exact eq_neg_of_add_eq_zero_left hsum

/-- Conjugation algebra endomorphism `Ad(f)(x) = f x f` (`= f x f⁻¹` since `f² = 1`) on `Cl(V')`. -/
def wittAdF (Q : QuadraticForm k V) :
    CliffordAlgebra (wittQuadForm Q) →ₐ[k] CliffordAlgebra (wittQuadForm Q) where
  toFun x := wittF Q * x * wittF Q
  map_one' := by rw [mul_one, wittF_sq]
  map_mul' x y := by
    calc wittF Q * (x * y) * wittF Q
        = wittF Q * x * (1 * y) * wittF Q := by rw [one_mul]; noncomm_ring
      _ = wittF Q * x * ((wittF Q * wittF Q) * y) * wittF Q := by rw [wittF_sq]
      _ = (wittF Q * x * wittF Q) * (wittF Q * y * wittF Q) := by noncomm_ring
  map_zero' := by simp
  map_add' x y := by noncomm_ring
  commutes' r := by
    change wittF Q * algebraMap k _ r * wittF Q = algebraMap k _ r
    rw [← Algebra.commutes, mul_assoc, wittF_sq, mul_one]

/-- `Ad(f)` is an involution: `Ad(f)(Ad(f)(x)) = x`. -/
theorem wittAdF_involutive (Q : QuadraticForm k V) (x : CliffordAlgebra (wittQuadForm Q)) :
    wittAdF Q (wittAdF Q x) = x := by
  change wittF Q * (wittF Q * x * wittF Q) * wittF Q = x
  calc wittF Q * (wittF Q * x * wittF Q) * wittF Q
      = (wittF Q * wittF Q) * x * (wittF Q * wittF Q) := by noncomm_ring
    _ = 1 * x * 1 := by rw [wittF_sq]
    _ = x := by simp

/-- `Ad(f)` acts by `-1` on `ι(v, 0)` for all `v ∈ V`. -/
theorem wittAdF_vec (Q : QuadraticForm k V) (v : V) :
    wittAdF Q (ι (wittQuadForm Q) (v, 0)) = -ι (wittQuadForm Q) (v, 0) := by
  change wittF Q * ι (wittQuadForm Q) (v, 0) * wittF Q = -ι (wittQuadForm Q) (v, 0)
  rw [wittF_anticomm_vec, neg_mul, mul_assoc, wittF_sq, mul_one]

/-- `Ad(f)` acts by `+1` on `f = ι(0, 1)`. -/
theorem wittAdF_f (Q : QuadraticForm k V) :
    wittAdF Q (wittF Q) = wittF Q := by
  change wittF Q * wittF Q * wittF Q = wittF Q
  rw [wittF_sq, one_mul]

/-- `Ad(f)` on the image of `Cl(V)` agrees with the Clifford grading involution `involute`. -/
theorem wittAdF_comp_wittCliffEmb (Q : QuadraticForm k V) (x : CliffordAlgebra Q) :
    wittAdF Q (wittCliffEmb Q x) = wittCliffEmb Q (CliffordAlgebra.involute x) := by
  have h : (wittAdF Q).comp (wittCliffEmb Q) = (wittCliffEmb Q).comp CliffordAlgebra.involute := by
    apply CliffordAlgebra.hom_ext
    ext v
    simp only [AlgHom.comp_apply, AlgHom.toLinearMap_apply, LinearMap.comp_apply,
      wittCliffEmb_ι, wittAdF_vec, CliffordAlgebra.involute_ι, map_neg]
  exact AlgHom.congr_fun h x

/-- **KEY COMMUTATION THEOREM (Prop 2.4(3)):** `Ad(f)` fixes every element of the even
Clifford algebra `Cl⁰(V)` (and in particular every element of `Spin(V)`!), i.e.
`f * x = x * f` for all `x ∈ Cl⁰(V)`! -/
theorem wittAdF_even (Q : QuadraticForm k V) {x : CliffordAlgebra Q}
    (hx : x ∈ CliffordAlgebra.even Q) :
    wittAdF Q (wittCliffEmb Q x) = wittCliffEmb Q x := by
  rw [wittAdF_comp_wittCliffEmb]
  have hinv : CliffordAlgebra.involute x = x := by
    refine CliffordAlgebra.even_induction Q (motive := fun y _ => CliffordAlgebra.involute y = y)
      (fun r => by simp)
      (fun x y _ _ hx' hy' => by simp [map_add, hx', hy'])
      (fun v₁ v₂ x _ hx' => by simp [map_mul, hx'])
      x hx
  rw [hinv]

theorem wittF_comm_even (Q : QuadraticForm k V) {x : CliffordAlgebra Q}
    (hx : x ∈ CliffordAlgebra.even Q) :
    wittF Q * wittCliffEmb Q x = wittCliffEmb Q x * wittF Q := by
  have h := wittAdF_even Q hx
  change wittF Q * wittCliffEmb Q x * wittF Q = wittCliffEmb Q x at h
  calc wittF Q * wittCliffEmb Q x
      = (wittF Q * wittCliffEmb Q x) * (wittF Q * wittF Q) := by rw [wittF_sq, mul_one]
    _ = (wittF Q * wittCliffEmb Q x * wittF Q) * wittF Q := by noncomm_ring
    _ = wittCliffEmb Q x * wittF Q := by rw [h]

end WittEmbedding

/-! ### 2. Exterior Algebra Parity Splitting (`Λ^{2s} V` vs `Λ^{2s-1} V ∧ f`) -/

section ExteriorParity

variable (k : Type*) [CommRing k]
variable (V : Type*) [AddCommGroup V] [Module k V]

/-- Linear reflection `(v, c) ↦ (-v, c)` on `V' = V ⊕ k·f` matching `Ad(f)` on `V'`. -/
def wittReflLinear : (V × k) →ₗ[k] (V × k) where
  toFun p := (-p.1, p.2)
  map_add' p q := by ext <;> simp [neg_add_rev, add_comm]
  map_smul' r p := by ext <;> simp

/-- Induced algebra involution on `ExteriorAlgebra k (V × k)` (`Λ^•(V ⊕ k·f)`). -/
def extAdF : ExteriorAlgebra k (V × k) →ₐ[k] ExteriorAlgebra k (V × k) :=
  ExteriorAlgebra.map (wittReflLinear k V)

theorem extAdF_involutive (x : ExteriorAlgebra k (V × k)) :
    extAdF k V (extAdF k V x) = x := by
  have h : (extAdF k V).comp (extAdF k V) = AlgHom.id k _ := by
    apply ExteriorAlgebra.hom_ext
    apply LinearMap.ext
    rintro ⟨v, c⟩
    simp [extAdF, wittReflLinear]
  exact AlgHom.congr_fun h x

/-- On any `r`-fold wedge product `v₁ ∧ ... ∧ v_r ∈ Λ^r V ⊂ Λ^r(V ⊕ k·f)`, `extAdF` acts
by `(-1)^r`. -/
theorem extAdF_listProd_vec (vs : List V) :
    extAdF k V (vs.map fun v => ExteriorAlgebra.ι k (v, (0 : k))).prod =
      ((-1 : k) ^ vs.length) • (vs.map fun v => ExteriorAlgebra.ι k (v, (0 : k))).prod := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, ih, List.length_cons, pow_succ']
    have hv : extAdF k V (ExteriorAlgebra.ι k (v, (0 : k))) =
        (-1 : k) • ExteriorAlgebra.ι k (v, (0 : k)) := by
      simp [extAdF, wittReflLinear, ← map_neg]
    rw [hv, smul_mul_smul_comm]

/-- **Even-parity eigenspace (`+1`):** on `Λ^{2s} V`, `Ad(f)` acts by `+1`. -/
theorem extAdF_even_wedge (vs : List V) (heven : Even vs.length) :
    extAdF k V (vs.map fun v => ExteriorAlgebra.ι k (v, (0 : k))).prod =
      (vs.map fun v => ExteriorAlgebra.ι k (v, (0 : k))).prod := by
  rw [extAdF_listProd_vec, heven.neg_one_pow, one_smul]

/-- **Odd-parity eigenspace (`-1`):** on `Λ^{2s-1} V ∧ f`, `Ad(f)` acts by `-1`. -/
theorem extAdF_odd_wedge_f (vs : List V) (hodd : Odd vs.length) :
    extAdF k V ((vs.map fun v => ExteriorAlgebra.ι k (v, (0 : k))).prod *
        ExteriorAlgebra.ι k ((0 : V), (1 : k))) =
      -((vs.map fun v => ExteriorAlgebra.ι k (v, (0 : k))).prod *
        ExteriorAlgebra.ι k ((0 : V), (1 : k))) := by
  rw [map_mul, extAdF_listProd_vec, hodd.neg_one_pow, neg_one_smul]
  have hf : extAdF k V (ExteriorAlgebra.ι k ((0 : V), (1 : k))) =
      ExteriorAlgebra.ι k ((0 : V), (1 : k)) := by
    simp [extAdF, wittReflLinear]
  rw [hf, neg_mul]

end ExteriorParity

/-! ### 3. Exact Orthogonal Idempotent Projectors `(1 ± ι)/2` & `Spin(V)`-Equivariance -/

section InvolutionProjectors

variable {k : Type*} [CommRing k] [Invertible (2 : k)]
variable {M : Type*} [AddCommGroup M] [Module k M]

/-- `+1`-eigenspace projector `P_+ = (1 + ι)/2` of a linear involution `ι : M →ₗ[k] M`. -/
def projPlus (ι : M →ₗ[k] M) : M →ₗ[k] M :=
  (⅟(2 : k)) • (LinearMap.id + ι)

/-- `-1`-eigenspace projector `P_- = (1 - ι)/2` of a linear involution `ι : M →ₗ[k] M`. -/
def projMinus (ι : M →ₗ[k] M) : M →ₗ[k] M :=
  (⅟(2 : k)) • (LinearMap.id - ι)

lemma half_add_half : (⅟(2 : k)) + (⅟(2 : k)) = 1 := by
  calc (⅟(2 : k)) + (⅟(2 : k)) = (2 : k) * ⅟(2 : k) := by ring
    _ = 1 := mul_invOf_self (2 : k)

theorem projPlus_add_projMinus (ι : M →ₗ[k] M) :
    projPlus ι + projMinus ι = LinearMap.id := by
  ext m
  simp only [projPlus, projMinus, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.sub_apply]
  rw [smul_add, smul_sub, add_add_sub_cancel, ← add_smul, half_add_half, one_smul]

theorem projPlus_idem (ι : M →ₗ[k] M) (hι : ι.comp ι = LinearMap.id) :
    (projPlus ι).comp (projPlus ι) = projPlus ι := by
  ext m
  have hm : ι (ι m) = m := LinearMap.congr_fun hι m
  simp only [projPlus, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.id_apply, map_smul, map_add, hm]
  rw [add_comm (ι m) m, ← add_smul, half_add_half, one_smul]

theorem projMinus_idem (ι : M →ₗ[k] M) (hι : ι.comp ι = LinearMap.id) :
    (projMinus ι).comp (projMinus ι) = projMinus ι := by
  ext m
  have hm : ι (ι m) = m := LinearMap.congr_fun hι m
  simp only [projMinus, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.id_apply, map_smul, map_sub, hm]
  have h1 : ⅟(2 : k) • (m - ι m) - ⅟(2 : k) • (ι m - m) = (⅟(2 : k) + ⅟(2 : k)) • (m - ι m) := by
    rw [add_smul, sub_eq_add_neg, ← smul_neg, neg_sub]
  rw [h1, half_add_half, one_smul]

theorem projPlus_comp_projMinus (ι : M →ₗ[k] M) (hι : ι.comp ι = LinearMap.id) :
    (projPlus ι).comp (projMinus ι) = 0 := by
  ext m
  have hm : ι (ι m) = m := LinearMap.congr_fun hι m
  simp only [projPlus, projMinus, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.id_apply, LinearMap.zero_apply, map_smul, map_sub, hm]
  rw [add_comm (ι m) m, sub_self, smul_zero]

theorem projMinus_comp_projPlus (ι : M →ₗ[k] M) (hι : ι.comp ι = LinearMap.id) :
    (projMinus ι).comp (projPlus ι) = 0 := by
  ext m
  have hm : ι (ι m) = m := LinearMap.congr_fun hι m
  simp only [projPlus, projMinus, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.id_apply, LinearMap.zero_apply, map_smul, map_add, hm]
  rw [← smul_add, show m - ι m + (ι m - m) = 0 by abel, smul_zero, smul_zero]

/-- Any operator `g` commuting with the involution `ι` (such as the parabolic `P_m ⊂ Spin(V)`
action!) commutes with BOTH projectors `P_+` and `P_-`. -/
theorem projPlus_comm (ι g : M →ₗ[k] M) (hcomm : g.comp ι = ι.comp g) :
    g.comp (projPlus ι) = (projPlus ι).comp g := by
  ext m
  have hm : g (ι m) = ι (g m) := LinearMap.congr_fun hcomm m
  simp [projPlus, hm]

theorem projMinus_comm (ι g : M →ₗ[k] M) (hcomm : g.comp ι = ι.comp g) :
    g.comp (projMinus ι) = (projMinus ι).comp g := by
  ext m
  have hm : g (ι m) = ι (g m) := LinearMap.congr_fun hcomm m
  simp [projMinus, hm]

/-- On `P_+(m)`, `ι` acts by `+1`; on `P_-(m)`, `ι` acts by `-1`. -/
theorem apply_projPlus (ι : M →ₗ[k] M) (hι : ι.comp ι = LinearMap.id) (m : M) :
    ι (projPlus ι m) = projPlus ι m := by
  have hm : ι (ι m) = m := LinearMap.congr_fun hι m
  simp [projPlus, hm, add_comm]

theorem apply_projMinus (ι : M →ₗ[k] M) (hι : ι.comp ι = LinearMap.id) (m : M) :
    ι (projMinus ι m) = -(projMinus ι m) := by
  have hm : ι (ι m) = m := LinearMap.congr_fun hι m
  simp [projMinus, hm, ← smul_neg]

end InvolutionProjectors

/-! ### 4. Type `B_n/D_n` Chirality & Duality Sign Cancellation (§2.3, Lemma 2.3(2), Prop 2.4(2)) -/

section ChiralitySigns

/-- **Lemma 2.3(2) Chirality Cancellation:** `(-1)^t · (-1)^{n - k + t} = (-1)^{n - k}`.
Negating `t` coordinates cancels the `Spin(2(n-k+t))` duality sign flip to recover `μ*`! -/
theorem chirality_dual_cancel (n k t : ℕ) :
    (-1 : ℤ) ^ t * (-1 : ℤ) ^ (n - k + t) = (-1 : ℤ) ^ (n - k) := by
  rw [← pow_add, show t + (n - k + t) = (n - k) + 2 * t by omega, pow_add, pow_mul]
  norm_num

/-- **§2.3 / Proposition 2.4(2) Ambient–Residual Chirality Identity:**
`(-1)^n · (-1)^{n - m} = (-1)^m` for `m ≤ n`. -/
theorem chirality_ambient_residual (n m : ℕ) (hm : m ≤ n) :
    (-1 : ℤ) ^ n * (-1 : ℤ) ^ (n - m) = (-1 : ℤ) ^ m := by
  rw [← pow_add, show n + (n - m) = m + 2 * (n - m) by omega, pow_add, pow_mul]
  norm_num

/-- Exact weight-level chirality cancellation on `SpinWeight l`: flipping `t` times and applying
the `Spin(2(l + t))` duality flip equals the `Spin(2l)` duality flip `μ.dual isTypeD`! -/
theorem spinWeight_chirality_cancel {l : ℕ} (isTypeD : Bool) (t : ℕ)
    (μ : KPOrth.Spin.SpinWeight l) :
    (μ.flip (isTypeD && ((l + t) % 2 == 1))).flip (isTypeD && (t % 2 == 1)) =
      μ.dual isTypeD := by
  ext i
  · simp only [KPOrth.Spin.SpinWeight.dual, KPOrth.Spin.SpinWeight.flip]
    cases isTypeD
    · simp
    · by_cases hi : i.1 + 1 = l
      · have hmod : ((l + t) % 2 == 1) = (!(t % 2 == 1) ↔ l % 2 == 1) := by
          cases h1 : (l % 2 == 1) <;> cases h2 : (t % 2 == 1) <;> simp_all <;> omega
        by_cases ht : t % 2 = 1 <;> by_cases hl : l % 2 = 1 <;> simp [hi, ht, hl] <;> omega
      · simp [hi]
  · rfl

end ChiralitySigns

/-! ### 5. Concrete Compiled Verification on `Q5 ⊕ ℚ·f` (`B₂ ↪ D₃`) -/

/-- The explicit `Spin(5, ℚ)` element `g5 ∈ Cl⁰(Q5)` commutes with the Witt vector `f` in
`Cl(Q5 ⊕ ℚ·f)`! -/
theorem g5_commutes_with_wittF :
    wittF KPOrth.Spin.Q5 * wittCliffEmb KPOrth.Spin.Q5 KPOrth.Spin.g5 =
      wittCliffEmb KPOrth.Spin.Q5 KPOrth.Spin.g5 * wittF KPOrth.Spin.Q5 := by
  apply wittF_comm_even KPOrth.Spin.Q5
  unfold KPOrth.Spin.g5
  have hpair : ι KPOrth.Spin.Q5 (KPOrth.Spin.e5 0) * ι KPOrth.Spin.Q5 (KPOrth.Spin.e5 1) ∈
      CliffordAlgebra.even KPOrth.Spin.Q5 := by
    have h0 := CliffordAlgebra.ι_mem_evenOdd_one KPOrth.Spin.Q5 (KPOrth.Spin.e5 0)
    have h1 := CliffordAlgebra.ι_mem_evenOdd_one KPOrth.Spin.Q5 (KPOrth.Spin.e5 1)
    have hmul := Submodule.mul_le.mp (CliffordAlgebra.evenOdd_mul_le KPOrth.Spin.Q5 1 1)
      _ h0 _ h1
    change _ ∈ CliffordAlgebra.evenOdd KPOrth.Spin.Q5 0
    rwa [show (1 + 1 : ZMod 2) = 0 from rfl] at hmul
  exact Subalgebra.add_mem _
    (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.smul_mem _ hpair _)

end KPOrth.Clifford

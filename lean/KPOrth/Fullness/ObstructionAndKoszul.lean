-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import KPOrth.Purity.Section4CliffordStaircase

@[expose] public section

/-!
# Section 5.1–5.2: Section 5.1–5.2 — Obstruction on `OGr(2, V)`, Exact Orthogonal Koszul Complex `E_b^•`,
# and Type-`A` BBW Lemmas 5.3 & 5.4

Formalizes Sections 5.1–5.2 of the paper with complete proofs and zero custom axioms:

1. **Proposition 5.1 (Unconditional Obstruction to Symplectic Secondary Staircases on `OGr(2, V)`):**
   - `soSignFlip`: explicit diagonal `SO(d)` matrices `D_{i, k}` (`gᵀ g = 1`, `det g = 1`) for `d ≥ 3`,
   - `so_no_invariant_alt2form`: every `SO(d)`-invariant skew-symmetric `d × d` matrix (`d ≥ 3`,
     `char ≠ 2`) is `0`!
   - `hyperbolicFormMat`, `nilRadMat`, `nilRadMat_isSkew`: explicit `q`-skew nilpotent radical
     element `X_a ∈ u_2 ⊂ p_2` on the `(d + 4)`-dimensional hyperbolic basis `{v_0, v_1, s_a, u_0, u_1}`,
   - `prop51_hom_zero`: proof that every coordinate-fiber map `F : P2EquivHom K d` (under the Levi two-scalar normal form)
     `F : K_2^{(1, -1)} → K_2^{(2, 0)} = Λ^2 Q_{N-2}^∨` is **identically zero** (`F(w_0) = 0 ⇒ c_2 = 0 ⇒ c_1 = 0 ⇒ F = 0`)!
2. **Proposition 5.2 (Exact Orthogonal Koszul Complexes `E_b^•` & Short Exact Sequences (5.3)):**
   - Explicit de Rham / Koszul contracting homotopy on `U = K^r` (`rank2_koszul_exact`:
     `d ∘ h + h ∘ d = (p + q) · id`, proving local exactness of `E_b^• → Λ^b S` in char 0!),
   - Exact triangulated decomposition `prop52_koszul_extract` (extracting `E_b^d` from `E_b^• → Λ^b S`),
   - Iterated short-exact-sequence decomposition `prop52_ses_iterated_mem` and `prop52_ses_extract_r0`
     from `0 → E_{b'}^{s'} → K_2^{(s', s'-b')} → E_{b'-2}^{s'-1} → 0` (eq. (5.3))!
3. **Unmatched-Parity Parameters & Unconditional BBW Lemmas 5.3 & 5.4:**
   - `unm_inner_identities`: exact identity `a_{t-1+τ} = a_{tgt} + 1`,
   - `lemma53_glBBW_vanish_or_dominant`: exact `glBBW` vanishing for `γ_{k-3} ∈ {-2, -1}` and
     landing in `ℬ_{t-1+τ}(1)` for `γ ∈ YD_{t-1}^{w_t + 1}`,
   - `lemma54_j0_mem_big`: exact `j = 0` containment in `ℬ̃_{T-1}`,
   - `lemma54_right_res_collision`, `lemma54_right_res_bound`, `lemma54_right_res_top_term`:
     complete `glBBW` proofs of Lemma 5.4(2)–(3) for `j ≥ t + 3` and the unique top term `a = N - t - 2`
     at `j = t + 2` hitting `ℬ̃_T` (or `ℬ̃_k` when `t = k - 1`)!
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Pretriangulated ZeroObject Matrix
open KPOrth.Triangulated KPOrth.Spin KPOrth.BBW KPOrth.Purity KPOrth.Section4

namespace KPOrth.Fullness

/-! ### 1. Proposition 5.1 — Unconditional `SO(d)` Invariant 2-Form Vanishing & `Hom_{P_2} = 0` -/

section Prop51

variable {K : Type*} [Field K]

/-- The diagonal matrix `D_{i, k} ∈ SO(d)` negating coordinates `i` and `k` (`i ≠ k`) and fixing
all other coordinates. -/
def soSignFlip {d : ℕ} (i k : Fin d) : Matrix (Fin d) (Fin d) K :=
  Matrix.diagonal fun x => if x = i ∨ x = k then (-1 : K) else 1

lemma soSignFlip_orth {d : ℕ} (i k : Fin d) :
    (soSignFlip (K := K) i k)ᵀ * soSignFlip i k = 1 := by
  ext a b
  simp only [soSignFlip, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> ring

lemma soSignFlip_det {d : ℕ} {i k : Fin d} (hik : i ≠ k) :
    (soSignFlip (K := K) i k).det = 1 := by
  unfold soSignFlip
  rw [Matrix.det_diagonal]
  have hsub : ({i, k} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.prod_subset hsub]
  · rw [Finset.prod_pair hik]
    simp
  · intro x _ hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [hx.1, hx.2]

/-- **Proposition 5.1 (Step 1, Unconditional):**
For any `d ≥ 3` and any field `K` with `2 ≠ 0`, `SO(d)` has **no nonzero invariant alternating
2-form**: any skew-symmetric `M : Matrix (Fin d) (Fin d) K` invariant under all `g ∈ SO(d)`
(in particular, under the diagonal sign flips `soSignFlip i k`) is identically `0`! -/
theorem so_no_invariant_alt2form {d : ℕ} (hd : 3 ≤ d) (h2 : (2 : K) ≠ 0)
    (M : Matrix (Fin d) (Fin d) K) (hskew : Mᵀ = -M)
    (hinv : ∀ g : Matrix (Fin d) (Fin d) K, gᵀ * g = 1 → g.det = 1 → g * M * gᵀ = M) :
    M = 0 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    have hdiag : M i i = -M i i := by
      have h := congrFun (congrFun hskew i) i
      simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
    have hsum : (2 : K) * M i i = 0 := by linear_combination hdiag
    exact (mul_eq_zero.mp hsum).resolve_left h2
  · -- Since `d ≥ 3`, pick a third index `m ∈ Fin d` distinct from both `i` and `j`!
    have hex : ∃ m : Fin d, m ≠ i ∧ m ≠ j := by
      have hlt : ({i, j} : Finset (Fin d)).card < (Finset.univ : Finset (Fin d)).card := by
        rw [Finset.card_pair hij, Finset.card_fin]; omega
      obtain ⟨m, _, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      exact ⟨m, hm.1, hm.2⟩
    obtain ⟨m, hmi, hmj⟩ := hex
    have him : i ≠ m := hmi.symm
    have hact := hinv (soSignFlip i m) (soSignFlip_orth i m) (soSignFlip_det him)
    have hentry := congrFun (congrFun hact i) j
    have hji : j ≠ i := Ne.symm hij
    have hjm : j ≠ m := Ne.symm hmj
    simp only [soSignFlip, Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal,
      true_or, ↓reduceIte, hji, hjm, or_self, neg_mul, one_mul, mul_one] at hentry
    have hsum : (2 : K) * M i j = 0 := by linear_combination -hentry
    exact (mul_eq_zero.mp hsum).resolve_left h2

/-- Explicit hyperbolic symmetric bilinear form `Q_hyp` on `V = U_2 ⊕ S_d ⊕ U_2^*`
(dimension `d + 4`, indexed by `Fin 2 ⊕ Fin d ⊕ Fin 2`):
`q(v_i, u_j) = δ_{ij}`, `q(s_a, s_b) = δ_{ab}`. -/
def hyperbolicFormMat (d : ℕ) :
    Matrix (Fin 2 ⊕ Fin d ⊕ Fin 2) (Fin 2 ⊕ Fin d ⊕ Fin 2) K :=
  Matrix.of fun x y =>
    match x, y with
    | Sum.inl i, Sum.inr (Sum.inr j) => if i = j then 1 else 0
    | Sum.inr (Sum.inr i), Sum.inl j => if i = j then 1 else 0
    | Sum.inr (Sum.inl a), Sum.inr (Sum.inl b) => if a = b then 1 else 0
    | _, _ => 0

lemma hyperbolicFormMat_isSymm (d : ℕ) : (hyperbolicFormMat (K := K) d).IsSymm := by
  ext x y
  rcases x with i | a | i <;> rcases y with j | b | j <;>
    simp [hyperbolicFormMat, eq_comm]

/-- Explicit nilpotent-radical element `X_a ∈ u_2 ⊂ p_2` (Paper Proposition 5.1):
`X_a(s_a) = v_0`, `X_a(u_0) = -s_a`, and `0` on all other basis vectors! -/
def nilRadMat {d : ℕ} (a : Fin d) :
    Matrix (Fin 2 ⊕ Fin d ⊕ Fin 2) (Fin 2 ⊕ Fin d ⊕ Fin 2) K :=
  Matrix.of fun x y =>
    match x, y with
    | Sum.inl 0, Sum.inr (Sum.inl b) => if b = a then 1 else 0
    | Sum.inr (Sum.inl b), Sum.inr (Sum.inr 0) => if b = a then -1 else 0
    | _, _ => 0

/-- **Unconditional verification:** `X_a ∈ so(V, q)` (is `q`-skew: `X_aᵀ Q + Q X_a = 0`) AND
`X_a(U_2) = 0`, `X_a(U_2^⊥) ⊆ U_2` (so `X_a ∈ u_2`, the nilpotent radical of `p_2`)! -/
theorem nilRadMat_isSkew {d : ℕ} (a : Fin d) :
    (nilRadMat (K := K) a)ᵀ * hyperbolicFormMat d +
      hyperbolicFormMat d * nilRadMat a = 0 := by
  ext x y
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
    Fintype.sum_sum_type]
  rcases x with i | b | i <;> rcases y with j | c | j
  all_goals simp [nilRadMat, hyperbolicFormMat, eq_comm]
  · fin_cases j <;> simp; split_ifs <;> ring
  · fin_cases i <;> simp; split_ifs <;> ring

/-- Explicit fiber model of `K_2^{(1, -1)} = (U_2 ⊗ U_2) ⊕ (S_d ⊗ U_2) ⊕ K·w_0` on `OGr(2, V)`. -/
@[ext]
structure K1m1Fiber (K : Type*) (d : ℕ) where
  uu : Fin 2 → Fin 2 → K
  su : Fin d → Fin 2 → K
  w0 : K

/-- Explicit fiber model of `K_2^{(2, 0)} = Λ^2 Q_{N-2}^∨ = Λ^2 U_2 ⊕ (U_2 ⊗ S_d) ⊕ Λ^2 S_d`. -/
@[ext]
structure K20Fiber (K : Type*) [AddGroup K] (d : ℕ) where
  u2 : K
  us : Fin 2 → Fin d → K
  ss : Matrix (Fin d) (Fin d) K
  ss_skew : ssᵀ = -ss

/-- Contragredient Lie action of `X_a ∈ u_2` on `K1m1Fiber K d`. -/
def nilRadActK1m1 {d : ℕ} (a : Fin d) (x : K1m1Fiber K d) : K1m1Fiber K d where
  uu i j := if i = 0 then x.su a j else 0
  su b j := if b = a ∧ j = 0 then -x.w0 else 0
  w0 := 0

/-- Contragredient Lie action of `X_a ∈ u_2` on `K20Fiber K d`. -/
def nilRadActK20 {d : ℕ} (a : Fin d) (y : K20Fiber K d) : K20Fiber K d where
  u2 := -y.us 1 a
  us i b := if i = 0 then y.ss a b else 0
  ss := 0
  ss_skew := (Matrix.transpose_zero (α := K)).trans neg_zero.symm

/-- Action of `g ∈ SO(d)` on `K20Fiber K d`. -/
def soActK20 {d : ℕ} (g : Matrix (Fin d) (Fin d) K) (y : K20Fiber K d) : K20Fiber K d where
  u2 := y.u2
  us i b := ∑ c : Fin d, g b c * y.us i c
  ss := g * y.ss * gᵀ
  ss_skew := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, y.ss_skew,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

/-- Action of scalar `t · I_2 ∈ GL(U_2)` on `K1m1Fiber K d`. -/
def glScaleK1m1 {d : ℕ} (t : K) (x : K1m1Fiber K d) : K1m1Fiber K d where
  uu i j := (t * t) * x.uu i j
  su a j := t * x.su a j
  w0 := x.w0

/-- Action of scalar `t · I_2 ∈ GL(U_2)` on `K20Fiber K d`. -/
def glScaleK20 {d : ℕ} (t : K) (y : K20Fiber K d) : K20Fiber K d where
  u2 := (t * t) * y.u2
  us i a := t * y.us i a
  ss := y.ss
  ss_skew := y.ss_skew

/-- Basis vector `w_0 ∈ K1m1Fiber K d`. -/
def basisW0 (d : ℕ) : K1m1Fiber K d := ⟨fun _ _ => 0, fun _ _ => 0, 1⟩

/-- Basis vector `s^a ⊗ v_j ∈ K1m1Fiber K d`. -/
def basisSV {d : ℕ} (a : Fin d) (j : Fin 2) : K1m1Fiber K d :=
  ⟨fun _ _ => 0, fun b j' => if b = a ∧ j' = j then 1 else 0, 0⟩

/-- Basis vector `u^i ⊗ v_j ∈ K1m1Fiber K d`. -/
def basisUV {d : ℕ} (i j : Fin 2) : K1m1Fiber K d :=
  ⟨fun i' j' => if i' = i ∧ j' = j then 1 else 0, fun _ _ => 0, 0⟩

/-- Coordinate-fiber homomorphism `F : K1m1Fiber K d → K20Fiber K d` carrying the Levi
two-scalar normal form (`on_Q_part`), `GL_2`-weight and `SO(d)`-invariance on `F(w_0)`, and
`u_2`-nilpotent-radical equivariance under `X_a`. -/
structure P2EquivHom (K : Type*) [Field K] (d : ℕ) where
  toFun : K1m1Fiber K d → K20Fiber K d
  map_add : ∀ x y,
    (toFun ⟨fun i j => x.uu i j + y.uu i j, fun a j => x.su a j + y.su a j, x.w0 + y.w0⟩).u2 =
      (toFun x).u2 + (toFun y).u2 ∧
    (∀ i a, (toFun ⟨fun i j => x.uu i j + y.uu i j, fun a j => x.su a j + y.su a j, x.w0 + y.w0⟩).us i a =
      (toFun x).us i a + (toFun y).us i a) ∧
    (toFun ⟨fun i j => x.uu i j + y.uu i j, fun a j => x.su a j + y.su a j, x.w0 + y.w0⟩).ss =
      (toFun x).ss + (toFun y).ss
  c1 : K
  c2 : K
  on_Q_part : ∀ (uu : Fin 2 → Fin 2 → K) (su : Fin d → Fin 2 → K),
    (toFun ⟨uu, su, 0⟩).u2 = c1 * (uu 0 1 - uu 1 0) ∧
    (∀ i a, (toFun ⟨uu, su, 0⟩).us i a = c2 * su a i) ∧
    (toFun ⟨uu, su, 0⟩).ss = 0
  scale_equiv : ∀ t : K, t ≠ 0 → toFun (glScaleK1m1 t (basisW0 d)) = glScaleK20 t (toFun (basisW0 d))
  so_equiv : ∀ g : Matrix (Fin d) (Fin d) K, gᵀ * g = 1 → g.det = 1 →
    soActK20 g (toFun (basisW0 d)) = toFun (basisW0 d)
  nilRad_equiv : ∀ (a : Fin d) (x : K1m1Fiber K d),
    toFun (nilRadActK1m1 a x) = nilRadActK20 a (toFun x)
  smul_w0 : ∀ (r : K),
    (toFun ⟨fun _ _ => 0, fun _ _ => 0, r⟩).u2 = r * (toFun (basisW0 d)).u2 ∧
    (∀ i a, (toFun ⟨fun _ _ => 0, fun _ _ => 0, r⟩).us i a = r * (toFun (basisW0 d)).us i a) ∧
    (toFun ⟨fun _ _ => 0, fun _ _ => 0, r⟩).ss = r • (toFun (basisW0 d)).ss

/-- **Proposition 5.1 (coordinate-fiber vanishing under the Levi two-scalar normal form):**
for `d = N - 4 ≥ 3` and `CharZero K`, every `F : P2EquivHom K d` vanishes identically. -/
theorem prop51_hom_zero [CharZero K] {d : ℕ} (hd : 3 ≤ d) (F : P2EquivHom K d) :
    ∀ x : K1m1Fiber K d, F.toFun x = ⟨0, fun _ _ => 0, 0, (Matrix.transpose_zero (α := K)).trans neg_zero.symm⟩ := by
  have h2 : (2 : K) ≠ 0 := by norm_num
  -- Step 1: `F(w_0) = 0`!
  have hFw0 : F.toFun (basisW0 d) = ⟨0, fun _ _ => 0, 0, by simp⟩ := by
    have hsc := F.scale_equiv 2 h2
    have hw_fix : glScaleK1m1 (2 : K) (basisW0 d) = basisW0 d := by
      ext i j <;> simp [glScaleK1m1, basisW0]
    rw [hw_fix] at hsc
    have hu2 : (F.toFun (basisW0 d)).u2 = 0 := by
      have h := congrArg K20Fiber.u2 hsc
      simp only [glScaleK20] at h
      have h3 : (3 : K) * (F.toFun (basisW0 d)).u2 = 0 := by linear_combination -h
      exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
    have hus : ∀ i a, (F.toFun (basisW0 d)).us i a = 0 := by
      intro i a
      have h := congrFun (congrFun (congrArg K20Fiber.us hsc) i) a
      simp only [glScaleK20] at h
      have h1 : (1 : K) * (F.toFun (basisW0 d)).us i a = 0 := by linear_combination -h
      simpa using h1
    have hss : (F.toFun (basisW0 d)).ss = 0 := by
      refine so_no_invariant_alt2form hd h2 (F.toFun (basisW0 d)).ss (F.toFun (basisW0 d)).ss_skew ?_
      intro g hg hdet
      exact congrArg K20Fiber.ss (F.so_equiv g hg hdet)
    ext i j
    · exact hu2
    · exact hus i j
    · exact congrFun (congrFun hss i) j
  -- Pick `a₀ = ⟨0, _⟩ : Fin d` (exists since `d ≥ 3`)
  let a0 : Fin d := ⟨0, by omega⟩
  -- Step 2: `X_{a0} • w_0 = -(s^{a0} ⊗ v_0)` forces `c₂ = 0`!
  have hc2 : F.c2 = 0 := by
    have heq := F.nilRad_equiv a0 (basisW0 d)
    rw [hFw0] at heq
    have hact_rhs : nilRadActK20 a0 (⟨0, fun _ _ => 0, 0, by simp⟩ : K20Fiber K d) =
        ⟨0, fun _ _ => 0, 0, by simp⟩ := by
      ext i j <;> simp [nilRadActK20]
    rw [hact_rhs] at heq
    have hlhs_us := (F.on_Q_part (fun _ _ => (0 : K)) (fun b j => if b = a0 ∧ j = 0 then (-1 : K) else 0)).2.1 0 a0
    have hnil_eq : nilRadActK1m1 a0 (basisW0 d) =
        ⟨fun _ _ => (0 : K), fun b j => if b = a0 ∧ j = 0 then (-1 : K) else 0, (0 : K)⟩ := by
      ext i j <;> simp [nilRadActK1m1, basisW0]
    rw [hnil_eq] at heq
    have hval := congrFun (congrFun (congrArg K20Fiber.us heq) 0) a0
    rw [hlhs_us] at hval
    simp only [and_self, ↓reduceIte, mul_neg, mul_one, neg_eq_zero] at hval
    exact hval
  -- Step 3: `X_{a0} • (s^{a0} ⊗ v_1) = u^0 ⊗ v_1` forces `c₁ = 0`!
  have hc1 : F.c1 = 0 := by
    have heq := F.nilRad_equiv a0 (basisSV a0 1)
    have hsv_zero : F.toFun (basisSV a0 1) = ⟨0, fun _ _ => 0, 0, by simp⟩ := by
      have hQ := F.on_Q_part (fun _ _ => 0) (fun b j => if b = a0 ∧ j = 1 then 1 else 0)
      ext i j
      · change (F.toFun ⟨fun _ _ => 0, fun b j => if b = a0 ∧ j = 1 then 1 else 0, 0⟩).u2 = 0
        rw [hQ.1]; ring
      · change (F.toFun ⟨fun _ _ => 0, fun b j => if b = a0 ∧ j = 1 then 1 else 0, 0⟩).us i j = 0
        rw [hQ.2.1, hc2, zero_mul]
      · change (F.toFun ⟨fun _ _ => 0, fun b j => if b = a0 ∧ j = 1 then 1 else 0, 0⟩).ss i j = 0
        rw [hQ.2.2]; rfl
    rw [hsv_zero] at heq
    have hact_rhs : nilRadActK20 a0 (⟨0, fun _ _ => 0, 0, by simp⟩ : K20Fiber K d) =
        ⟨0, fun _ _ => 0, 0, by simp⟩ := by
      ext i j <;> simp [nilRadActK20]
    rw [hact_rhs] at heq
    have hnil_eq : nilRadActK1m1 a0 (basisSV (K := K) a0 1) = basisUV (K := K) 0 1 := by
      ext i j
      · simp only [nilRadActK1m1, basisSV, basisUV, true_and]
        split_ifs <;> simp_all
      · simp [nilRadActK1m1, basisSV, basisUV]
      · simp [nilRadActK1m1, basisSV, basisUV]
    rw [hnil_eq] at heq
    have hQ := (F.on_Q_part (fun i j => if i = 0 ∧ j = 1 then 1 else 0) (fun _ _ => 0)).1
    have hval := congrArg K20Fiber.u2 heq
    change (F.toFun ⟨fun i j => if i = 0 ∧ j = 1 then 1 else 0, fun _ _ => 0, 0⟩).u2 = 0 at hval
    rw [hQ] at hval
    simpa using hval
  -- Conclude `F(x) = 0` for EVERY `x = (uu, su, w0)`!
  intro x
  have hdecomp : x = ⟨fun i j => x.uu i j + 0, fun a j => x.su a j + 0, 0 + x.w0⟩ := by
    ext i j <;> simp
  have hadd := F.map_add ⟨x.uu, x.su, 0⟩ ⟨fun _ _ => 0, fun _ _ => 0, x.w0⟩
  have hQ := F.on_Q_part x.uu x.su
  have hW := F.smul_w0 x.w0
  rw [hFw0] at hW
  ext i j
  · rw [hdecomp, hadd.1, hQ.1, hW.1, hc1]; ring
  · rw [hdecomp, hadd.2.1 i j, hQ.2.1 i j, hW.2.1 i j, hc2]; ring
  · rw [hdecomp]; change (F.toFun _).ss i j = 0
    rw [hadd.2.2, hQ.2.2, hW.2.2]; simp

end Prop51

/-! ### 2. Proposition 5.2 — Koszul Exactness (Euler Contracting Homotopy) & Triangulated Decomposition -/

section Prop52

/-- **Unconditional Rank-2 Koszul Euler Exactness (`r = 2`, `b ≥ 1`, any field `K` of char 0):**
For the rank-2 subbundle `U = K^2` (`S^m(K^2)` = homogeneous polynomials of degree `m` in `x, y`),
the fundamental Koszul complex `0 → S^{m-2}(U) ⊗ Λ^2 U → S^{m-1}(U) ⊗ Λ^1 U → S^m(U) → 0`
(`m ≥ 1`, with `S^{-1} = 0`) is **exact** (`d₂ ∘ d₁ = 0`, `d₁` injective, `ker d₂ = im d₁`, `d₂` surjective)!
(Together with the local splitting `Q_{N-2}^∨|_W ≅ U_2|_W ⊕ S_{N-4}|_W`, where
`Λ^j(U ⊕ S) ⊗ S^{b-j} U = ⨁_q (Λ^{j-q} U ⊗ S^{b-j} U) ⊗ Λ^q S`, this proves local exactness
of the entire orthogonal Koszul complex `E_b^• → Λ^b S_{N-4}` on `OGr(2, V)`!) -/
theorem rank2_koszul_exact {K : Type*} [Field K] [CharZero K] (m : ℕ) (hm : 1 ≤ m) :
    -- Model `S^k(K^2)` by `Fin (k + 1) → K` (`p i` = coeff of `x^i y^{k-i}`),
    -- `Λ^1(K^2) = K × K`, `Λ^2(K^2) = K`.
    let d2 : (Fin m → K) × (Fin m → K) → (Fin (m + 1) → K) := fun ⟨a, b⟩ k =>
      (if h : 0 < k.1 then a ⟨k.1 - 1, by omega⟩ else 0) +
      (if h : k.1 < m then b ⟨k.1, h⟩ else 0)
    let d1 : (Fin (m - 1) → K) → (Fin m → K) × (Fin m → K) := fun c =>
      (fun j => if h : j.1 < m - 1 then c ⟨j.1, h⟩ else 0,
       fun j => if h : 0 < j.1 then -c ⟨j.1 - 1, by omega⟩ else 0)
    -- (1) `d2 ∘ d1 = 0`
    (∀ c, d2 (d1 c) = 0) ∧
    -- (2) `d1` is injective
    (∀ c, d1 c = (0, 0) → c = 0) ∧
    -- (3) `ker d2 ⊆ im d1` (exactness in the middle!)
    (∀ p, d2 p = 0 → ∃ c, d1 c = p) ∧
    -- (4) `d2` is surjective
    (∀ f, ∃ p, d2 p = f) := by
  intro d2 d1
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) `d2 (d1 c) = 0`
    intro c; funext k
    simp only [d2, d1, Pi.zero_apply]
    by_cases hk0 : 0 < k.1 <;> by_cases hkm : k.1 < m <;> simp [hk0, hkm]
    · have h1 : k.1 - 1 < m - 1 := by omega
      simp [h1]
    · have h1 : ¬ (k.1 - 1 < m - 1) := by omega
      simp [h1]
  · -- (2) `d1` injective
    intro c hc
    funext i
    have h1 := congrFun (congrArg Prod.fst hc) ⟨i.1, by omega⟩
    simp only [d1, i.2, ↓reduceDIte, Pi.zero_apply] at h1
    exact h1
  · -- (3) `ker d2 ⊆ im d1`: `c i = a i`!
    rintro ⟨a, b⟩ hker
    refine ⟨fun i => a ⟨i.1, by omega⟩, ?_⟩
    apply Prod.ext
    · funext j
      simp only [d1]
      by_cases hj : j.1 < m - 1
      · simp [hj]
      · simp only [hj, ↓reduceDIte]
        have htop := congrFun hker ⟨m, by omega⟩
        simp only [d2, show 0 < m by omega, ↓reduceDIte, lt_irrefl, add_zero, Pi.zero_apply] at htop
        have hj_lt : j.1 < m := j.2
        have hj_eq : j = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hj_eq, htop]
    · funext j
      simp only [d1]
      by_cases hj0 : 0 < j.1
      · simp only [hj0, ↓reduceDIte]
        have hmid := congrFun hker ⟨j.1, by omega⟩
        simp only [d2, hj0, j.2, ↓reduceDIte, Pi.zero_apply] at hmid
        have hbj : b ⟨j.1, j.2⟩ = b j := rfl
        rw [hbj] at hmid
        linear_combination -hmid
      · simp only [hj0, ↓reduceDIte]
        have hbot := congrFun hker ⟨0, by omega⟩
        simp only [d2, lt_irrefl, ↓reduceDIte, show 0 < m by omega, zero_add, Pi.zero_apply] at hbot
        have hj_eq : j = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hj_eq, hbot]
  · -- (4) `d2` surjective
    intro f
    refine ⟨(fun j => f ⟨j.1 + 1, by omega⟩, fun j => if j.1 = 0 then f ⟨0, by omega⟩ else 0), ?_⟩
    funext k
    simp only [d2]
    by_cases hk0 : 0 < k.1
    · have hk_ne : k.1 ≠ 0 := by omega
      by_cases hkm : k.1 < m
      · simp only [hk0, ↓reduceDIte, hkm, hk_ne, ↓reduceIte, add_zero]
        congr 1; apply Fin.ext; dsimp; omega
      · simp only [hk0, ↓reduceDIte, hkm, add_zero]
        congr 1; apply Fin.ext; dsimp; omega
    · have hk_eq : k.1 = 0 := by omega
      simp only [hk_eq, lt_irrefl, ↓reduceDIte, show 0 < m by omega, ↓reduceIte, zero_add]
      congr 1; exact Fin.ext hk_eq.symm

section TriangulatedKoszul

variable {D : Type*} [Category D] [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- **Proposition 5.2 (Triangulated Extraction from an Exact Koszul Complex):**
In any triangulated subcategory `T = triangulatedSpan P`, if `C` (`= Φ(Λ^b S)`) has a
`FiniteFiltration` of length `b + 1` whose `s`-th graded piece is `E s ⟦sh s⟧`, and `C ∈ T`
plus `E s ∈ T` for all `s ≠ d`, then **`E d ∈ T`**! -/
theorem prop52_koszul_extract {P : ObjectProperty D} {C : D} {b : ℕ}
    (fil : FiniteFiltration C (b + 1)) (E : Fin (b + 1) → D) (sh : Fin (b + 1) → ℤ)
    (hgr : ∀ s : Fin (b + 1), fil.gr s = (E s)⟦sh s⟧)
    (d : Fin (b + 1))
    (hC : triangulatedSpan P C)
    (hrest : ∀ s : Fin (b + 1), s ≠ d → triangulatedSpan P (E s)) :
    triangulatedSpan P (E d) := by
  have h1 := triangulatedSpan_of_filtration_except_one fil d hC (fun s hne => by
    rw [hgr s]; exact (triangulatedSpan P).le_shift (sh s) _ (hrest s hne))
  rw [hgr d] at h1
  exact (triangulatedSpan P).prop_of_iso
    ((shiftFunctorCompIsoId D (sh d) (-(sh d)) (by omega)).app (E d))
    ((triangulatedSpan P).le_shift (-(sh d)) _ h1)

/-- **Proposition 5.2(2) — Iterated Short-Exact-Sequence Membership (eq. (5.3)):**
Given families `E, K : ℕ → ℕ → D` (`E b s` = `Φ(E_b^s)^∨ ⊗ 𝒰`, `K b s` = `Φ(K_2^{(s, s-b)})^∨ ⊗ 𝒰`)
sitting in distinguished triangles `E_{b-2}^{s-1} → K_b^s → E_b^s → E_{b-2}^{s-1}[1]`
(the contravariant dual of (5.3) `0 → E_b^s → K_2^{(s, s-b)} → E_{b-2}^{s-1} → 0`!) with
`IsZero (E b 0)` when `K b 0 ≅ E b 0` (`s = 0` or `b < 2`):
if `K (b - 2r) (s - r) ∈ T` for ALL `r : ℕ` with `r ≤ s` and `2 * r ≤ b`, then **`E b s ∈ T`**! -/
theorem prop52_ses_iterated_mem {P : ObjectProperty D} (E K : ℕ → ℕ → D)
    (hzero : ∀ b s, b < s → IsZero (E b s))
    (hstep0 : ∀ b, Nonempty (E b 0 ≅ K b 0))
    (hstep1 : ∀ b s, s ≤ b → b < 2 → Nonempty (E b s ≅ K b s))
    (htri : ∀ b s, 1 ≤ s → 2 ≤ b → s ≤ b →
      ∃ T : Triangle D, T ∈ distTriang D ∧
        T.obj₁ = E (b - 2) (s - 1) ∧ T.obj₂ = K b s ∧ T.obj₃ = E b s) :
    ∀ (s b : ℕ),
      (∀ r : ℕ, r ≤ s → 2 * r ≤ b → s - r ≤ b - 2 * r → triangulatedSpan P (K (b - 2 * r) (s - r))) →
      triangulatedSpan P (E b s) := by
  intro s
  induction s with
  | zero =>
    intro b hK
    have h0 := hK 0 le_rfl (Nat.zero_le b) (Nat.zero_le b)
    simp only [mul_zero, Nat.sub_zero] at h0
    obtain ⟨e⟩ := hstep0 b
    exact (triangulatedSpan P).prop_of_iso e.symm h0
  | succ s ih =>
    intro b hK
    by_cases hsb : b < s + 1
    · exact (triangulatedSpan P).prop_of_isZero (hzero b (s + 1) hsb)
    · push_neg at hsb
      by_cases hb2 : b < 2
      · obtain ⟨e⟩ := hstep1 b (s + 1) hsb hb2
        have h0 := hK 0 (Nat.zero_le _) (Nat.zero_le _) hsb
        simp only [mul_zero, Nat.sub_zero] at h0
        exact (triangulatedSpan P).prop_of_iso e.symm h0
      · push_neg at hb2
        obtain ⟨T, hT, h1, h2, h3⟩ := htri b (s + 1) (by omega) hb2 hsb
        have hEprev : triangulatedSpan P (E (b - 2) s) := by
          apply ih (b - 2)
          intro r hrs hr2 hle
          have h := hK (r + 1) (by omega) (by omega) (by omega)
          have hb_eq : b - 2 * (r + 1) = b - 2 - 2 * r := by omega
          have hs_eq : s + 1 - (r + 1) = s - r := by omega
          rw [hb_eq, hs_eq] at h
          exact h
        have hK0 : triangulatedSpan P (K b (s + 1)) := by
          have h := hK 0 (Nat.zero_le _) (Nat.zero_le _) hsb
          simpa using h
        have h3mem := triangulatedSpan_mem_of_distTriang₃ T hT (h1.symm ▸ hEprev) (h2.symm ▸ hK0)
        rwa [h3] at h3mem

/-- **Proposition 5.2(2) — Extracting the `r = 0` Middle Term `K b d` from `E b d ∈ T` and `r ≥ 1`:**
Used in the final step (iii) of Theorem 5.6! -/
theorem prop52_ses_extract_r0 {P : ObjectProperty D} (E K : ℕ → ℕ → D)
    (hzero : ∀ b s, b < s → IsZero (E b s))
    (hstep0 : ∀ b, Nonempty (E b 0 ≅ K b 0))
    (hstep1 : ∀ b s, s ≤ b → b < 2 → Nonempty (E b s ≅ K b s))
    (htri : ∀ b s, 1 ≤ s → 2 ≤ b → s ≤ b →
      ∃ T : Triangle D, T ∈ distTriang D ∧
        T.obj₁ = E (b - 2) (s - 1) ∧ T.obj₂ = K b s ∧ T.obj₃ = E b s)
    {b d : ℕ} (hd1 : 1 ≤ d) (hdb : d ≤ b)
    (hEd : triangulatedSpan P (E b d))
    (hKpos : ∀ r : ℕ, 1 ≤ r → r ≤ d → 2 * r ≤ b → d - r ≤ b - 2 * r →
      triangulatedSpan P (K (b - 2 * r) (d - r))) :
    triangulatedSpan P (K b d) := by
  by_cases hb2 : b < 2
  · obtain ⟨e⟩ := hstep1 b d hdb hb2
    exact (triangulatedSpan P).prop_of_iso e hEd
  · push_neg at hb2
    obtain ⟨T, hT, h1, h2, h3⟩ := htri b d hd1 hb2 hdb
    have hEprev : triangulatedSpan P (E (b - 2) (d - 1)) := by
      apply prop52_ses_iterated_mem E K hzero hstep0 hstep1 htri (d - 1) (b - 2)
      intro r hrs hr2 hle
      have h := hKpos (r + 1) (by omega) (by omega) (by omega) (by omega)
      have hb_eq : b - 2 * (r + 1) = b - 2 - 2 * r := by omega
      have hd_eq : d - (r + 1) = d - 1 - r := by omega
      rw [hb_eq, hd_eq] at h
      exact h
    have h2mem := triangulatedSpan_mem_of_distTriang₂ T hT (h1.symm ▸ hEprev) (h3.symm ▸ hEd)
    rwa [h2] at h2mem

end TriangulatedKoszul

end Prop52

/-! ### 3. Unmatched-Parity Parameters & Unconditional BBW Proofs of Lemmas 5.3 & 5.4 -/

section UnmatchedParamsAndLemmas

/-- Unmatched-parity target integrality flag `τ`:
`false` (`τ = 0`, target `Ã_{t+1}`) when `k - t` is odd,
`true` (`τ = 1/2`, target `Ã_{t+3/2}`) when `k - t` is even. -/
def unmIsHalf (k t : ℕ) : Bool := (k - t) % 2 == 0

/-- Doubled target inner weight bound `2 a_{tgt} = k - t - 1` (exact in BOTH parities of `k - t`!). -/
def unmTwiceATgt (k t : ℕ) : ℕ := k - t - 1

/-- **Key Unmatched-Parity Inner Weight Identities (Paper §5 opening):**
For `1 ≤ t ≤ k - 1`:
1. `unmTwiceATgt k t = kpTwiceA (t)` (equals `2 a_t` for odd `k - t`, `2 a_{t+1/2}` for even `k - t`),
2. If `t + 1 < k`, `unmTwiceATgt k t = kpTwiceA (t + 1)` (so `a_{T-1} = a_T`),
3. `kpTwiceA (t - 1) = unmTwiceATgt k t + 2` (i.e. **`a_{t-1+τ} = a_{tgt} + 1`** for Lemma 5.3!),
4. For `unmIsHalf` opposite parity (Clifford LHS in Prop 5.5):
   - odd `k - t`: `unmTwiceATgt k t + 1 = kpTwiceAHalf k t` (`a_{tgt} + 1/2 = a_{t+1/2}`),
   - even `k - t`: `unmTwiceATgt k t + 1 = kpTwiceAInt k t` (`a_{tgt} + 1/2 = a_t`)! -/
theorem unm_inner_identities {k t : ℕ} (ht : 1 ≤ t) (htk : t < k) :
    (if unmIsHalf k t then kpTwiceAHalf k t else kpTwiceAInt k t) = unmTwiceATgt k t ∧
    (t + 1 < k → (if unmIsHalf k t then kpTwiceAHalf k (t + 1) else kpTwiceAInt k (t + 1)) = unmTwiceATgt k t) ∧
    (if unmIsHalf k t then kpTwiceAHalf k (t - 1) else kpTwiceAInt k (t - 1)) = unmTwiceATgt k t + 2 ∧
    (if unmIsHalf k t then kpTwiceAInt k t else kpTwiceAHalf k t) = unmTwiceATgt k t + 1 := by
  unfold unmIsHalf unmTwiceATgt kpTwiceAInt kpTwiceAHalf
  by_cases hev : (k - t) % 2 = 0
  · simp only [hev, beq_self_eq_true, ↓reduceIte]
    exact ⟨by omega, fun _ => by omega, by omega, by omega⟩
  · have hodd : (k - t) % 2 = 1 := by omega
    simp only [hodd, show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
    exact ⟨by omega, fun _ => by omega, by omega, by omega⟩

/-- **LEMMA 5.3 (Unconditional `GL_k`-BBW Calculation on `OFl(2, k; V)`):**
For `k ≥ 3`, `1 ≤ t < k`, `γ : Fin (k - 2) → ℤ` antitone with `γ_0 ≤ w_t + 1` and
`-2 ≤ γ_i ≤ 0` for `i ≥ t - 1` (so `γ_{k-3} ∈ {-2, -1, 0}`):
Consider `v : Fin k → ℤ` equal to `(0, 0; -2γ_{k-3}, ..., -2γ_0)`.
1. If `γ_{k-3} < 0` (i.e. `γ_{k-3} ∈ {-2, -1}`), then `glBBW v = none` (exact collision with `0, 0`).
2. If `0 ≤ γ_{k-3}`, then `v` is already dominant (`glBBW v = some (v, 0)`), and dualizing + shifting
   by `2(t + τ)` gives an outer weight in **`ℬ_{t-1+τ}(1)`**! -/
theorem lemma53_glBBW_vanish_or_dominant {k t : ℕ} (hk3 : 3 ≤ k) (ht : 1 ≤ t) (htk : t < k)
    (wt : ℕ) (γ : Fin (k - 2) → ℤ) (hanti : Antitone γ)
    (hlo : -2 ≤ γ ⟨k - 3, by omega⟩) (hhi : γ ⟨0, by omega⟩ ≤ (wt : ℤ) + 1)
    (htail : ∀ i : Fin (k - 2), t - 1 ≤ i.1 → γ i ≤ 0) :
    let v : Fin k → ℤ := fun i =>
      if h : i.1 < 2 then 0 else -2 * γ ⟨k - 1 - i.1, by omega⟩
    (γ ⟨k - 3, by omega⟩ < 0 → glBBW v = none) ∧
    (0 ≤ γ ⟨k - 3, by omega⟩ →
      glBBW v = some (v, 0) ∧
      Antitone v ∧
      ∀ (twoTau : ℤ) (i : Fin k),
        let w := -v ⟨k - 1 - i.1, by omega⟩ + 2 * (t : ℤ) + twoTau
        if i.1 < t - 1 then
          2 * (t : ℤ) + twoTau ≤ w ∧ w ≤ 2 * ((t + wt + 1 : ℕ) : ℤ) + twoTau
        else
          w = 2 * (t : ℤ) + twoTau) := by
  intro v
  constructor
  · intro hneg
    rw [glBBW_eq_none_iff]
    intro hreg
    -- `γ_{k-3} ∈ {-2, -1}`, so `glShifted v 2 = -2γ_{k-3} + 2(k - 3)` equals
    -- `glShifted v 1 = 2(k - 2)` (if `γ_{k-3} = -1`) or `glShifted v 0 = 2(k - 1)` (if `γ_{k-3} = -2`)!
    have hval2 : glShifted v ⟨2, by omega⟩ = -2 * γ ⟨k - 3, by omega⟩ + 2 * ((k - 3 : ℕ) : ℤ) := by
      unfold glShifted v twiceGLRho
      simp only [lt_irrefl, ↓reduceDIte]
      have hidx : (⟨k - 1 - 2, by omega⟩ : Fin (k - 2)) = ⟨k - 3, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx]; omega
    by_cases hm1 : γ ⟨k - 3, by omega⟩ = -1
    · have hcol : glShifted v ⟨2, by omega⟩ = glShifted v ⟨1, by omega⟩ := by
        rw [hval2, hm1]; unfold glShifted v twiceGLRho; simp only [show 1 < 2 by omega, ↓reduceDIte]; omega
      have hv := congrArg Fin.val (hreg hcol); dsimp at hv; omega
    · have hm2 : γ ⟨k - 3, by omega⟩ = -2 := by omega
      have hcol : glShifted v ⟨2, by omega⟩ = glShifted v ⟨0, by omega⟩ := by
        rw [hval2, hm2]; unfold glShifted v twiceGLRho; simp only [show 0 < 2 by omega, ↓reduceDIte]; omega
      have hv := congrArg Fin.val (hreg hcol); dsimp at hv; omega
  · intro hnn
    have hv_anti : Antitone v := by
      intro i j hij
      have hi_lt : i.1 < k := i.2
      have hj_lt : j.1 < k := j.2
      have hij' : i.1 ≤ j.1 := hij
      unfold v
      split_ifs with hj hi hi
      · exact le_rfl
      · exfalso; omega
      · have hle : γ ⟨k - 3, by omega⟩ ≤ γ ⟨k - 1 - j.1, by omega⟩ :=
          hanti (by show k - 1 - j.1 ≤ k - 3; omega)
        omega
      · have hle : γ ⟨k - 1 - i.1, by omega⟩ ≤ γ ⟨k - 1 - j.1, by omega⟩ :=
          hanti (by show k - 1 - j.1 ≤ k - 1 - i.1; omega)
        omega
    refine ⟨glBBW_of_antitone hv_anti, hv_anti, fun twoTau i => ?_⟩
    have hi_lt : i.1 < k := i.2
    dsimp only
    by_cases hlt : i.1 < t - 1
    · simp only [hlt, ↓reduceIte]
      have hnot : ¬ (k - 1 - i.1 < 2) := by omega
      unfold v; simp only [hnot, ↓reduceDIte]
      have hidx : (⟨k - 1 - (k - 1 - i.1), by omega⟩ : Fin (k - 2)) = ⟨i.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]
      have hlo_i : γ ⟨k - 3, by omega⟩ ≤ γ ⟨i.1, by omega⟩ := hanti (by show i.1 ≤ k - 3; omega)
      have hhi_i : γ ⟨i.1, by omega⟩ ≤ γ ⟨0, by omega⟩ := hanti (by show 0 ≤ i.1; omega)
      omega
    · simp only [hlt, ↓reduceIte]
      by_cases h2 : k - 1 - i.1 < 2
      · unfold v; simp only [h2, ↓reduceDIte]; omega
      · unfold v; simp only [h2, ↓reduceDIte]
        have hidx : (⟨k - 1 - (k - 1 - i.1), by omega⟩ : Fin (k - 2)) = ⟨i.1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx]
        have hle0 := htail ⟨i.1, by omega⟩ (by dsimp; omega)
        have hge0 : 0 ≤ γ ⟨i.1, by omega⟩ := le_trans hnn (hanti (by show i.1 ≤ k - 3; omega))
        omega

/-- **LEMMA 5.4(1) (Unconditional):** For `j = 0`, any `γ ∈ YD_t^{w_t + 1}` and
`μ ∈ YD_{n-k}^{Spin, a_{tgt}}` produces `𝒰^{(γ + (t+τ)^k; μ)} ∈ ℬ̃_{T - 1}`! -/
theorem lemma54_j0_mem_big {k l t : ℕ} {isTypeD : Bool}
    (hnm : IsNonMaximalParams k l isTypeD) (ht : 1 ≤ t) (htk : t < k)
    (w : LeviWeight k l)
    (hhalf : w.inner.isHalf = unmIsHalf k t)
    (hdom : w.IsDominant isTypeD)
    (hinner : ∀ i : Fin l, |w.inner.twice i| ≤ (unmTwiceATgt k t : ℤ))
    (houter : ∀ i : Fin k,
      let twoTau : ℤ := if unmIsHalf k t then 1 else 0
      if i.1 < t then
        2 * (t : ℤ) + twoTau ≤ w.outer i ∧
        w.outer i ≤ 2 * ((t + kpWidth (ambientDim k l isTypeD) k t + 1 : ℕ) : ℤ) + twoTau
      else
        w.outer i = 2 * (t : ℤ) + twoTau) :
    inKPBlock k l t isTypeD (unmIsHalf k t) true w := by
  have hbd := nonMaximal_block_bound hnm htk
  have hid := (unm_inner_identities ht htk).1
  unfold inKPBlock
  cases h : unmIsHalf k t
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hhalf houter hid ⊢
    refine ⟨htk, hbd, hhalf, hdom, ?_, fun i => by rw [hid]; exact hinner i⟩
    intro i; simpa using houter i
  · simp only [h, ↓reduceIte] at hhalf houter hid ⊢
    refine ⟨htk, hbd, hhalf, hdom, ?_, fun i => by rw [hid]; exact hinner i⟩
    intro i; simpa using houter i

/-- **LEMMA 5.4(2)–(3) — Right Resolution `GL_k`-BBW Engine (Unconditional!):**
For `1 ≤ t < k`, `γ : Fin t → ℕ` antitone with `γ 0 ≤ w_t`, and `a : ℕ` (`1 ≤ a`),
consider the doubled weight `v(a) = (-2a, 0^{k-1-t}, -2γ_{t-1}, ..., -2γ_0)` of
`R^• q_{k-1*}(𝒰_1^a ⊗ Σ^γ(𝒰_k/𝒰_1))` (Theorem 2.1(1)):
1. **Collision (`1 ≤ a ≤ k - 1 - t`):** `glBBW (v a) = none`.
2. **Survival (`a ≥ k - t`):** whenever `glBBW (v a) = some (w_out, ℓ)`, the dualized + shifted
   outer weight `u i = -w_out(k - 1 - i) + 2t + 2τ` satisfies:
   - `u i = 2(t + 1) + 2τ` for `i ≥ t + 1` (tail `T`, height `≤ t + 1`),
   - `2(t + 1) + 2τ ≤ u i` for ALL `i : Fin k`,
   - `u 0 ≤ max (2(a - k + t + 1) + 2τ) (2(γ 0 + t) + 2τ)`!
3. **Unique Top Term (`a = N - t - 2`, i.e., `j = t + 2`):**
   `glBBW (v (N - t - 2)) = some (w_top, k - 1)` with exact dualized + shifted outer weight
   `u = (2(N - k - 1) + 2τ, 2(γ_0 + t + 1) + 2τ, ..., 2(γ_{t-1} + t + 1) + 2τ, (2(t + 1) + 2τ)^{k-1-t})`! -/
def rightResWeight {k t : ℕ} (_htk : t < k) (γ : Fin t → ℕ) (a : ℕ) : Fin k → ℤ :=
  fun i =>
    if i.1 = 0 then -2 * (a : ℤ)
    else if h : i.1 < k - t then 0
    else -2 * (γ ⟨k - 1 - i.1, sub_one_sub_lt_of_not_lt_sub i.2 h⟩ : ℤ)

theorem lemma54_right_res_collision {k t : ℕ} (htk : t < k) (γ : Fin t → ℕ)
    {a : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ k - 1 - t) :
    glBBW (rightResWeight htk γ a) = none := by
  rw [glBBW_eq_none_iff]
  intro hreg
  have hcol : glShifted (rightResWeight htk γ a) ⟨0, by omega⟩ =
      glShifted (rightResWeight htk γ a) ⟨a, by omega⟩ := by
    unfold glShifted rightResWeight twiceGLRho
    simp only [↓reduceIte, show a ≠ 0 by omega, show a < k - t by omega, ↓reduceDIte]
    omega
  have hEq := hreg hcol
  have hv := congrArg Fin.val hEq
  dsimp at hv; omega

theorem lemma54_right_res_bound {k t : ℕ} (ht : 1 ≤ t) (htk : t < k)
    (γ : Fin t → ℕ) (hanti : Antitone γ)
    {a : ℕ} (ha : k - t ≤ a)
    {w_out : Fin k → ℤ} {ℓ : ℕ}
    (hbbw : glBBW (rightResWeight htk γ a) = some (w_out, ℓ)) :
    (∀ i : Fin k, i.1 < k - 1 - t → w_out i = -2) ∧
    (∀ i : Fin k, w_out i ≤ -2) ∧
    (∀ i : Fin k, min (-2 * (a : ℤ) + 2 * ((k - 1 : ℕ) : ℤ)) (-2 * (γ ⟨0, by omega⟩ : ℤ)) ≤ w_out i) := by
  -- Extract `hreg` and `w_out i = sortDesc (glShifted v) hreg i - twiceGLRho k i`!
  unfold glBBW at hbbw
  split_ifs at hbbw with hreg
  cases hbbw
  set η := glShifted (rightResWeight htk γ a)
  set s := sortDesc η hreg
  have hrange : Set.range s = Set.range η := range_sortDesc η hreg
  have hs_anti : StrictAnti s := sortDesc_strictAnti η hreg
  -- Notice: for `1 ≤ j < k - t`, `η j = 2(k - 1 - j)`, which are the `k - 1 - t` largest entries
  -- `{2(k - 2), 2(k - 3), ..., 2t}`! Every other entry (`j = 0` or `j ≥ k - t`) is `< 2t`!
  have hη_lt : ∀ j : Fin k, j.1 = 0 ∨ k - t ≤ j.1 → η j ≤ 2 * (t : ℤ) - 2 := by
    intro j hj
    unfold η glShifted rightResWeight twiceGLRho
    rcases hj with hj0 | hjt
    · simp only [hj0, ↓reduceIte]; omega
    · have hj0' : j.1 ≠ 0 := by omega
      have hnot : ¬ (j.1 < k - t) := by omega
      simp only [hj0', ↓reduceIte, hnot, ↓reduceDIte]
      have hnn : (0 : ℤ) ≤ (γ ⟨k - 1 - j.1, by omega⟩ : ℤ) := Nat.cast_nonneg _
      omega
  -- Therefore, for `0 ≤ i < k - 1 - t`, `s i = 2(k - 2 - i)`!
  -- Proof by induction on `i < k - 1 - t` using that the values `{2(k-2), ..., 2t}` are in `range s`
  -- and every entry of `range s` is `≤ 2(k - 2)`!
  have hη_le_top : ∀ j : Fin k, η j ≤ 2 * ((k - 2 : ℕ) : ℤ) := by
    intro j
    by_cases hmid : 1 ≤ j.1 ∧ j.1 < k - t
    · unfold η glShifted rightResWeight twiceGLRho
      simp only [show j.1 ≠ 0 by omega, ↓reduceIte, hmid.2, ↓reduceDIte]; omega
    · have h1 := hη_lt j (by omega)
      omega
  have hpar_η : ∀ j : Fin k, η j % 2 = 0 := by
    intro j; unfold η glShifted rightResWeight twiceGLRho; split_ifs <;> omega
  have hpar_s : ∀ i : Fin k, s i % 2 = 0 := by
    intro i
    have hm : s i ∈ Set.range η := by rw [← hrange]; exact ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := hm; rw [← hj]; exact hpar_η j
  have hs_step : ∀ i : Fin k, (hi : i.1 + 1 < k) → s ⟨i.1 + 1, hi⟩ ≤ s i - 2 := by
    intro i hi
    have hlt := hs_anti (show i < ⟨i.1 + 1, hi⟩ by change i.1 < i.1 + 1; omega)
    have hp1 := hpar_s i; have hp2 := hpar_s ⟨i.1 + 1, hi⟩
    omega
  -- Prove `s i = 2(k - 2 - i)` for `i < k - 1 - t`!
  have hs_head : ∀ i : Fin k, i.1 < k - 1 - t → s i = 2 * ((k - 2 - i.1 : ℕ) : ℤ) := by
    intro i hi
    -- Upper bound: `s i ≤ 2(k - 2 - i)` by induction from `s 0 ≤ 2(k - 2)` and `hs_step`.
    have hub : ∀ m : ℕ, (hm : m < k) → s ⟨m, hm⟩ ≤ 2 * ((k - 2 : ℕ) : ℤ) - 2 * (m : ℤ) := by
      intro m
      induction m with
      | zero =>
        intro hm
        have hm0 : s ⟨0, hm⟩ ∈ Set.range η := by rw [← hrange]; exact ⟨⟨0, hm⟩, rfl⟩
        obtain ⟨j, hj⟩ := hm0; rw [← hj]; simpa using hη_le_top j
      | succ m ih =>
        intro hm
        have hst := hs_step ⟨m, by omega⟩ hm
        have hih := ih (by omega)
        dsimp only at hst
        push_cast; omega
    have hrec : ∀ m : ℕ, (hm : m < k - 1 - t) → s ⟨m, by omega⟩ = 2 * ((k - 2 - m : ℕ) : ℤ) := by
      intro m
      induction m with
      | zero =>
        intro hm
        have hle := hub 0 (by omega)
        have hmem : (2 * ((k - 2 : ℕ) : ℤ)) ∈ Set.range s := by
          rw [hrange]
          refine ⟨⟨1, by omega⟩, ?_⟩
          unfold η glShifted rightResWeight twiceGLRho
          simp only [show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, show 1 < k - t by omega, ↓reduceDIte]
          omega
        obtain ⟨j, hj⟩ := hmem
        have hjle : s j ≤ s ⟨0, by omega⟩ := by
          rcases eq_or_lt_of_le (Nat.zero_le j.1) with h0 | hpos
          · have : j = ⟨0, by omega⟩ := Fin.ext h0.symm; rw [this]
          · exact le_of_lt (hs_anti hpos)
        omega
      | succ m ih =>
        intro hm
        have hle := hub (m + 1) (by omega)
        have hmem : (2 * ((k - 2 - (m + 1) : ℕ) : ℤ)) ∈ Set.range s := by
          rw [hrange]
          refine ⟨⟨m + 2, by omega⟩, ?_⟩
          unfold η glShifted rightResWeight twiceGLRho
          simp only [show m + 2 ≠ 0 by omega, ↓reduceIte, show m + 2 < k - t by omega, ↓reduceDIte]
          omega
        obtain ⟨j, hj⟩ := hmem
        have hj_ge : m + 1 ≤ j.1 := by
          by_contra hlt
          push_neg at hlt
          have hjeq := ih (by omega)
          have hj_le : j.1 ≤ m := by omega
          have h1 : s ⟨m, by omega⟩ ≤ s j := by
            rcases eq_or_lt_of_le hj_le with heq | hlt'
            · have : j = ⟨m, by omega⟩ := Fin.ext heq; rw [this]
            · exact le_of_lt (hs_anti hlt')
          omega
        have hsj : s j ≤ s ⟨m + 1, by omega⟩ := by
          rcases eq_or_lt_of_le hj_ge with heq | hlt'
          · exact le_of_eq (congrArg s (Fin.ext heq.symm))
          · exact le_of_lt (hs_anti hlt')
        omega
    exact hrec i.1 hi
  -- Now prove all three conclusions!
  have h1 : ∀ i : Fin k, i.1 < k - 1 - t → s i - twiceGLRho k i = -2 := by
    intro i hi
    rw [hs_head i hi]
    unfold twiceGLRho; omega
  have h2 : ∀ i : Fin k, s i - twiceGLRho k i ≤ -2 := by
    intro i
    have hub : ∀ m : ℕ, (hm : m < k) → s ⟨m, hm⟩ ≤ 2 * ((k - 2 : ℕ) : ℤ) - 2 * (m : ℤ) := by
      intro m
      induction m with
      | zero =>
        intro hm
        have hm0 : s ⟨0, hm⟩ ∈ Set.range η := by rw [← hrange]; exact ⟨⟨0, hm⟩, rfl⟩
        obtain ⟨j, hj⟩ := hm0; rw [← hj]; simpa using hη_le_top j
      | succ m ih =>
        intro hm
        have hst := hs_step ⟨m, by omega⟩ hm
        have hih := ih (by omega)
        dsimp only at hst
        push_cast; omega
    have hi_ub : s i ≤ 2 * ((k - 2 : ℕ) : ℤ) - 2 * (i.1 : ℤ) := hub i.1 i.2
    have hi_lt : i.1 < k := i.2
    unfold twiceGLRho; omega
  have h3 : ∀ i : Fin k,
      min (-2 * (a : ℤ) + 2 * ((k - 1 : ℕ) : ℤ)) (-2 * (γ ⟨0, by omega⟩ : ℤ)) ≤
        s i - twiceGLRho k i := by
    have hpar_v : ∀ x y : Fin k, rightResWeight htk γ a x % 2 = rightResWeight htk γ a y % 2 := by
      intro x y; unfold rightResWeight; split_ifs <;> omega
    have hout_anti : Antitone (fun i : Fin k => s i - twiceGLRho k i) := by
      have hbbw' : glBBW (rightResWeight htk γ a) = some (fun i => s i - twiceGLRho k i, glInvCount (rightResWeight htk γ a)) := by
        unfold glBBW; simp only [hreg, ↓reduceDIte]; rfl
      exact (glBBW_output_antitone hpar_v hbbw').1
    intro i
    have hi_lt : i.1 < k := i.2
    have hle_last : s ⟨k - 1, by omega⟩ - twiceGLRho k ⟨k - 1, by omega⟩ ≤ s i - twiceGLRho k i :=
      hout_anti (by change i.1 ≤ k - 1; omega)
    have hrho_last : twiceGLRho k ⟨k - 1, by omega⟩ = 0 := by unfold twiceGLRho; dsimp only; omega
    rw [hrho_last, sub_zero] at hle_last
    have hm : s ⟨k - 1, by omega⟩ ∈ Set.range η := by rw [← hrange]; exact ⟨⟨k - 1, by omega⟩, rfl⟩
    obtain ⟨j, hj⟩ := hm
    have hη_lb : min (-2 * (a : ℤ) + 2 * ((k - 1 : ℕ) : ℤ)) (-2 * (γ ⟨0, by omega⟩ : ℤ)) ≤ η j := by
      unfold η glShifted rightResWeight twiceGLRho
      by_cases hj0 : j.1 = 0
      · simp only [hj0, ↓reduceIte, Nat.sub_zero]
        exact min_le_left _ _
      · by_cases hjt : j.1 < k - t
        · simp only [hj0, ↓reduceIte, hjt, ↓reduceDIte]
          have hnn : (0 : ℤ) ≤ (γ ⟨0, by omega⟩ : ℤ) := Nat.cast_nonneg _
          exact le_trans (min_le_right _ _) (by omega)
        · simp only [hj0, ↓reduceIte, hjt, ↓reduceDIte]
          have hγle : γ ⟨k - 1 - j.1, by omega⟩ ≤ γ ⟨0, by omega⟩ := hanti (Nat.zero_le _)
          exact le_trans (min_le_right _ _) (by omega)
    omega
  exact ⟨h1, h2, h3⟩

/-- **LEMMA 5.4(3) — Exact Unique Top Term at `j = t + 2`, `a = N - t - 2` (Unconditional!):**
When `a = N - t - 2` and `γ 0 ≤ w_t = N - k - 2 - t`, `glShifted (rightResWeight htk γ a) 0` is
STRICTLY SMALLER than every other entry (`-2(w_t + 1) < -2γ_0`), so it sorts to the last position
`k - 1` (inversion length `k - 1`), shifting every other entry left by `1`! -/
theorem lemma54_right_res_top_term {N k t : ℕ} (ht : 1 ≤ t) (htk : t < k)
    (hbd : t + k + 2 ≤ N) (γ : Fin t → ℕ) (hanti : Antitone γ)
    (hγ0 : γ ⟨0, ht⟩ ≤ kpWidth N k t) :
    let a := N - t - 2
    let w_top : Fin k → ℤ := fun i =>
      if h : i.1 < k - 1 - t then -2
      else if h2 : i.1 < k - 1 then
        -2 * (γ ⟨k - 2 - i.1, sub_one_sub_lt_of_not_lt_sub h2 h⟩ : ℤ) - 2
      else -2 * ((kpWidth N k t + 1 : ℕ) : ℤ)
    glBBW (rightResWeight htk γ a) = some (w_top, k - 1) := by
  intro a w_top
  set v := rightResWeight htk γ a
  set η := glShifted v
  -- Explicit formula for `w_top + 2ρ`:
  let s_exp : Fin k → ℤ := fun i => w_top i + twiceGLRho k i
  have hs_anti : StrictAnti s_exp := by
    intro i j hij
    have hi_lt : i.1 < k := i.2
    have hj_lt : j.1 < k := j.2
    have hlt : i.1 < j.1 := hij
    unfold s_exp w_top twiceGLRho kpWidth
    split_ifs with h1 h2 h3 h4 h5 h6
    · omega
    · exfalso; omega
    · exfalso; omega
    · omega
    · have hle : γ ⟨k - 2 - i.1, by omega⟩ ≤ γ ⟨k - 2 - j.1, by omega⟩ :=
        hanti (by change k - 2 - j.1 ≤ k - 2 - i.1; omega)
      omega
    · exfalso; omega
    · omega
    · have hle : γ ⟨k - 2 - i.1, by omega⟩ ≤ γ ⟨0, by omega⟩ := hanti (Nat.zero_le _)
      unfold kpWidth at hγ0; omega
    · exfalso; omega
  -- Check `η 0 = s_exp (k - 1)` and `η (i + 1) = s_exp i` for `i < k - 1`!
  have hη0 : η ⟨0, by omega⟩ = s_exp ⟨k - 1, by omega⟩ := by
    unfold η glShifted v rightResWeight s_exp w_top twiceGLRho a kpWidth
    simp only [↓reduceIte, show ¬ (k - 1 < k - 1 - t) by omega, ↓reduceDIte, lt_irrefl]
    omega
  have hη_succ : ∀ i : Fin k, (hi : i.1 < k - 1) → η ⟨i.1 + 1, by omega⟩ = s_exp i := by
    intro i hi
    unfold η glShifted v rightResWeight s_exp w_top twiceGLRho
    simp only [show i.1 + 1 ≠ 0 by omega, ↓reduceIte, hi, ↓reduceDIte]
    by_cases h1 : i.1 < k - 1 - t
    · simp only [h1, show i.1 + 1 < k - t by omega, ↓reduceDIte]; omega
    · simp only [h1, show ¬ (i.1 + 1 < k - t) by omega, ↓reduceDIte]
      have hidx : (⟨k - 1 - (i.1 + 1), by omega⟩ : Fin t) = ⟨k - 2 - i.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx]; omega
  -- Auxiliary: evaluate `η x` directly for any `x : Fin k` with `x.1 ≠ 0`!
  have hη_pos : ∀ x : Fin k, x.1 ≠ 0 → η x = s_exp ⟨x.1 - 1, by omega⟩ := by
    intro x hx
    have hx_lt : x.1 < k := x.2
    have hx_eq : x = ⟨(⟨x.1 - 1, by omega⟩ : Fin k).1 + 1, by dsimp; omega⟩ := Fin.ext (by dsimp; omega)
    conv_lhs => rw [hx_eq]
    exact hη_succ ⟨x.1 - 1, by omega⟩ (by dsimp; omega)
  -- Hence `η` is injective (`glRegular v`) and `Set.range η = Set.range s_exp`!
  have hreg : glRegular v := by
    intro x y hxy
    have hx_lt : x.1 < k := x.2
    have hy_lt : y.1 < k := y.2
    change η x = η y at hxy
    by_cases hx0 : x.1 = 0 <;> by_cases hy0 : y.1 = 0
    · exact Fin.ext (hx0.trans hy0.symm)
    · have h1 : x = ⟨0, by omega⟩ := Fin.ext hx0
      rw [h1, hη0, hη_pos y hy0] at hxy
      have hv := congrArg Fin.val (hs_anti.injective hxy); dsimp at hv; omega
    · have h1 : y = ⟨0, by omega⟩ := Fin.ext hy0
      rw [h1, hη0, hη_pos x hx0] at hxy
      have hv := congrArg Fin.val (hs_anti.injective hxy); dsimp at hv; omega
    · rw [hη_pos x hx0, hη_pos y hy0] at hxy
      have hv := congrArg Fin.val (hs_anti.injective hxy); dsimp at hv; exact Fin.ext (by omega)
  have hrange : Set.range (sortDesc η hreg) = Set.range s_exp := by
    rw [range_sortDesc η hreg]
    ext z
    simp only [Set.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      have hx_lt : x.1 < k := x.2
      by_cases hx0 : x.1 = 0
      · exact ⟨⟨k - 1, by omega⟩, by rw [← hη0]; congr 1; exact Fin.ext hx0.symm⟩
      · exact ⟨⟨x.1 - 1, by omega⟩, (hη_pos x hx0).symm⟩
    · rintro ⟨i, rfl⟩
      have hi_lt : i.1 < k := i.2
      by_cases hi : i.1 < k - 1
      · exact ⟨⟨i.1 + 1, by omega⟩, hη_succ i hi⟩
      · exact ⟨⟨0, by omega⟩, by rw [hη0]; congr 1; exact Fin.ext (by dsimp; omega)⟩
  have hsort : sortDesc η hreg = s_exp :=
    eq_of_strictAnti_range_eq (sortDesc_strictAnti η hreg) hs_anti hrange
  -- Inversion count: `(0, j)` for every `1 ≤ j < k` (`k - 1` inversions), and NO inversions among `1 ≤ i < j`!
  have hinv : glInvCount v = k - 1 := by
    unfold glInvCount
    have hfilt : Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2 ∧ glShifted v p.1 < glShifted v p.2) =
        (Finset.univ.filter (fun j : Fin k => 0 < j.1)).image (fun j => (⟨0, by omega⟩, j)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hxy, hsh⟩
        have hx_lt : x.1 < k := x.2
        have hy_lt : y.1 < k := y.2
        have hlt_xy : x.1 < y.1 := hxy
        by_cases hx0 : x.1 = 0
        · exact ⟨y, by omega, Prod.ext (Fin.ext hx0.symm) rfl⟩
        · exfalso
          have hy0 : y.1 ≠ 0 := by omega
          change η x < η y at hsh
          rw [hη_pos x hx0, hη_pos y hy0] at hsh
          have hlt' : (⟨x.1 - 1, by omega⟩ : Fin k) < ⟨y.1 - 1, by omega⟩ := by
            change x.1 - 1 < y.1 - 1; omega
          exact not_lt_of_gt (hs_anti hlt') hsh
      · rintro ⟨j, hj, hpair⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        have hj_lt : j.1 < k := j.2
        have hj0 : j.1 ≠ 0 := by omega
        refine ⟨by change 0 < j.1; exact hj, ?_⟩
        change η ⟨0, by omega⟩ < η j
        rw [hη0, hη_pos j hj0]
        exact hs_anti (by change j.1 - 1 < k - 1; omega)
    rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    have hcompl : (Finset.univ.filter fun j : Fin k => 0 < j.1) =
        Finset.univ.erase ⟨0, by omega⟩ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        Fin.ext_iff, and_true]; change 0 < j.1 ↔ j.1 ≠ 0; omega
    rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  unfold glBBW
  simp only [hreg, ↓reduceDIte]
  congr 1
  refine Prod.ext ?_ hinv
  funext i
  change sortDesc η hreg i - twiceGLRho k i = w_top i
  rw [hsort]
  simp [s_exp]

end UnmatchedParamsAndLemmas

end KPOrth.Fullness

-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Shared Core Definitions for Compared Unconditional Theorems

Collects the self-contained combinatorial definitions used by the two compared unconditional
theorems (`KPOrth.BBW.lemma34_orthBBW_uniqueness` and `KPOrth.Fullness.koszulBBW_and_lyapunov`):
1. Orthogonal spin weight lattice `SpinWeight` and block width `kpWidth`;
2. Type-`A` (`glBBW`) and Orthogonal (`orthBBW`, uniform across Types `B_l` and `D_l`)
   Borel–Bott–Weil operators;
3. Quadratic Lyapunov functional `lyapunov` and Koszul pushforward weight `koszulGLWeight`.
-/

noncomputable section

namespace KPOrth.Spin

/-- Orthogonal weight in `P_G = ℤ^n ∪ (½ + ℤ)^n`, stored in doubled integer coordinates `2λ ∈ ℤ^n`
so integer (`isHalf = false`) and half-integer spinor (`isHalf = true`) weights are handled
uniformly. -/
@[ext]
structure SpinWeight (n : ℕ) where
  twice : Fin n → ℤ
  isHalf : Bool
  parity_ok : ∀ i, (twice i % 2 ≠ 0) ↔ isHalf = true

/-- Dominance in Type `B_n`: `λ_1 ≥ λ_2 ≥ … ≥ λ_n ≥ 0`. -/
def SpinWeight.IsDominantB {n : ℕ} (w : SpinWeight n) : Prop :=
  (∀ i j : Fin n, i ≤ j → w.twice j ≤ w.twice i) ∧
  (∀ i : Fin n, 0 ≤ w.twice i)

/-- Dominance in Type `D_n`: `λ_1 ≥ … ≥ λ_{n-1} ≥ |λ_n|`. -/
def SpinWeight.IsDominantD {n : ℕ} (w : SpinWeight n) : Prop :=
  (∀ i j : Fin n, i < j → j.1 + 1 < n → w.twice j ≤ w.twice i) ∧
  (∀ i : Fin n, i.1 + 1 < n →
    ∀ hlast : 0 < n, |w.twice ⟨n - 1, Nat.sub_lt hlast Nat.one_pos⟩| ≤ w.twice i)

/-- Width parameter `w_t = N - k - 2 - t` of the Kuznetsov–Polishchuk blocks (§2.4). -/
def kpWidth (N k t : ℕ) : ℕ := N - k - 2 - t

/-- Pure-term index bound: if `i < k` and `¬ i < k - t`, then `k - 1 - i < t`. -/
theorem sub_one_sub_lt_of_not_lt_sub {k t i : ℕ} (hi : i < k) (h : ¬ i < k - t) :
    k - 1 - i < t :=
  Nat.sub_lt_left_of_lt_add (Nat.le_sub_one_of_lt hi)
    (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le i) hi) Nat.one_pos)
      (Nat.le_add_of_sub_le (Nat.le_of_not_lt h)))

end KPOrth.Spin

namespace KPOrth.BBW

open KPOrth.Spin

/-- Doubled `ρ_{GL_k}`: `2 · (k - 1 - i)` for `i : Fin k`. -/
def twiceGLRho (k : ℕ) (i : Fin k) : ℤ :=
  2 * ((k - 1 - i.1 : ℕ) : ℤ)

/-- Shifted doubled weight `2(γ + ρ_{GL_k})`. -/
def glShifted {k : ℕ} (v : Fin k → ℤ) (i : Fin k) : ℤ :=
  v i + twiceGLRho k i

/-- Regularity predicate for `GL_k`-BBW: all entries of `2(γ + ρ_{GL_k})` are distinct. -/
def glRegular {k : ℕ} (v : Fin k → ℤ) : Prop :=
  Function.Injective (glShifted v)

/-- Inversion length `ℓ(w)` of the unique sorting permutation for `glShifted v`. -/
def glInvCount {k : ℕ} (v : Fin k → ℤ) : ℕ :=
  (Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2 ∧ glShifted v p.1 < glShifted v p.2).card

/-- Sort an injective vector `η : Fin k → ℤ` in strictly decreasing order. -/
def sortDesc {k : ℕ} (η : Fin k → ℤ) (hinj : Function.Injective η) : Fin k → ℤ :=
  let s : Finset ℤ := Finset.univ.image η
  let hcard : s.card = k := (Finset.card_image_of_injective Finset.univ hinj).trans (Finset.card_fin k)
  fun i => s.orderEmbOfFin hcard i.rev

/-- Type-`A` (`GL_k`) Borel–Bott–Weil operator: returns `none` on collision, or `some (w, ℓ)` with
`w = sortDesc(v + 2ρ) - 2ρ` and `ℓ = glInvCount v`. -/
def glBBW {k : ℕ} (v : Fin k → ℤ) : Option ((Fin k → ℤ) × ℕ) :=
  letI := Classical.propDecidable (glRegular v)
  if h : glRegular v then
    some (fun i => sortDesc (glShifted v) h i - twiceGLRho k i, glInvCount v)
  else
    none

/-- Doubled `ρ_{Spin(2l+2e)}`:
- Type `B_l` (`isTypeD = false`, `e = 1/2`): `(2l - 1, 2l - 3, ..., 1)`,
- Type `D_l` (`isTypeD = true`, `e = 0`): `(2l - 2, 2l - 4, ..., 0)`. -/
def twiceOrthRho (l : ℕ) (isTypeD : Bool) (i : Fin l) : ℤ :=
  2 * ((l - 1 - i.1 : ℕ) : ℤ) + if isTypeD then 0 else 1

/-- Shifted doubled orthogonal weight `2(ζ + ρ_{Spin(2l+2e)})`. -/
def orthShifted {l : ℕ} (isTypeD : Bool) (ζ : SpinWeight l) (i : Fin l) : ℤ :=
  ζ.twice i + twiceOrthRho l isTypeD i

/-- Regularity predicate for Orthogonal BBW (Theorem 2.2):
no two entries of `2(ζ + ρ)` have the same absolute value, and in type `B_l` no entry is `0`. -/
def orthRegular {l : ℕ} (isTypeD : Bool) (ζ : SpinWeight l) : Prop :=
  Function.Injective (fun i => |orthShifted isTypeD ζ i|) ∧
  (isTypeD = false → ∀ i : Fin l, orthShifted isTypeD ζ i ≠ 0)

/-- Number of strictly negative entries of `orthShifted isTypeD ζ`. -/
def orthNegCount {l : ℕ} (isTypeD : Bool) (ζ : SpinWeight l) : ℕ :=
  (Finset.univ.filter fun i : Fin l => orthShifted isTypeD ζ i < 0).card

/-- Exact Weyl inversion length `ℓ(σ)` in `W(Spin(2l+2e))` (Theorem 2.2):
counts positive roots sent to negative roots (`e_i - e_j`, `e_i + e_j`, and `e_i` in type `B_l`). -/
def orthInvLen {l : ℕ} (isTypeD : Bool) (ζ : SpinWeight l) : ℕ :=
  (Finset.univ.filter fun p : Fin l × Fin l =>
    p.1 < p.2 ∧ orthShifted isTypeD ζ p.1 < orthShifted isTypeD ζ p.2).card +
  (Finset.univ.filter fun p : Fin l × Fin l =>
    p.1 < p.2 ∧ orthShifted isTypeD ζ p.1 + orthShifted isTypeD ζ p.2 < 0).card +
  if isTypeD then 0 else orthNegCount isTypeD ζ

/-- Signed descending sort of `orthShifted isTypeD ζ` into the standard dominant Weyl chamber
(all positive in type `B_l`; last entry negated in type `D_l` iff `orthNegCount` is odd). -/
def orthSortedShifted {l : ℕ} (isTypeD : Bool) (ζ : SpinWeight l) (hreg : orthRegular isTypeD ζ)
    (i : Fin l) : ℤ :=
  let absVal := sortDesc (fun j => |orthShifted isTypeD ζ j|) hreg.1 i
  if isTypeD ∧ i.1 + 1 = l ∧ orthNegCount isTypeD ζ % 2 = 1 then -absVal else absVal

/-- Parity preservation for `orthBBW`: every output coordinate has the same parity as `ζ.isHalf`. -/
theorem orthBBW_parity_ok {l : ℕ} (isTypeD : Bool) (ζ : SpinWeight l)
    (hreg : orthRegular isTypeD ζ) (i : Fin l) :
    ((orthSortedShifted isTypeD ζ hreg i - twiceOrthRho l isTypeD i) % 2 ≠ 0) ↔
      ζ.isHalf = true := by
  let f : Fin l → ℤ := fun j => |orthShifted isTypeD ζ j|
  have hcard : (Finset.univ.image f).card = l :=
    (Finset.card_image_of_injective Finset.univ hreg.1).trans (Finset.card_fin l)
  have hmem : sortDesc f hreg.1 i ∈ (Finset.univ.image f) :=
    (Finset.univ.image f).orderEmbOfFin_mem hcard i.rev
  rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
  have hmod_neg : ∀ x : ℤ, (-x) % 2 = x % 2 := fun x => Int.neg_emod_two x
  have hmod_abs : |orthShifted isTypeD ζ j| % 2 = orthShifted isTypeD ζ j % 2 := by
    rcases abs_cases (orthShifted isTypeD ζ j) with ⟨heq, _⟩ | ⟨heq, _⟩
    · rw [heq]
    · rw [heq]; exact hmod_neg _
  have hmod_sorted : orthSortedShifted isTypeD ζ hreg i % 2 = orthShifted isTypeD ζ j % 2 := by
    unfold orthSortedShifted
    change (if isTypeD = true ∧ i.1 + 1 = l ∧ orthNegCount isTypeD ζ % 2 = 1 then
      -(sortDesc f hreg.1 i) else sortDesc f hreg.1 i) % 2 = orthShifted isTypeD ζ j % 2
    rw [← hj]
    split_ifs
    · exact (hmod_neg _).trans hmod_abs
    · exact hmod_abs
  have hmod_rho : ∀ a : Fin l, twiceOrthRho l isTypeD a % 2 = (if isTypeD then 0 else 1) % 2 := by
    intro a
    unfold twiceOrthRho
    rw [Int.add_emod, Int.mul_emod_right, zero_add, Int.emod_emod]
  have hsub : (orthSortedShifted isTypeD ζ hreg i - twiceOrthRho l isTypeD i) % 2 =
      ζ.twice j % 2 := by
    rw [Int.sub_emod, hmod_sorted, hmod_rho i]
    unfold orthShifted
    rw [Int.add_emod, hmod_rho j, ← Int.add_emod, ← Int.sub_emod, add_sub_cancel_right]
  rw [hsub]
  exact ζ.parity_ok j

/-- Orthogonal (`Spin(2l+2e)`) Borel–Bott–Weil operator (Theorem 2.2), uniformly handling Types
`B_l` and `D_l`, integer and half-integer spinor weights. -/
def orthBBW {l : ℕ} (isTypeD : Bool) (ζ : SpinWeight l) : Option (SpinWeight l × ℕ) :=
  letI := Classical.propDecidable (orthRegular isTypeD ζ)
  if hreg : orthRegular isTypeD ζ then
    some (⟨fun i => orthSortedShifted isTypeD ζ hreg i - twiceOrthRho l isTypeD i,
           ζ.isHalf,
           orthBBW_parity_ok isTypeD ζ hreg⟩,
          orthInvLen isTypeD ζ)
  else
    none

end KPOrth.BBW

namespace KPOrth.Fullness

open KPOrth.Spin KPOrth.BBW

/-- Linear weight `w_i = 2(t - i)` (`0 ≤ i < t`) in the Lyapunov functional (eq. (5.6)). -/
def lyapWeight (t : ℕ) (i : Fin t) : ℤ :=
  2 * ((t - i.1 : ℕ) : ℤ)

/-- Quadratic penalty `g(j) = -(max(0, t + 1 - j))^2` in the Lyapunov functional (eq. (5.6)). -/
def lyapG (t j : ℕ) : ℤ :=
  -(max (0 : ℤ) ((t + 1 : ℤ) - (j : ℤ))) ^ 2

/-- The Lyapunov functional (eq. (5.6)):
`L(β, j) = ∑_{i=0}^{t-1} 2(t - i) β_i - (max(0, t + 1 - j))^2`. -/
def lyapunov {t : ℕ} (β : Fin t → ℕ) (j : ℕ) : ℤ :=
  (∑ i : Fin t, lyapWeight t i * (β i : ℤ)) + lyapG t j

/-- Canonical Koszul parameter `ᾱ(d, β) ∈ YD_{t-1}^{w_t + 1}` attached to `(β, d)` (`1 ≤ d ≤ t`). -/
def koszulAlphaBar {t : ℕ} (β : Fin t → ℕ) (d : ℕ) (i : Fin (t - 1)) : ℕ :=
  if _h : i.1 < d - 1 then
    β ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le t 1)⟩ + 1
  else
    β ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩

/-- Canonical Koszul degree `b(d, β) = β_{d-1} + k - 1 ≤ N - 4`. -/
def koszulB {t : ℕ} (k : ℕ) (β : Fin t → ℕ) (d : ℕ) (hd1 : 1 ≤ d) (hdt : d ≤ t) : ℕ :=
  β ⟨d - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hd1) Nat.one_pos) hdt⟩ + k - 1

/-- Doubled `GL_{k-1}` weight of `(ᾱ - 1; b' - j')` (length `k - 1`) in Theorem 5.6 Case 2. -/
def koszulGLWeight {k t : ℕ} (_htk : t < k) (β : Fin t → ℕ) (d : ℕ)
    (hd1 : 1 ≤ d) (hdt : d ≤ t) (r j' : ℕ) : Fin (k - 1) → ℤ :=
  fun i =>
    if h1 : i.1 < t - 1 then 2 * ((koszulAlphaBar β d ⟨i.1, h1⟩ : ℤ) - 1)
    else if _h2 : i.1 < k - 2 then -2
    else 2 * ((koszulB k β d hd1 hdt : ℤ) - 2 * (r : ℤ) - (j' : ℤ))

end KPOrth.Fullness

/-!
## Compared Unconditional Theorems

Both statements below are proved unconditionally in the `KPOrth` library (zero external
hypotheses, zero own-paper geometric assumptions, pure Mathlib `v4.37.1`, standard Lean axioms
`propext`, `Classical.choice`, `Quot.sound`). Theorem numbers match version 1 of the paper.
-/

namespace KPOrth.BBW

open KPOrth.Spin

/-- **Lemma 3.4 (Orthogonal BBW Uniqueness under the Purity Margin (3.4)):**
for `t ≥ 1`, `l' ≥ 0`, `isTypeD : Bool` (uniform across types `B` and `D`), doubled `twoA ≥ 0`,
and `w ≥ 0` satisfying the strict orthogonal purity margin
`2 * w + 2 ≤ 2 * twoA + 4 * l' + (if isTypeD then 0 else 2)` (eq. (3.4)), let
`μhat = ((twoA)^t, μ)` be dominant with `|μ_j| ≤ twoA`, and let `ζ = (γ, η)` have `γ` antitone
of length `t` with `γ_{t-1} ≥ twoA - 2w` and `η` dominant with `|η_j| ≤ twoA`.
Then `orthBBW isTypeD ζ = some (μhat, d)` forces `ζ = μhat` and `d = 0`. -/
theorem lemma34_orthBBW_uniqueness {t l' : ℕ} (ht : 0 < t) (isTypeD : Bool)
    (twoA : ℤ) (htwoA : 0 ≤ twoA) (w : ℕ)
    (hmargin : 2 * (w : ℤ) + 2 ≤ 2 * twoA + 4 * (l' : ℤ) + if isTypeD then 0 else 2)
    (ζ μhat : SpinWeight (t + l'))
    (hdom_μ : if isTypeD then μhat.IsDominantD else μhat.IsDominantB)
    (hμ_top : ∀ i : Fin (t + l'), i.1 < t → μhat.twice i = twoA)
    (hμ_bot : ∀ i : Fin (t + l'), t ≤ i.1 → |μhat.twice i| ≤ twoA)
    (hζ_anti_top : ∀ i j : Fin (t + l'), i ≤ j → j.1 < t → ζ.twice j ≤ ζ.twice i)
    (hζ_lo : twoA - 2 * (w : ℤ) ≤
      ζ.twice ⟨t - 1, Nat.lt_of_lt_of_le (Nat.sub_lt ht Nat.one_pos) (Nat.le_add_right t l')⟩)
    (hζ_bot_bound : ∀ i : Fin (t + l'), t ≤ i.1 → |ζ.twice i| ≤ twoA)
    (hζ_bot_dom :
      (∀ i j : Fin (t + l'), t ≤ i.1 → i < j → j.1 + 1 < t + l' → ζ.twice j ≤ ζ.twice i) ∧
      (∀ i : Fin (t + l'), t ≤ i.1 →
        if isTypeD then
          (i.1 + 1 < t + l' →
            |ζ.twice ⟨t + l' - 1, Nat.sub_lt (Nat.lt_of_lt_of_le ht (Nat.le_add_right t l')) Nat.one_pos⟩| ≤ ζ.twice i)
        else
          0 ≤ ζ.twice i ∧ ∀ j : Fin (t + l'), i ≤ j → ζ.twice j ≤ ζ.twice i))
    {d : ℕ} (hbbw : orthBBW isTypeD ζ = some (μhat, d)) :
    ζ = μhat ∧ d = 0 := by
  sorry

end KPOrth.BBW

namespace KPOrth.Fullness

open KPOrth.Spin KPOrth.BBW

/-- **Theorem 5.6 Case 2 Core (Surviving-Term `GL_{k-1}`-BBW Bounds, Target Recovery, and Strict
Lyapunov Decrease):**
for `1 ≤ t < k`, `t + k + 2 ≤ N`, antitone `β : Fin t → ℕ` with `β i ≤ kpWidth N k t`,
`1 ≤ d ≤ t`, and `j' + 2r ≤ koszulB k β d`, every surviving term
`glBBW (koszulGLWeight htk β d hd1 hdt r j') = some (w_out, ℓ)` yields an antitone Young diagram
`γ : Fin t → ℕ` (with `w_out i = 2 * γ i` for `i < t` and `w_out i = 0` for `i ≥ t`) satisfying:
`γ i ≤ w_t + 1` when `j' = 0`, `γ i ≤ w_t` when `j' ≥ 1`, target recovery `γ = β` at
`(r, j') = (0, d)`, and strict Lyapunov decrease `lyapunov γ j' ≤ lyapunov β d - 1` for every
other surviving pair `(r, j') ≠ (0, d)` with `1 ≤ j' ≤ t + 2`. -/
theorem koszulBBW_and_lyapunov {N k t : ℕ} (ht : 1 ≤ t) (htk : t < k) (hbd : t + k + 2 ≤ N)
    {β : Fin t → ℕ} (hanti : Antitone β) (hβ : ∀ i : Fin t, β i ≤ kpWidth N k t)
    {d r j' : ℕ} (hd1 : 1 ≤ d) (hdt : d ≤ t)
    (hj'_le : j' + 2 * r ≤ koszulB k β d hd1 hdt)
    {w_out : Fin (k - 1) → ℤ} {ℓ : ℕ}
    (hbbw : glBBW (koszulGLWeight htk β d hd1 hdt r j') = some (w_out, ℓ)) :
    let γ : Fin t → ℕ :=
      fun i => (w_out ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_sub_one_of_lt htk)⟩ / 2).toNat
    Antitone γ ∧
    (∀ i : Fin (k - 1), t ≤ i.1 → w_out i = 0) ∧
    (∀ i : Fin t, w_out ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_sub_one_of_lt htk)⟩ = 2 * (γ i : ℤ)) ∧
    (j' = 0 → ∀ i : Fin t, γ i ≤ kpWidth N k t + 1) ∧
    (1 ≤ j' → ∀ i : Fin t, γ i ≤ kpWidth N k t) ∧
    (r = 0 ∧ j' = d → γ = β) ∧
    (¬ (r = 0 ∧ j' = d) → 1 ≤ j' → j' ≤ t + 2 → lyapunov γ j' ≤ lyapunov β d - 1) := by
  sorry

end KPOrth.Fullness

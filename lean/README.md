<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

This is a **partial formalization** of the paper (Theorem 1.1, Theorem 1.2, and Corollary 1.3 remain conditional on steps of this paper's own proof and cited classical theorems that are not formalized in Lean, passed as typed structure parameters with zero custom Lean axioms). Two combinatorial core theorems (`KPOrth.BBW.lemma34_orthBBW_uniqueness` and `KPOrth.Fullness.koszulBBW_and_lyapunov`) are compared with Comparator in `RegistryChallenge.lean` and proved from pure Mathlib `v4.37.1` and Lean's three standard axioms with zero custom Lean axioms and no geometric context structures, under their stated combinatorial hypotheses (`lemma34_orthBBW_uniqueness` takes the paper-derived tensor-product lower bound `γ_{t-1} ≥ twoA - 2w`; `koszulBBW_and_lyapunov` has zero own-paper premises). The paper's headline geometric theorems (Theorem 1.1, Theorem 1.2, Corollary 1.3), Proposition 5.1 (coordinate-fiber vanishing under an assumed Levi two-scalar normal form), and intermediate geometric reductions (Propositions 4.2, 4.3, Theorem 5.6 elimination, Corollary 5.7) remain in `KPOrth` and are **omitted from the `RegistryChallenge.lean` comparison**.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked all proofs against Lean's standard axioms | passed |
| nanoda | an independent proof checker verified the exported kernel environment | passed |
| Comparator | the two compared combinatorial theorems that are proved match `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_orthogonal-grassmannian-kuznetsov-polishchuk-fullness/
<!-- LIVE-LINKS-END -->

# Lean 4 Formalization: Kuznetsov–Polishchuk's (2016) Conjectures Hold for All Non-Maximal Orthogonal Grassmannians

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_orthogonal-grassmannian-kuznetsov-polishchuk-fullness).

## Exact Scope and Honesty Boundary

This library (`KPOrth`, pure Mathlib `v4.37.1`, `0` `sorry` in the `KPOrth` solution library, `0` custom `axiom` declarations, `129` audited declarations in `PrintAxioms.lean` strictly on `{propext, Classical.choice, Quot.sound}`; `RegistryChallenge.lean` holds `2` intentional `sorry` proof placeholders for Comparator) is a **partial formalization**: the geometric statements of Theorem 1.1, Theorem 1.2, and Corollary 1.3 are proved only given typed context structures that include **steps of this paper's own proof not formalized in Lean** alongside cited published theorems. Both compared theorems in `RegistryChallenge.lean` use zero custom Lean axioms and no geometric context structures (`lemma34_orthBBW_uniqueness` assumes the paper-derived tensor-product lower bound `γ_{t-1} ≥ twoA - 2w`; `koszulBBW_and_lyapunov` has zero own-paper premises).

### 1. Compared with Comparator (2 combinatorial theorems in `RegistryChallenge.lean` / `comparator.json`)

Both compared statements are proved from pure Mathlib `v4.37.1` and Lean's three standard axioms with zero custom Lean axioms and no geometric context structures, under their stated combinatorial hypotheses (`lemma34_orthBBW_uniqueness` assumes the paper-derived tensor-product lower bound `γ_{t-1} ≥ twoA - 2w`; `koszulBBW_and_lyapunov` has zero own-paper premises):

1. **`KPOrth.BBW.lemma34_orthBBW_uniqueness`** — **Orthogonal BBW uniqueness in the proof of Lemma 3.4:** For `t ≥ 1`, `l' ≥ 0`, `twoA ≥ 0`, `w ≥ 0` satisfying the strict orthogonal purity margin `2w + 2 ≤ 2·twoA + 4l' + (0 or 2)` (eq. (3.4)), for dominant `μhat = ((twoA)^t, μ)` with `|μ_j| ≤ twoA` and any `ζ = (γ, η)` with `γ` antitone of length `t`, the paper-derived tensor-product lower bound `γ_{t-1} ≥ twoA - 2w`, and `η` dominant with `|η_j| ≤ twoA`, the orthogonal Borel–Bott–Weil equation `orthBBW isTypeD ζ = some (μhat, d)` forces `ζ = μhat` and `d = 0` uniformly across Types $B_n$ and $D_n$, integer and half-integer weights. (Does not formalize geometric direct-summand multiplicity one.)
2. **`KPOrth.Fullness.koszulBBW_and_lyapunov`** — **Theorem 5.6 Case 2 surviving-term $\mathrm{GL}_{k-1}$-BBW bounds, target recovery, and strict Lyapunov decrease:** On the admissible domain `1 ≤ t < k`, `t + k + 2 ≤ N`, `β : Fin t → ℕ` antitone with `β i ≤ kpWidth N k t`, `1 ≤ d ≤ t`, and `j' + 2r ≤ koszulB k β d` (zero own-paper premises), every surviving term `glBBW (koszulGLWeight htk β d hd1 hdt r j') = some (w_out, ℓ)` of the pushed-forward rank-2 Koszul complex $E_b^\bullet$ yields an antitone Young diagram `γ : Fin t → ℕ` (with `w_out i = 2 * γ i` for `i < t` and `0` for `i ≥ t`), satisfies `γ i ≤ w_t + 1` (for `j' = 0`) and `γ i ≤ w_t` (for `j' ≥ 1`), recovers `γ = β` at `(r, j') = (0, d)`, and strictly decreases the quadratic Lyapunov functional $L(\beta, j) = \sum_{i=1}^t 2(t+1-i)\beta_i - \max(0, t+1-j)^2$ (`lyapunov γ j' ≤ lyapunov β d - 1`) on every other surviving pair `(r, j') ≠ (0, d)` with `1 ≤ j' ≤ t + 2`. (Applies to surviving terms; Case 1 decrease and distinguished-term regularity are proved separately in `LyapunovElimination.lean`.)

### 2. Additional library theorems (in `KPOrth`, omitted from `RegistryChallenge.lean`)

- **Unconditional supporting BBW & combinatorial results:** Type-$A$ BBW criterion in the proof of Lemma 3.1 (`lemma31_glBBW_vanish_or_dominant`), exact purity margins (3.4) (`purity_margin_small`, `purity_margin_enlarged_matched`, `purity_margin_top_tail`), selected BBW evaluations and arithmetic estimates for Theorem 4.1 (`thm41_lhs_collision_or_dominant`, `thm41_parity_skip`, `thm41_bottom_endpoint_arith`, `thm41_intermediate_bound`, `thm41_sharp_q_bound_collisions`, and the boundary-case evaluation `thm41_boundary_piece_bbw`), Lemma 5.3 and Lemma 5.4 weight evaluations (`lemma53_glBBW_vanish_or_dominant`, `lemma54_right_res_collision`, `lemma54_right_res_bound`, `lemma54_right_res_top_term`), Proposition 5.5 LHS BBW (`prop55_lhs_glBBW`), Case 1 Lyapunov decrease (`lyapunov_decrease_case1`), eq. (2.7) twist inclusion (`topTail_twist_le_topBig`), and algebraic Witt-embedding / parity-splitting / chirality sign cancellation identities (`CliffordWittInvolution.lean`, algebraic ingredients of Proposition 2.4(2)–(3) and Lemma 2.3(2)).
- **Proposition 5.1 coordinate-fiber vanishing (`ObstructionAndKoszul.lean`):** `so_no_invariant_alt2form` (unconditional vanishing of $\mathrm{SO}(d)$-invariant skew-symmetric forms for $d \ge 3$), `nilRadMat_isSkew`, and `prop51_hom_zero` (vanishing of coordinate-fiber maps `P2EquivHom K d`). Note that `P2EquivHom.on_Q_part` encodes the Levi two-scalar normal form on coordinate fiber models rather than deriving it from a geometric parabolic representation on $\mathrm{OGr}(2, V)$, which is why `prop51_hom_zero` is omitted from `RegistryChallenge.lean`. Also includes coefficient-level rank-2 Koszul exactness (`rank2_koszul_exact`) and abstract finite-filtration extraction (`prop52_koszul_extract`).
- **Scheme, bundle, and Hopf-subgroup constructions (`Foundations/`, `Geometry/`, `Purity/BundleOpsAndSubgroups.lean`):** Bondal–Kapranov mutations (`TriangulatedSOD.lean`), glued vector bundles from matrix 1-cocycles (`GluedVectorBundle.lean`), affine Hopf-algebra group schemes and associated bundles (`GroupSchemeHomogeneous.lean`), global glued schemes `OGrScheme` and `OFlScheme` with tautological bundles and Cauchy–Binet exterior powers (`OrthogonalGrassmannian.lean`, `OrthogonalFlag.lean`, `BundleOpsAndSubgroups.lean`), coordinate-block parabolic/Levi Hopf ideals, an intertwining closed subgroup scheme `SpinGroupScheme` inside $\mathrm{SL}_d \times \mathrm{SO}(V, Q)$ (for arbitrary intertwining matrices, without a Lean theorem identifying it as the classical $\mathrm{Spin}$ double cover), and a separate Clifford-algebra `SpinPoint` functor-of-points model (`SpinGroupScheme.lean`).
- **Abstract categorical relative exceptional lifting (`Corollary13Fibrations.lean`):** Unconditional `full_exceptional_of_relative_fibration` and inductive tower `corollary13_partial_flag_full_exceptional` (abstract categorical theorem yielding a positive-length full exceptional collection; not bound directly to `OFlScheme` and not asserting equivariant vector-bundle purity).

### 3. Conditional geometric theorems in `KPOrth` (`PROVED GIVEN`, NOT compared in `RegistryChallenge.lean`)

The following theorems use **zero custom Lean axioms**, but take explicit typed context structures packaging cited classical results (`[Bot57]`, `[KP16]`, `[Kuz08]`, `[Kap88]`, `[Sam07]`, `[Orl09]`) together with **steps of this paper's own geometric proof not formalized in Lean**:

- **Theorem 1.1 (`KPOrth.Purity.theorem11_purity_and_strongness`, `theorem32_dual_realization`, `lemma31_pure_and_in_block`):** Proved given `KPPurityContext` (which supplies an abstract equivariant category `DG`, forgetful functor to `BoundedCoherentDerived (OGrScheme ...)`, object assignments `U`, `Udual`, `dualObj`, `FMdual`, filtration and Ext-vanishing/diagonal-Hom hypotheses `fm_filtration`, `fm_ext_vanish`, `fm_ext_diag`, `t0_right_dual`, top-tail Ext hypotheses, and `kp16_thm18_strong` acting on `U` in `DG`). Note also that `Lemma34Summand.schur_outer` and `TopTailSummand.schur_outer` encode the outer-weight Schur implication; diagonal witnesses `lemma34Summand_diag_exists` and `topTailSummand_diag_exists` witness non-vacuity of those records rather than geometric multiplicity one.
- **Propositions 4.2 and 4.3 (`KPOrth.Section4.prop42_base_case`, `prop43_matched_parity`):** Proved by ascending outer-size induction in an abstract pretriangulated category `D` given `Section4CliffordContext`, whose fields (`t0_clifford_staircase`, `t0_even_clifford_big`, `prop43_twisted_fil`, `prop43_boundary_fil`) supply the geometric filtration isolation and decreasing `outerSize` conclusions needed to run the induction.
- **Theorem 5.6 elimination and Corollary 5.7 (`KPOrth.Fullness.theorem56_lyapunov_elimination`, `corollary57_unmatched_absorption`):** Proved by strong induction on `lyapNat` (invoking `koszulBBW_and_lyapunov` directly) in an abstract pretriangulated category `D` given `Section5ElimContext`, whose fields (`prop55_fil`, `koszul_realization`, `lemma54_j0_mem`, `lemma54_ge_t3_mem`, `lemma54_t2_extract`) supply the geometric Proposition 5.5 reduction, Koszul filtration realization, and Lemma 5.4 membership/extraction conclusions.
- **Theorem 1.2 (`KPOrth.Fullness.theorem12_fullness`, `section6_interlocking_induction`):** Proved in an **abstract pretriangulated category `D`** given `Theorem12FullnessContext` (supplying `Section4CliffordContext`, `Section5ElimContext`, twist compatibility, semiorthogonality, left admissibility, $k=1$ quadric fullness, and `serre_ample_vanishing` zero-detection).
- **Corollary 1.3 Part 1 (`KPOrth.Fullness.corollary13_spin_fibration_sod`):** Proved via 4-step adjunction, flat base change, fiberwise fullness, and Nakayama descent given `SpinFibrationSODContext` (**phantom parameter note:** `(S : Scheme)` and `(fib : AssociatedFibrationData S)` appear as phantom index parameters over abstract categories `DS, DY, DF, Pt`; `M` is an arbitrary natural number not proved equal to $\mathrm{rk}\,K_0(\mathrm{OGr}(k, V))$; and `fiber_full` is passed as a field rather than directly instantiating `theorem12_fullness`).
- **Not formalized:** Expository Remark 1.4 and the sheaf-level geometric constructions of the derived pushforward functors encoded as context fields above.

## Guide and Claim Map

See [`WHAT_TO_READ.md`](WHAT_TO_READ.md) for the complete module map, modeling notes, and honesty boundary, and [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) for the row-by-row mapping of all 129 audited declarations.

## How to Verify

Install Lean via `elan` (pinned in `lean-toolchain` to `leanprover/lean4:v4.37.1`), then run from this directory:

```bash
./scripts/check.sh
```

Expected final line:

```text
PASS Build, source scan and mapped declaration audit.
```

To verify that `RegistrySolution` proves the exact two compared statements in `RegistryChallenge` (running Lean's kernel and `nanoda`; Comparator checks definitional equality between `RegistryChallenge.lean` and `KPOrth`, not agreement with English prose):

```bash
lake comparator --config comparator.json
```

To inspect axioms directly for all 129 mapped declarations in `KPOrth`:

```bash
lake env lean PrintAxioms.lean
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [`../LICENSE`](../LICENSE).

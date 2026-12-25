# What to Read

Theorem numbers follow version 1 of *Kuznetsov–Polishchuk's (2016) Conjectures Hold for All Non-Maximal Orthogonal Grassmannians* by Dave Goel (`doi:10.5281/zenodo.25325288`; concept `doi:10.5281/zenodo.25325286`).

## Note on Library Comments

The comments above the compared theorems name all hypotheses; structure fields and definitions are also part of the hypotheses and should be inspected directly. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Scope and Honesty Boundary

This repository is a **partial formalization** (`129` audited declarations across `16` library modules, pure Mathlib `v4.37.1`, `0` `sorry` in `KPOrth`, `0` custom `axiom` declarations, all proofs checked strictly against `{propext, Classical.choice, Quot.sound}`; `RegistryChallenge.lean` holds `2` intentional `sorry` proof placeholders for Comparator).

Every result falls cleanly into one of three categories:

1. **Compared combinatorial theorems (`RegistryChallenge.lean` / `comparator.json`, 2 theorems, zero custom axioms, no geometric context structures):**
   - `KPOrth.BBW.lemma34_orthBBW_uniqueness` (Orthogonal BBW uniqueness in the proof of Lemma 3.4: for `t ≥ 1`, `l' ≥ 0`, `twoA ≥ 0`, `w ≥ 0` under the strict purity margin (3.4), dominant `μhat = ((twoA)^t, μ)` with `|μ_j| ≤ twoA`, and `ζ = (γ, η)` with `γ` antitone of length `t`, the paper-derived tensor-product lower bound `γ_{t-1} ≥ twoA - 2w`, and `η` dominant with `|η_j| ≤ twoA`, `orthBBW isTypeD ζ = some (μhat, d)` forces `ζ = μhat` and `d = 0` uniformly across Types $B_n$ and $D_n$, integer and half-integer spinor weights).
   - `KPOrth.Fullness.koszulBBW_and_lyapunov` (Theorem 5.6 Case 2 surviving-term $\mathrm{GL}_{k-1}$-BBW bounds, target recovery at `(0, d)`, and strict decrease `lyapunov γ j' ≤ lyapunov β d - 1` on every other surviving pair `(r, j') ≠ (0, d)` with `1 ≤ j' ≤ t + 2`, on the admissible domain `1 ≤ t < k`, `t + k + 2 ≤ N`, `β : Fin t → ℕ` antitone with `β i ≤ kpWidth N k t`, `1 ≤ d ≤ t`, `j' + 2r ≤ koszulB k β d`; zero own-paper premises).
   All definitions used by these two theorems live in `KPOrth/Defs/Core.lean` and are copied verbatim into `RegistryChallenge.lean`.

2. **Additional library theorems (in `KPOrth`, omitted from `RegistryChallenge.lean`):**
   - **Combinatorial BBW, obstruction, and Koszul modules:** Type-$A$ BBW criterion in the proof of Lemma 3.1 (`lemma31_glBBW_vanish_or_dominant`), exact purity margins (3.4), selected BBW evaluations and arithmetic estimates for Theorem 4.1 (including boundary-case evaluation `thm41_boundary_piece_bbw`), Lemma 5.3 and Lemma 5.4 weight evaluations (including top-index evaluation `lemma54_right_res_top_term`), Proposition 5.5 LHS BBW (`prop55_lhs_glBBW`), Case 1 Lyapunov decrease (`lyapunov_decrease_case1`), eq. (2.7) twist inclusion (`topTail_twist_le_topBig`), algebraic Witt-embedding / parity-splitting / chirality sign cancellation identities (`CliffordWittInvolution.lean`, algebraic ingredients of Proposition 2.4(2)–(3) and Lemma 2.3(2)), coefficient-level rank-2 Koszul exactness (`rank2_koszul_exact`), abstract finite-filtration extraction (`prop52_koszul_extract`), `so_no_invariant_alt2form`, `nilRadMat_isSkew`, and coordinate-fiber vanishing `prop51_hom_zero` (where `P2EquivHom.on_Q_part` encodes the Levi two-scalar normal form on coordinate fiber models).
   - **Scheme, bundle, and Hopf-subgroup constructions (`KPOrth/Foundations/`, `KPOrth/Geometry/`, `KPOrth/Purity/BundleOpsAndSubgroups.lean`):** Bondal–Kapranov mutations (`TriangulatedSOD.lean`), glued locally free sheaves from matrix 1-cocycles (`GluedVectorBundle.lean`), affine Hopf-algebra group schemes and associated bundles (`GroupSchemeHomogeneous.lean`), global glued schemes `OGrScheme` and `OFlScheme` with tautological bundles and Cauchy–Binet exterior powers (`OrthogonalGrassmannian.lean`, `OrthogonalFlag.lean`, `BundleOpsAndSubgroups.lean`), coordinate-block parabolic/Levi Hopf ideals, an intertwining closed subgroup scheme `SpinGroupScheme` inside $\mathrm{SL}_d \times \mathrm{SO}(V, Q)$ (for arbitrary intertwining matrices, without a Lean theorem identifying it as the classical $\mathrm{Spin}$ double cover), and a separate Clifford-algebra `SpinPoint` functor-of-points model (`SpinGroupScheme.lean`).
   - **Abstract categorical tower lifting (`Corollary13Fibrations.lean`):** Unconditional `full_exceptional_of_relative_fibration` and `corollary13_partial_flag_full_exceptional` (abstract categorical tower induction yielding a positive-length full exceptional collection; not bound directly to `OFlScheme` and not asserting equivariant vector-bundle purity).

3. **Conditional geometric theorems (`PROVED GIVEN`, omitted from `RegistryChallenge.lean`, zero custom axioms):**
   These theorems take explicit typed context structures packaging cited classical theorems (`[Bot57]`, `[KP16]`, `[Kuz08]`, `[Kap88]`, `[Sam07]`, `[Orl09]`, flat derived base change, Nakayama conservativity) together with **steps of this paper's own geometric proof not formalized in Lean**:
   - `KPOrth.Purity.theorem11_purity_and_strongness` (Theorem 1.1) given `KPPurityContext` (abstract equivariant category `DG`, forgetful functor to `BoundedCoherentDerived (OGrScheme ...)`, supplied `U`, `Udual`, `dualObj`, `FMdual`, filtration/Ext/diagonal-Hom hypotheses, and `kp16_thm18_strong` acting on `U` in `DG`; `Lemma34Summand.schur_outer` and `TopTailSummand.schur_outer` encode the outer-weight Schur implication, and diagonal witnesses establish record non-vacuity rather than geometric multiplicity one).
   - `KPOrth.Section4.prop42_base_case` and `prop43_matched_parity` (Propositions 4.2 and 4.3) in an abstract pretriangulated category `D` given `Section4CliffordContext` (whose fields supply filtration isolation and decreasing `outerSize` conclusions).
   - `KPOrth.Fullness.theorem56_lyapunov_elimination` and `corollary57_unmatched_absorption` (Theorem 5.6 and Corollary 5.7) in an abstract pretriangulated category `D` given `Section5ElimContext` (whose fields supply the Proposition 5.5 reduction, Koszul filtration realization, and Lemma 5.4 membership/extraction conclusions; the Lyapunov induction directly invokes `koszulBBW_and_lyapunov`).
   - `KPOrth.Fullness.theorem12_fullness` (Theorem 1.2) in an **abstract pretriangulated category `D`** given `Theorem12FullnessContext` (taking `Section4CliffordContext`, `Section5ElimContext`, twist compatibility, semiorthogonality, left admissibility, $k=1$ fullness, and `serre_ample_vanishing` zero-detection).
   - `KPOrth.Fullness.corollary13_spin_fibration_sod` (Corollary 1.3 Part 1) given `SpinFibrationSODContext` (**phantom parameter note:** `(S : Scheme)` and `(fib : AssociatedFibrationData S)` appear as phantom index parameters over abstract categories `DS, DY, DF, Pt`; `M` is an arbitrary natural number not proved equal to $\mathrm{rk}\,K_0(\mathrm{OGr}(k, V))$; and `fiber_full` is accepted as a field rather than directly instantiating `theorem12_fullness`).

## Module Map (`16` Library Modules)

- `KPOrth/Defs/Core.lean` — Shared definitions for the 2 compared combinatorial theorems (verbatim match with `RegistryChallenge.lean`).
- `KPOrth/Foundations/TriangulatedSOD.lean` — Admissible subcategories, semiorthogonal decompositions, Bondal–Kapranov mutations, and fullness criteria.
- `KPOrth/Foundations/GluedVectorBundle.lean` — Glued locally free sheaves from matrix 1-cocycles and bounded coherent derived-category interface.
- `KPOrth/Foundations/GroupSchemeHomogeneous.lean` — Affine Hopf-algebra group schemes, matrix comodules, principal bundles, homogeneous bundles, and associated fibrations.
- `KPOrth/Geometry/OrthogonalGrassmannian.lean` — Global glued $\mathrm{OGr}(r, V)$ scheme, tautological bundles, exact sequence compositions, and concrete $\mathrm{OGr}(2, 7)$ examples.
- `KPOrth/Geometry/OrthogonalFlag.lean` — Global glued $\mathrm{OFl}(m, r; V)$ scheme and projections $p, q$.
- `KPOrth/Geometry/SpinGroupScheme.lean` — Affine Hopf-algebra $\mathrm{SL}_d$, $\mathrm{SO}(V, Q)$, intertwining closed subgroup scheme `SpinGroupScheme`, Clifford `SpinPoint` model, and Kuznetsov–Polishchuk block weights.
- `KPOrth/Purity/BundleOpsAndSubgroups.lean` — Cauchy–Binet exterior power bundles, coordinate-block parabolic/Levi Hopf ideals, finite triangulated filtrations, and pure-bundle extension lemmas.
- `KPOrth/Purity/CliffordWittInvolution.lean` — Algebraic Witt-embedding involution $\iota_f$, exterior parity splitting, projectors $P_\pm$, and Type $B_n/D_n$ chirality sign cancellation.
- `KPOrth/Purity/BBWCombinatorics.lean` — Combinatorial Type-$A$ (`glBBW`) and Orthogonal (`orthBBW`) operators, purity margins (3.4), Lemma 3.1/3.4 calculations, and Theorem 4.1 evaluations/estimates.
- `KPOrth/Purity/Theorem11Purity.lean` — Summand records, non-vacuity witnesses, and Theorem 1.1 / Theorem 3.2 given `KPPurityContext`.
- `KPOrth/Purity/Section4CliffordStaircase.lean` — Section 4 weight inclusions, top-boundary dichotomy, and Propositions 4.2–4.3 given `Section4CliffordContext`.
- `KPOrth/Fullness/ObstructionAndKoszul.lean` — `so_no_invariant_alt2form`, `nilRadMat_isSkew`, coordinate-fiber `prop51_hom_zero`, coefficient-level `rank2_koszul_exact`, abstract filtration extraction, and Lemmas 5.3–5.4 weight calculations.
- `KPOrth/Fullness/LyapunovElimination.lean` — Proposition 5.5 LHS BBW, Case 1 and Subcases 2a–2c Lyapunov decrease, `koszulBBW_and_lyapunov`, and Theorem 5.6 / Corollary 5.7 given `Section5ElimContext`.
- `KPOrth/Fullness/Theorem12Fullness.lean` — Eq. (2.7) twist inclusion, ordered block sequence equivalence, Section 6 interlocking induction, and Theorem 1.2 given `Theorem12FullnessContext`.
- `KPOrth/Fullness/Corollary13Fibrations.lean` — Abstract categorical 4-step fullness descent (`corollary13_spin_fibration_sod`), relative exceptional lifting, and tower induction (`corollary13_partial_flag_full_exceptional`).

## Verification Files

- `RegistryChallenge.lean` & `RegistrySolution.lean` & `comparator.json` — Standalone Comparator verification of the 2 compared core theorems (`lemma34_orthBBW_uniqueness` and `koszulBBW_and_lyapunov`).
- `PrintAxioms.lean` — `#print axioms` audit of all 129 mapped declarations.
- `FROZEN_STATEMENTS_SHA256SUMS` — SHA-256 digests of the frozen statement and core definition files.
- `scripts/check.sh` & `scripts/audit.py` — End-to-end checksum, source scan, build, and axiom audit.

# Kuznetsov–Polishchuk's (2016) Conjectures Hold for All Non-Maximal Orthogonal Grassmannians

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v1` (December 17, 2026)

This repository contains the frozen manuscript (`v1`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Kuznetsov–Polishchuk's (2016) Conjectures Hold for All Non-Maximal Orthogonal Grassmannians*.

## Summary

Let `V` be a finite-dimensional vector space equipped with a non-degenerate symmetric bilinear form over an algebraically closed field `k` of characteristic zero, and let `X = OGr(k, V)` be a non-maximal orthogonal Grassmannian (`1 ≤ k ≤ n − 1` for `dim V = 2n + 1`, type `B_n`; `1 ≤ k ≤ n − 2` for `dim V = 2n`, type `D_n`). We prove that the Kuznetsov–Polishchuk exceptional collection in the bounded derived category `D^b(OGr(k, V))` is pure (every exceptional object is a `Spin(V)`-equivariant vector bundle, and every block is strong) and full. Together with Kuznetsov–Polishchuk's verification for maximal isotropic Grassmannians and Guseva–Novikov's recent theorem for symplectic Grassmannians, purity resolves Conjecture 1.9 of Kuznetsov–Polishchuk (2016) for all classical simple algebraic groups and all maximal parabolic subgroups, while fullness resolves Conjecture 1.6 for every non-maximal orthogonal Grassmannian of types `B_n` and `D_n` and yields full exceptional collections of equivariant vector bundles on all partial orthogonal flag varieties whose maximal isotropic dimension satisfies the same bound.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/orthogonal_grassmannian_kuznetsov_polishchuk_fullness_v1.pdf` | Frozen `v1` manuscript PDF (28 pages) |
| `paper/orthogonal_grassmannian_kuznetsov_polishchuk_fullness.tex` | Public LaTeX source for `v1` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`KPOrth`, `25` mapped declarations across `14` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`25` mapped declarations: `22` proved directly and `3` proved given explicit geometric hypotheses, `0` custom axioms; sheaf-level geometry of Theorems 1.1, 1.2, and Corollary 1.3 remains in paper):** We verify in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`), checked with `lake comparator` using `nanoda 0.4.32`, selected steps of the purity and fullness proofs: the type-`D` chirality cancellation sign identities; the block parameters, generating weights, and inclusions of (2.6), (2.7), Proposition 4.2, and Corollary 5.7; the purity margin (3.4); selected weight calculations in Sections 3–5; the invariant-form step of Proposition 5.1; and the strict decrease of the Lyapunov functional in Theorem 5.6. The abstract elimination in Theorem 5.6, the interlocking induction on generators in Section 6, and the final categorical step of Theorem 1.2 in any pretriangulated category are proved from explicit hypotheses abstracting the paper's geometric steps. The geometric statements of Theorems 1.1 and 1.2 and Corollary 1.3 (derived categories of coherent sheaves, equivariant vector bundles and pushforwards, Borel–Weil–Bott, and Kuznetsov's Clifford filtrations) remain outside the formalization. See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

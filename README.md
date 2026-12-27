# Kuznetsov–Polishchuk's (2016) Conjectures Hold for All Non-Maximal Orthogonal Grassmannians

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/HQNAS.EJVEL  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25680559  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25325286

## Abstract

Let V be a finite-dimensional vector space equipped with a non-degenerate symmetric bilinear form over an algebraically closed field of characteristic zero, and let X = OGr(k, V) be a non-maximal orthogonal Grassmannian (1 ≤ k ≤ n − 1 for dim V = 2n + 1, type B_n; 1 ≤ k ≤ n − 2 for dim V = 2n, type D_n). We prove that the Kuznetsov–Polishchuk exceptional collection in the bounded derived category D^b(OGr(k, V)) is pure (every exceptional object is a Spin(V)-equivariant vector bundle, and every block is strong) and full. Together with Kuznetsov–Polishchuk's verification for maximal isotropic Grassmannians and Guseva–Novikov's recent theorem for symplectic Grassmannians, purity completely resolves Conjecture 1.9 of Kuznetsov–Polishchuk (2016) for all classical simple algebraic groups and all maximal parabolic subgroups, while fullness resolves Conjecture 1.6 of Kuznetsov–Polishchuk (2016) for every non-maximal orthogonal Grassmannian of types B_n and D_n and yields full exceptional collections of equivariant vector bundles on all partial orthogonal flag varieties whose maximal isotropic dimension satisfies the same bound.

Whereas the symplectic secondary staircase complexes of Novikov and Guseva–Novikov provably do not exist on OGr(2, V) (the required P_2-equivariant differentials vanish because the invariant bilinear form lies in S²V^∨ rather than Λ²V^∨), we overcome this obstruction via three interlocking orthogonal mechanisms: (1) an explicit Fourier–Mukai vector-bundle realization of dual exceptional objects with uniform type B_n/D_n chirality duality and strictly positive Borel–Bott–Weil purity margin; (2) an orthogonal Clifford-staircase filtration on OFl(m, m+1; V) → OGr(m, V) derived from Kuznetsov's single-parity Clifford filtrations, which skips the unique leaking cohomology term by parity and handles all matched-parity blocks; and (3) an interlocking Koszul–Clifford triangulated elimination combining the exact Koszul complexes E_b^• of 0 → U_2 → Q_{N−2}^∨ → S_{N−4} → 0 on OGr(2, V) pushed forward along OFl(2, k; V) with the single-parity Clifford filtrations on OFl(1, k; V), governed by an explicit strictly decreasing Lyapunov functional L(β, j) = Σ_{i=1}^t 2(t+1−i)β_i − max(0, t+1−j)².

## Lean 4 Verification

Lean source link (when available): https://github.com/david44hello/paper_orthogonal-grassmannian-kuznetsov-polishchuk-fullness/tree/main/lean

## Contents

- `paper/orthogonal_grassmannian_kuznetsov_polishchuk_fullness_v2.pdf`: the paper (v2, 28 pages).
- `paper/orthogonal_grassmannian_kuznetsov_polishchuk_fullness_v2.tex`: its LaTeX source.
- `lean/` and `comparator/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 09:30:26 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981820** (`2026-12-27 09:37:34 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->

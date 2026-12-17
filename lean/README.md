# Lean proofs: steps of the purity and fullness proofs for Kuznetsov–Polishchuk collections on orthogonal Grassmannians

The paper's link is on the front page of this repository.

This folder proves in Lean 4, with Lean's mathematical library, selected steps of the paper's proofs that the Kuznetsov–Polishchuk exceptional collection on every non-maximal orthogonal Grassmannian `OGr(k, V)` is pure and full. It proves the sign identities of the type-`D` chirality cancellation; the block parameters and the generating weights of the blocks, including (2.6), (2.7) and the inclusions used in Proposition 4.2 and Corollary 5.7; the purity margin (3.4); weight calculations to which the paper applies the Borel–Weil–Bott theorem in Lemmas 3.1, 3.4, Theorem 4.1 and Lemma 5.4; the invariant-theory step of Proposition 5.1; and the strict decrease of the Lyapunov functional of Theorem 5.6. The elimination of Theorem 5.6, the interlocking induction of Section 6, and the final step of Theorem 1.2 in any pretriangulated category are proved from explicit hypotheses abstracting the paper's geometric steps about derived categories of sheaves. Every theorem uses only Lean's three standard axioms. Theorems 1.1, 1.2 and Corollary 1.3 themselves are not formalized: Lean's library does not yet contain the bounded derived categories of coherent sheaves on orthogonal Grassmannians and flag varieties, their equivariant vector bundles and pushforwards, the Borel–Weil–Bott theorem, or Kuznetsov's Clifford filtrations of spinor bundles.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 25 distinct declarations across 25 mapped rows (24 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).

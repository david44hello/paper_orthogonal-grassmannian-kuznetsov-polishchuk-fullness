# What is proved, and what is outside the formalization

The paper proves that the Kuznetsov–Polishchuk exceptional collection on every non-maximal orthogonal Grassmannian `X = OGr(k, V)` (`1 ≤ k ≤ n + 2e − 2`, `dim V = N = 2n + 2e`) is pure (Theorem 1.1) and full (Theorem 1.2). The proofs work in bounded derived categories of coherent sheaves on orthogonal Grassmannians and flag varieties, with `Spin(V)`-equivariant vector bundles, and use the Borel–Weil–Bott theorem and Kuznetsov's Clifford filtrations of spinor bundles. Lean's mathematical library has abstract derived and triangulated categories, but not yet these categories of sheaves, their equivariant bundles and pushforwards, the Borel–Weil–Bott theorem, or Kuznetsov's Clifford filtrations of spinor bundles, so Theorems 1.1, 1.2 and Corollary 1.3 are not formalized here. This folder proves, for all parameters, selected steps of the proofs. Where a step uses the paper's statements about derived categories of sheaves, those statements enter as explicit hypotheses abstracting the geometric steps. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) lists the paper's main claims and selected proof steps, each with its Lean theorem or the reason it is not formalized.

## How the paper's objects are written in Lean

- **Young diagrams** (`KPOrth/Defs/Young.lean`). A diagram with at most `h` rows is the vector of its row lengths, `β : Fin h → ℤ`, weakly decreasing and nonnegative; rows are counted from `0`. `InYD w β` is the paper's `β ∈ YD_h^w`.
- **Weights and block parameters** (`KPOrth/Defs/Weights.lean`). A weight is a vector `Fin n → ℚ` in the basis `ε_1, …, ε_n`. `rhoSpin l e = (l − 1 + e, …, e)` is `ρ` of `Spin(2l + 2e)`. `aInt k t = a_t`, `aHalf k t = a_{t+1/2}` and `wt N k t = w_t` are the parameters of Section 2.4. `invCount` counts inversions, the degree in the type-`A` form of the Borel–Weil–Bott theorem. The rows state the weight calculations; the Borel–Weil–Bott theorem itself is not formalized.
- **Generating weights of the blocks** (`KPOrth/Defs/Blocks.lean`). A generator `𝒰^{(ν; μ)}` is recorded by its outer weight `ν` and inner weight `μ`. `InBlockInt`, `InBigInt`, `InBlockHalf`, `InBigHalf`, `InTopTail` and `InTopBig` are the blocks `ℬ_t`, `ℬ̃_t`, `ℬ_{t+1/2}`, `ℬ̃_{t+1/2}`, the top tail blocks and `ℬ̃_k` of Section 2.4; the `Spin`-dominance of `μ` is kept as a parameter `Dom`, since no row changes inner weights. `twist1 ν = ν + (1^k)` is the twist by `𝒪(1)`.
- **The elimination of Theorem 5.6** (`KPOrth/Defs/Lyapunov.lean`). `etaGL k β` is `β + ρ_{GL_{k−1}}` on the first `t` coordinates, `lyap t β j` is the Lyapunov functional (5.6), and `koszulAlpha t β d` is the Koszul parameter `ᾱ`. A property `InD β j` stands for "`X(j, β; μ)` lies in `𝒟_t^unm`".
- **Section 6.** A property `InA ν μ` stands for "`𝒰^{(ν; μ)}` lies in `𝒜`". `TwIntIn t`, `TwHalfIn t`, `BigIntIn t`, `BigHalfIn t` and `TopTwIn` (`KPOrth/Defs/Blocks.lean`) say that every generator of `𝒜_t(1)`, `𝒜_{t+1/2}(1)`, `Ã_t` (`Ã_k` for `t = k`), `Ã_{t+1/2}` and `𝒜_{≥k}(1)` satisfies `InA`.
- **Triangulated categories.** Mathlib's pretriangulated categories; a triangulated subcategory is an `ObjectProperty` with `IsTriangulated`, closed under isomorphisms.

## What is proved

Using only Lean's three standard axioms, for all parameters:

- **Signs (Section 2.3, Lemma 2.3(2)):** `(−1)^t (−1)^{n−k+t} = (−1)^{n−k}` and `(−1)^n (−1)^{n−m} = (−1)^m`.
- **Block parameters (Sections 2.4, 4.2, 4.3, 5):** `2a_t ≤ k − t` with equality iff `k − t` is even, `2a_{t+1/2} ≤ k − t` with equality iff `k − t` is odd; the identities between the `a`'s used in Proposition 4.2, Section 5 and Corollary 5.7; `w_t ≥ N − 2k − 1 ≥ 2`, and `w_t + k − 1 = N − 3 − t ≤ N − 4` for `t ≥ 1` (behind the paper's bound `b ≤ N − 4`).
- **Generating weights of the blocks:** (2.6), (2.7), the direct inclusions of Proposition 4.2, and the inclusion `𝒜_{T−1}(1) ⊆ Ã_T` of Corollary 5.7.
- **Purity (Section 3):** the purity margin (3.4): at least `1` on the small blocks and exactly `1` at width `w_t + 1` on the matched-parity enlarged blocks; the top tail margin `t − k + 2 ≥ 2`; the weight calculation of Lemma 3.1; and the core of Lemma 3.4: if the multisets of absolute values of `(γ; η) + ρ` and `((a)^t; μ) + ρ` agree, then `γ = (a)^t`.
- **Theorem 4.1:** in part (2), the first coordinate of the bottom endpoint, the degree and shift arithmetic, and the first-coordinate bound on the intermediate pieces; in part (3), the collision identity, the endpoint identities used for the `q`-bounds, and the sorting of the boundary piece into `((a − 1)^t, μ) + ρ` with `t − 1` inversions (ordinary, type-`A` sorting).
- **Proposition 5.1:** for `d ≥ 3`, no nonzero alternating form on `K^d` (characteristic `0`) is invariant under `SO(d)`.
- **Lemma 5.4:** the weight bounds of parts (2) and (3) when the moved entry lands in the last position.
- **Theorem 5.6:** Case 1 (`L(β, j') ≤ L(β, j) − 1`); in Case 2, the Koszul parameter `ᾱ`, the first `t − 1` entries of `(ᾱ − 1) + ρ` and the inserted value; the range of the surviving terms (`γ ∈ YD_t^w`, or `YD_t^{w+1}` when `j' = 0`, and `γ = β` at `(r, j') = (0, d)`); and the strict decrease `L(γ, j') ≤ L(β, d) − 1` along every dependency edge (Subcases 2a–2c).

Given the paper's statements about derived categories of sheaves as explicit hypotheses:

- **Theorem 5.6, the abstract elimination:** `InD β j` for every `(β, j) ∈ 𝓘_t`, for every property `InD` satisfying two reduction rules: the one the paper derives from Proposition 5.5, and the one it derives in Case 2 from the Koszul complexes `E_b^•`, (5.3), (5.5) and Lemmas 5.3, 5.4 after absorbing the singular, `j' = 0` and `j' ≥ t + 3` terms. That the surviving dependencies with `j' ≥ 1` are Young diagrams in `YD_t^w` is proved, not assumed. The membership `X(j, β; μ) ∈ 𝒟_t^unm` as a statement about derived categories is not formalized.
- **Section 6, the interlocking induction, on generating weights:** every twisted generator of `𝒜` satisfies `InA`, given Propositions 4.2, 4.3 and the absorption parts of Corollary 5.7 as inclusions of generators. The inclusions (2.7) and `𝒜_{T−1}(1) ⊆ Ã_T` are proved, not assumed.
- **Theorem 1.2, the final step, in any pretriangulated category:** if a triangulated subcategory `𝒜` contains `O` (`𝒪_X`), is closed under the twist, every object `X` sits in a distinguished triangle `F → X → A'` with `A' ∈ 𝒜` and `F` left orthogonal to `𝒜`, and every object with no nonzero morphism to any `twist^m(O)[i]` (`m ≥ 0`, `i ∈ ℤ`) is zero, then `𝒜` is everything. The last hypothesis is the detection that the paper draws from Serre vanishing and Orlov's theorem; neither theorem is proved here, and the closure under the twist on actual objects is not derived from the Section 6 row.

## Where a Lean proof takes another route

- **Theorem 5.6, Subcases 2a–2c.** The paper telescopes over the positions crossed by the inserted entry. The Lean proof writes the weighted sum `∑ 2(t − i) η_i` of a strictly decreasing vector as a function of its set of entries, `∑_{x, y} max(x, y) + ∑_x x`, so replacing `η_d` by `X'` changes the sum by `2(X' − η_d)` plus twice the sum of `max(X', η_i) − max(η_d, η_i)` over the `t − 1` unchanged entries, each term bounded directly.
- **Lemma 3.4.** The values of absolute value at least `a + l' + e` are counted on both sides; equality of the resulting strictly decreasing vectors follows from their equal ranges. The row concludes `γ = (a)^t`; the equality of the inner weights uses the Weyl chamber and is not part of it.

## What is outside the formalization

- Theorems 1.1, 1.2 and Corollary 1.3 themselves, Remark 1.4, and the results of Kuznetsov–Polishchuk, Kuznetsov, Kapranov, Samokhin and Orlov that they use.
- The Borel–Weil–Bott theorems (Theorems 2.1 and 2.2), Lemma 2.3 (branching), Proposition 2.4 (Clifford filtrations), (2.8), Theorem 3.2, Lemmas 3.3, 5.3, Propositions 4.2, 4.3, 5.2, 5.5 and Corollary 5.7 as statements about derived categories, and the sheaf-level parts of Lemmas 3.1, 3.4, 5.4, Theorem 4.1 and Proposition 5.1.

## How this release was checked

- `bash scripts/check.sh` exits with the three lines shown in [README.md](README.md).
- For each of the 25 theorems, `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` (see [AUDIT.md](AUDIT.md) for all 25; `PrintAxioms.lean` prints all 25); the two sign identities use only `propext` and `Quot.sound`. For the three theorems with explicit hypotheses abstracting the paper's geometric steps, this concerns the deduction; the hypotheses themselves are not proved.
- Lean's kernel replay re-checked every declaration of the library.
- The exported declarations were checked again in seven checker runs, and all seven passed: Lean's kernel in default and paranoid mode, Lean4Lean, con-leche, con-ron, and NanoDa (the bundled version 0.4.19 and version 0.4.32, two runs of one implementation).
- `lake comparator`, in standard mode and in `--paranoid` mode, each once with the bundled NanoDa and once with NanoDa 0.4.32, ended with `Your solution is okay!` each time.

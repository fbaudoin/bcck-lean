# Revised BCCK formalization review

The formalization targets the 3 December 2026 revision with TeX SHA-256 `1564fa5a1dc040c7680fa11d12ed980241bba2698b98c9ee0a19e35c51ecf713` and bibliography SHA-256 `ce7d92b8e8d20aff1c29165a995c1625576af0e46399a132a04adcdada30b4aa`. The ledger has 889 stable assertion IDs. Of these, 715 have Lean dispositions and 150 have documentary dispositions. The simulation subsection contributes 16 excluded rows. Eight rows from the earlier composition and positivity arguments are superseded. The original source index, manuscript, figures, bibliography and Lake pins remain available with their original hashes. [Revised TeX](../paper-revised/bcck-formalization-revision.tex) · [Current ledger](../notes/shared/bcck-assertions.json) · [Archived source index](../notes/shared/bcck-source-index.json)

## Who wrote and reviewed the formalization

The [README](../README.md#ai-disclosure) says how the Lean code was produced. The `reviewer` fields of the ledger are kept as they were written. They should be read as follows.

- **"Alexandre / …"** These reviews were carried out by AI agents, GPT-6.1 Sol and GPT-6.2 Sol, used by Alexandre Reber, a graduate student of Fabrice Baudoin. He assisted with the formalization and supervised it with him, but he did not carry out these reviews himself. Names such as "root assistant" or "parameters assistant" in these entries refer to the agents.
- **"Claude (AI assistant)"** These records were written by Claude Opus 5.6 and have not been reviewed by anyone else.
- **"Independent … review"** without a name. These records do not say who carried out the review.

In all of them "independent" means separate from the author of the proof concerned. It does not indicate a review from outside the project, and the records do not document one.

## Proof correspondence

- **Temporal covariance and Gaussian positivity.** `RevisedNoiseClaims` proves a.e.-in-time absolute spatial integrability and integrability of the signed pairing in time for actual temporal L² elements. It uses the original Riesz completion and admissible physical representatives. The positive-mean Ornstein–Uhlenbeck implication is proved for the original isonormal process and Gaussian coordinates. The white branch retains product-measure L². [Covariance and positivity module](../lean-bcck/BCCK/RevisedNoiseClaims.lean) · [Üstünel, Corollary 6.1.7](https://arxiv.org/pdf/1003.1649v2#page=66)
- **The mild class and Theorems A–D.** The proof clauses use the revised finite-window moment bound and actual adapted stochastic convolution. The remark’s energy estimates and genuine Itô membership cover both the white and colored branches. The bounded-class uniqueness proof uses the weighted difference on the original noise and a.e. equality at each fixed pair. The factorial Parseval identities and the conditional uniform-summability bridge keep the degree-zero heat contribution. The existing main statements retain the joint Hölder modification, the real-order rates, and the distinct moment thresholds. [Stochastic integrability](../lean-bcck/BCCK/RevisedMildMomentClass.lean) · [Weighted uniqueness](../lean-bcck/BCCK/AmendedWeightedUniqueness.lean) · [Second moments](../lean-bcck/BCCK/AmendedChaosSecondMoment.lean)
- **Structural Harnack and wBE.** The proof uses the original associated form and generator, all-start transition laws, Ahlfors estimates, and the killed-ball comparisons. The weak caloric class uses restricted spatial measure and the part-form test closure. The L² cutoff orbit has the original positive-time derivative, and continuous representatives retain the pointwise estimate by full support. Dominated convergence against the same heat kernel gives the result for every bounded profile. The 33 exact proof sources were rebuilt in isolation and independently matched to 269 scoped declaration audit records. [Application theorem](../lean-bcck/BCCK/SourceStandingHeatHarnackApplication.lean) · [Barlow–Grigor’yan–Kumagai, Theorem 3.1 and Corollary 4.2](https://www.math.uni-bielefeld.de/~grigor/bgkhar.pdf)
- **Chaos composition.** P151R-04 and P151R-05 use the exact finite split of the original shifted kernels and their disjoint-interval Wiener product, including order zero. The normalization is the full symmetric tensor averaging of the ordered heat factors. In P151R-07, the constant in the literal double sum is chosen before the absolute times and endpoints in each branch. The proof uses the factorial isometry to give the same coefficient-norm estimate on both intervals, and uses Chapman–Kolmogorov for the spatial majorant. The six composition modules passed the targeted audit of 145 declarations.
- **Gasket.** The canonical solution retains the amended mild class under the actual space-time and noise dilation, with the original normalized measure. The exact integer dilation, covariance and rate statements retain their previous verified bindings. The strict walk dimension of the canonical infinite gasket witnesses the revised Example 2.2 claim. [Moment-class dilation](../lean-bcck/BCCK/GasketAmendedMildDilation.lean) · [Strict walk dimension](../lean-bcck/BCCK/GasketWalkStrict.lean)

## Cited results

The adopted scope permits documented external results. The exact Ghosal–Lin rate is an explicit hypothesis on the actual one-dimensional flat white solution. The generator and white-noise normalization give the factor \(\beta^4/48\) in front of \(p^3-p\). The consequences for the actual rate family use uniqueness of the logarithmic limit, and the order-two rate has its own Lean proof. [Cited-rate interface](../lean-bcck/BCCK/CitedGhosalLinActualRate.lean) · [Ghosal–Lin, Theorem 1.1](https://arxiv.org/pdf/2007.06505#page=2)

The cited geometric settings are recorded with their measures, processes and metric hypotheses. In particular P031-04 takes the standard homothetic unbounded nested example with its geodesic shortest-path limit and the adjacency hypotheses of the cited construction. The Besov weak Bakry–Émery theorem's dimension restriction is recorded and the general structural estimate uses the separately proved Harnack argument. For the mild definition, the Heisenberg source supplies the Itô–Skorohod precedent. Its convolution continuity clause and the revised BCCK moment requirement belong to their respective definitions. · [Hambly–Kumagai, Appendix A](https://link.springer.com/content/pdf/10.1007/s00440-003-0284-0.pdf#page=42) · [Heisenberg PAM, Definition 4.5](https://www.math.purdue.edu/~stindel/publication/papers-online/ito-heisenberg.pdf)

## Verification evidence

The verifier checks both manuscript editions, the revised bibliography, revised label and span hashes, immutable original locators, the revised scope dispositions, all named Lean evidence, and the recorded source owners. Its regression tests separately exercise stale content, bad locators, absent candidate declarations, unapproved scope exclusions and false inheritance of earlier status. The Lean audit uses environment ownership to include public, private and generated declarations and checks recursive axiom dependencies. Targeted type dumps are retained with the scoped reviews.

Both preflight and the aggregate verifier passed in completeness mode. The full Lake build completed 12,403 jobs. The aggregate audit accepted 33,336 declarations and only `propext`, `Classical.choice` and `Quot.sound` in their recursive dependencies. The inputs retained their recorded hashes throughout the build and audit. All seven verifier regression tests passed. Installed pinned dependencies and existing build caches were reused, with source rehashing and fresh compilation of the promoted proofs.

Run the [verification workflow](../.github/workflows/verify.yml) to generate a report for this release. The release ledger preserves the stable IDs and locators and uses the repository manuscript filename.

## Release organization (v1.0.0)

The preceding verification counts are those of the original revised-manuscript
release; the new release must generate its own reports. The paper-level entry
point `BCCK.Paper` performs type and axiom checks for the principal declarations.
See the [paper review](paper-review.md), [current coverage projection](current-coverage.json),
[endpoint index](paper-endpoints.json) and [module guide](module-guide.md). The
[assertion ledger](../notes/shared/bcck-assertions.json) no longer contains the
planning fields of November 2026 (hypothesis and dependency notes, contracts,
proof stages, open questions and completion log), which were out of date. The
verifier checks that used only the contracts and the stage graph were removed
with them. Every location, declaration name and file hash was kept, and so was
the latest review record of each assertion. The previous file is preserved at tag
`v0.1.0`. The
release workflow checks all current source hashes and produces fresh evidence
for the exact release commit.

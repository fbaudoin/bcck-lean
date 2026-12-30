# Module guide

Import `BCCK.Paper` to obtain the principal statements of the revised paper.
The full library remains available through `import BCCK`, which deliberately
imports all released BCCK modules. The paper interface does not rename existing
modules or discard supporting proofs.

| Thematic entry point | Material |
| --- | --- |
| [`BCCK.Paper.Statements`](../lean-bcck/BCCK/Paper/Statements.lean) | Theorems A–D from the bundled Assumption 2.1, with noise-independent Lyapunov exponents |
| [`BCCK.Paper.Foundations`](../lean-bcck/BCCK/Paper/Foundations.lean) | Original form/semigroup and transition data; covariance and noise; structural wBE |
| [`BCCK.Paper.MildSolutions`](../lean-bcck/BCCK/Paper/MildSolutions.lean) | Theorem A, chaos, moments, positivity and genuine stochastic integrability |
| [`BCCK.Paper.Regularity`](../lean-bcck/BCCK/Paper/Regularity.lean) | Theorem B and caloric Hölder estimate |
| [`BCCK.Paper.Flow`](../lean-bcck/BCCK/Paper/Flow.lean) | Fundamental solution, kernel laws, composition and moment majorants |
| [`BCCK.Paper.Intermittency`](../lean-bcck/BCCK/Paper/Intermittency.lean) | Theorems C and D; cited exact one-dimensional rate |
| [`BCCK.Paper.Gasket`](../lean-bcck/BCCK/Paper/Gasket.lean) | Canonical gasket geometry, noise, mild solutions and scaling |

To inspect the principal statements and axiom dependencies from the repository
root:

```sh
cd lean-bcck
lake build
lake env lean BCCK/Paper.lean
```

The [paper review](paper-review.md) explains the correspondence to the paper's
hypotheses and quantifiers; the [endpoint index](paper-endpoints.json) names
its principal declarations. For individual assertions consult the current
[coverage projection](current-coverage.json), or the
[assertion ledger](../notes/shared/bcck-assertions.json) for the review records.

`paper_inventory.py` computes the transitive local source import closure from
actual import headers, including the bundled PAM modules; it lists both reached
and other modules. The result is generated in `build/lean-bcck/ci/full/paper-imports.json`.
This inventory measures source dependencies, not all elaborated declaration
edges. External Mathlib imports are a boundary. Modules outside the paper
closure are not necessarily unused: the assertion ledger and
comprehensive BCCK audit may use them. Do not remove them solely on this basis.
In version 1.0.0 the closure contains 1,303 of the 1,763 BCCK modules. To take
only the results of the paper from this library, take that closure.

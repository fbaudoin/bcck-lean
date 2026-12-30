# Changelog

## 1.0.0

First release organized around the paper. It targets the revision of 3 December 2026 in
[paper-revised/](paper-revised/README.md).

### Added

* [`BCCK.StandingAssumption`](lean-bcck/BCCK/StandingAssumption.lean): Assumption 2.1 of the paper
  as one structure. [`BCCK.GasketStanding`](lean-bcck/BCCK/GasketStanding.lean) proves it for the
  infinite Sierpiński gasket.
* [`BCCK.Paper.Statements`](lean-bcck/BCCK/Paper/Statements.lean): Theorems A–D and the moment
  estimate for the increments, stated from that structure.
* [`BCCK.NoiseLaw`](lean-bcck/BCCK/NoiseLaw.lean): solutions driven by two noises with the same
  covariance have the same moments. The Lyapunov exponents and the constants of Theorem D
  therefore no longer depend on the noise.
* [`BCCK.Paper`](lean-bcck/BCCK/Paper.lean) and its thematic modules, with checks of the principal
  statements and of their axioms in CI.
* The compiled manuscript, the [coverage inventory](docs/current-coverage.json), the
  [comparison with the paper](docs/paper-review.md), a citation file, metadata for Zenodo and
  [formalization.yaml](formalization.yaml).
* An AI disclosure and the acknowledgement of ERC funding.

### Changed

* The code, including the bundled PAM sources, the scripts and the documentation are under the
  Apache License 2.0. The manuscript stays under CC BY 4.0.
* The [assertion ledger](notes/shared/bcck-assertions.json) no longer contains the planning fields of
  November 2026. The [audit page](docs/formalization-audit.md) says who carried out the reviews.

No theorem of version 0.1.0 is removed or weakened.

## 0.1.0

First public version: the Lean sources, the assertion ledger and the verification scripts, under
CC BY 4.0.

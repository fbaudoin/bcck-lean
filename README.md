# BCCK Lean formalization

[![Verify formalization](https://github.com/fbaudoin/bcck-lean/actions/workflows/verify.yml/badge.svg)](https://github.com/fbaudoin/bcck-lean/actions/workflows/verify.yml)

Lean formalization of the principal mathematical results of the 3 December 2026 revision of *Intermittency for the parabolic Anderson model on spaces with sub-Gaussian heat kernel estimates* by Fabrice Baudoin, Hongyi Chen, Li Chen, and Søren Kjærsgaard.

- [Formalized manuscript (PDF)](paper-revised/bcck-formalization-revision.pdf) · [LaTeX source](paper-revised/bcck-formalization-revision.tex) · [revision note](paper-revised/README.md)
- [Original arXiv preprint](https://arxiv.org/abs/2610.20421v1) · [releases](https://github.com/fbaudoin/bcck-lean/releases)
- [Paper entry point](lean-bcck/BCCK/Paper.lean) · [module guide](docs/module-guide.md) · [paper-level statement review](docs/paper-review.md)

## Scope and theorem correspondence

The formalization targets the revised mild solution class with uniformly bounded second moments on each finite time window. It treats the admissible white and colored branches, including the fundamental random kernel and the canonical infinite Sierpiński gasket. The original arXiv v1 is archived under `references/`; it is not the exact formalization target.

The four main theorems are stated in [`BCCK.Paper.Statements`](lean-bcck/BCCK/Paper/Statements.lean) from one hypothesis `S : StandingAssumption X A V`, which is [Assumption 2.1](lean-bcck/BCCK/StandingAssumption.lean) of the paper. Each has a `_colored` part (`0 < α`) and a `_white` part (`α = 0`). The exponent λ_q(β) is a function of the standing data, α, β and q, and it is the logarithmic moment limit for every noise.

| Result | Paper-level statement (namespace `BCCK.StandingAssumption`) | Underlying declarations (namespace `BCCK`) |
| --- | --- | --- |
| A: existence, uniqueness, positivity and moments | `theoremA_colored`, `theoremA_white` | [`ColoredBoundedUniqueness.exists_unique_bounded`](lean-bcck/BCCK/ColoredBoundedUniqueness.lean), [`AmendedTheoremA`](lean-bcck/BCCK/AmendedTheoremA.lean), [finite-time moments](lean-bcck/BCCK/AmendedTheoremAMoments.lean) |
| B: Hölder continuity and moments of the increments | `theoremB_colored`, `theoremB_white`, `increment_moments_colored`, `increment_moments_white` | [`AmendedTheoremB`](lean-bcck/BCCK/AmendedTheoremB.lean), [colored increments](lean-bcck/BCCK/SourceColoredUniformMildIncrements.lean), [white increments](lean-bcck/BCCK/SourceWhiteUniformMildIncrements.lean) |
| C: real-order Lyapunov exponents | `theoremC_colored`, `theoremC_white` | [`AmendedTheoremC.exists_rate`](lean-bcck/BCCK/AmendedTheoremC.lean), [`SourceWhiteLyapunovRate.exists_rate`](lean-bcck/BCCK/SourceWhiteLyapunovRate.lean), [`NoiseLaw.chaos_moment_eq`](lean-bcck/BCCK/NoiseLaw.lean) |
| D: quantitative intermittency | `theoremD_colored`, `theoremD_white` | [`AmendedTheoremD.main`](lean-bcck/BCCK/AmendedTheoremD.lean), [`AmendedTheoremDWhite.main`](lean-bcck/BCCK/AmendedTheoremDWhite.lean) |
| Fundamental solution and flow | | [Paper flow interface](lean-bcck/BCCK/Paper/Flow.lean) |
| Infinite gasket satisfies Assumption 2.1 | | [`GasketStanding.exists_standingAssumption`](lean-bcck/BCCK/GasketStanding.lean) |
| Infinite gasket scaling | | [`GasketCanonicalSolutionDilation`](lean-bcck/BCCK/GasketCanonicalSolutionDilation.lean), [`GasketCanonicalRateDilation`](lean-bcck/BCCK/GasketCanonicalRateDilation.lean) |

The manuscript is divided into 889 assertions. The [coverage inventory](docs/current-coverage.json) gives for each one its status, its Lean declarations and a written explanation of the correspondence: 715 are formalized in Lean, 150 are documentary, 16 concern the simulations and figures and are excluded, and eight belong to arguments dropped in the revision. The completeness of this division has not been independently certified. External cited results are explicitly documented; they are not all independently proved in Lean. The [assertion ledger](notes/shared/bcck-assertions.json) and the [correspondence audit](docs/formalization-audit.md) contain the source locators, file hashes and review records. The scripts check hashes, declaration names and axioms. Whether a Lean statement expresses the sentence of the paper is a review judgement.

## Build and verify

Install [Elan](https://lean-lang.org/install/) and make `lake` available on your `PATH`. You also need Git, Bash, Python 3, a C compiler, and Internet access for the pinned dependencies. Lake uses Lean `v4.36.0-rc2`, Mathlib commit `079459b14868f2c41fe80848321a4f152c8739b3`, and the local [PAM sources](PAM-DEPENDENCIES.json). Keep `lean/` and `lean-bcck/` in the same checkout.

From the repository root, run the same verification as GitHub Actions:

```sh
bash lean-bcck/scripts/ci.sh
```

This checks the release manifest, verifier regression tests, exact source locators and current coverage projection; computes the paper import closure; downloads the pinned Mathlib cache; builds the full Lean library; checks recursive axiom dependencies (only `propext`, `Classical.choice` and `Quot.sound` are allowed for BCCK declarations); and emits the elaborated principal statements. Reports are written under `build/lean-bcck/ci/`. A first build may need about 20 GB of free disk space, including the toolchain and dependency cache.

For a Lean build and inspection of the principal statements alone:

```sh
cd lean-bcck
lake exe cache get
lake build
lake env lean BCCK/Paper.lean
```

Developers can import `BCCK` for the entire released library, or `BCCK.Paper` for the paper-facing entry point. The [module guide](docs/module-guide.md) lists the thematic imports. For the manuscript, use `latexmk -pdf -cd paper-revised/bcck-formalization-revision.tex` with a TeX Live installation. The checked-in PDF was compiled directly from the pinned TeX, bibliography and figure; the CI manuscript job separately rebuilds them.

## Releases and citation

See the [release procedure](docs/release-checklist.md) for producing a verified draft with permanent evidence, the source commit and checksums, and for archival. Use the [citation metadata](CITATION.cff) when citing the formalization; cite the associated paper as well.

## AI disclosure

The AI models GPT-6.1 Sol, GPT-6.2 Sol (OpenAI) and Claude Opus 5.5 (Anthropic) carried out the Lean formalization under the supervision of Fabrice Baudoin and of his graduate student Alexandre Reber, who also assisted with it. Work began with GPT-6.1 Sol. Claude Opus 5.6 was then used for polishing and checking. In that stage it also wrote the modules [`StandingAssumption`](lean-bcck/BCCK/StandingAssumption.lean), [`Paper.Statements`](lean-bcck/BCCK/Paper/Statements.lean), [`NoiseLaw`](lean-bcck/BCCK/NoiseLaw.lean) and [`GasketStanding`](lean-bcck/BCCK/GasketStanding.lean).

Lean checks the proofs, whoever wrote them. It does not check that the definitions and statements express those of the paper. The [paper review](docs/paper-review.md) and the [correspondence audit](docs/formalization-audit.md) discuss this point. Most of the recorded reviews were carried out by AI agents, and the records do not document an external review. The manuscript has a separate disclosure about its own preparation.

## Funding

![Funded by the European Union — European Research Council](docs/assets/eu-erc.svg)

This work is supported by the European Research Council (ERC) through the
[RanGe project](https://cordis.europa.eu/project/id/101199772)
(*Random dynamics and Geometric analysis*, grant agreement No. 101199772)
under the European Union’s Horizon Europe programme.

Funded by the European Union. Views and opinions expressed are however those
of the author(s) only and do not necessarily reflect those of the European
Union or the European Research Council Executive Agency. Neither the European
Union nor the granting authority can be held responsible for them.

## License and attribution

The BCCK formalization, its scripts and its documentation are released under the [Apache License 2.0](LICENSE). Two parts of the repository are under [Creative Commons Attribution 4.0 International](LICENSES/CC-BY-4.0.txt) instead:

- **The paper.** The manuscript in `paper-revised/`, the original preprint in `references/` and the passages of the paper quoted in `notes/` and `docs/` are the work of Fabrice Baudoin, Hongyi Chen, Li Chen, and Søren Kjærsgaard. [arXiv:2610.20421v1](https://arxiv.org/abs/2610.20421v1)
- **The bundled PAM sources in `lean/`.** They belong to Fabrice Baudoin and his coauthors, come from the Moment-growth snapshot `3cc99baf9b347ebcef5d1da462251ec7bb9445aa`, with the source hashes listed in [PAM provenance](PAM-DEPENDENCIES.json), and are released with permission under CC BY 4.0.

The version at tag `v0.1.0` was released under CC BY 4.0. Other third-party dependencies retain their respective licenses.

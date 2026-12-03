# BCCK Lean formalization

This repository formalizes the 3 December 2026 revision of *Intermittency for the parabolic Anderson model on spaces with sub-Gaussian heat kernel estimates* by Fabrice Baudoin, Hongyi Chen, Li Chen, and Søren Kjærsgaard. The [repository manuscript](paper-revised/bcck-formalization-revision.tex) is a revision of the [October 2026 arXiv preprint](https://arxiv.org/abs/2610.20421v1). See the [revision note](paper-revised/README.md) for the changes.

The [Lean entry point](lean-bcck/BCCK.lean) covers the in-scope mathematical results. The [assertion ledger](notes/shared/bcck-assertions.json) links the paper to Lean declarations and records cited premises and documentary dispositions. The simulation and figures are outside the formalization scope. The [correspondence audit](docs/formalization-audit.md) describes the scope and verification.

## Build and verify

Install [Elan](https://lean-lang.org/install/) and make `lake` available on your `PATH`. You also need Git, Bash, Python 3, a C compiler, and Internet access for the pinned dependencies. Lake uses Lean `v4.36.0-rc2`, Mathlib commit `079459b14868f2c41fe80848321a4f152c8739b3`, and the local [PAM sources](PAM-DEPENDENCIES.json). Keep `lean/` and `lean-bcck/` in the same checkout.

From the repository root, run the same verification as GitHub Actions.

```sh
bash lean-bcck/scripts/ci.sh
```

This checks the release manifest, runs the verifier tests and strict source preflight, downloads the pinned Mathlib cache, builds the full Lean library, and audits recursive axiom dependencies. Reports are written under `build/lean-bcck/ci/`. A first build compiles the bundled PAM and BCCK code and may need about 20 GB of free disk space, including the toolchain and dependency cache.

For a Lean build on its own, run the following from the repository root.

```sh
cd lean-bcck
lake exe cache get
lake build
```

For the repository manuscript, run `latexmk -pdf -cd paper-revised/bcck-formalization-revision.tex` with a TeX Live installation.

## License and attribution

The BCCK formalization and repository revision are released under [Creative Commons Attribution 4.0 International](LICENSE). The original preprint and its supplied source are attributed to Fabrice Baudoin, Hongyi Chen, Li Chen, and Søren Kjærsgaard under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [arXiv:2610.20421v1](https://arxiv.org/abs/2610.20421v1)

The bundled PAM sources come from the Moment-growth snapshot `3cc99baf9b347ebcef5d1da462251ec7bb9445aa` with the source hashes listed in [PAM provenance](PAM-DEPENDENCIES.json). The bundled snapshot is released with permission under [CC BY 4.0](LICENSE). Other third-party dependencies retain their respective licenses.

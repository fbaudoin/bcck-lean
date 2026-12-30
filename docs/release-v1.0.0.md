# BCCK Lean formalization v1.0.0

The formalization targets the 3 December 2026 revision of Fabrice Baudoin,
Hongyi Chen, Li Chen and Søren Kjærsgaard, *Intermittency for the parabolic
Anderson model on spaces with sub-Gaussian heat kernel estimates*.

Theorems A–D are stated in `BCCK.Paper.Statements` from one bundled form of
Assumption 2.1. The Lyapunov exponents and the constants in Theorem D do not
depend on the noise, and the infinite gasket is shown to satisfy the assumption.

The release retains the mathematical sources and pinned Lean/Mathlib/PAM
configuration, adds a paper-facing interface, thematic imports, a current
assertion inventory, a principal-statement review and compiled signature
checks. The manuscript PDF and source are included. The formalization covers
the principal mathematical results of the revised edition, within the
explicit scope: documented external results remain cited premises or
comparisons, and the simulation/figures are excluded from formal proof.

Release assets include the verified manuscript PDF, a ZIP archive of the
verification evidence (source preflight, complete build, recursive axiom audit,
paper signatures and local import closure), and SHA-256 checksums. The evidence
is generated for the release commit rather than copied from an older run.

Build from the checkout root with `bash lean-bcck/scripts/ci.sh`.
See the [repository README](https://github.com/fbaudoin/bcck-lean/blob/main/README.md).
The BCCK formalization is released under the Apache License 2.0. The manuscript
and the bundled PAM sources are under CC BY 4.0.

The Lean code was written with GPT-6.2 Sol and Claude Opus 5.5 under the
supervision of Fabrice Baudoin and his graduate student Alexandre, and Claude
Opus 5.6 was used for polishing and checking.

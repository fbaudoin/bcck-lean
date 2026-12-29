# BCCK Lean formalization v1.0.0

The formalization targets the 3 December 2026 revision of Fabrice Baudoin,
Hongyi Chen, Li Chen and Søren Kjærsgaard, *Intermittency for the parabolic
Anderson model on spaces with sub-Gaussian heat kernel estimates*.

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
Sources and repository revision: CC BY 4.0.

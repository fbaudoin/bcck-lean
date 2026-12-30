# v1.0.0

This Lean 4 library formalizes the main results of *Intermittency for the parabolic Anderson
model on spaces with sub-Gaussian heat kernel estimates* by Fabrice Baudoin, Hongyi Chen, Li Chen
and Søren Kjærsgaard, in the revision of 3 December 2026.

- **Theorems A–D** are stated in `BCCK.Paper.Statements` from one structure, which is Assumption 2.1
  of the paper: existence, uniqueness, chaos expansion and positivity of the mild solution (A),
  Hölder continuity (B), existence of the moment Lyapunov exponents of every real order p ≥ 1 (C),
  and their two-sided bounds with full intermittency (D). Colored noise and space-time white noise
  are both covered.
- **No theorem from the literature is assumed** in A–D. The constants in D do not depend on the
  noise, on β or on p.
- **The assumption is satisfiable:** it is proved for the infinite Sierpiński gasket.
- **Axioms:** only `propext`, `Classical.choice` and `Quot.sound`. No proof uses `sorry`.

The [README](https://github.com/fbaudoin/bcck-lean/blob/v1.0.0/README.md) states the theorems and
lists what is assumed and what is not formalized. The
[changelog](https://github.com/fbaudoin/bcck-lean/blob/v1.0.0/CHANGELOG.md) lists the changes since
v0.1.0.

The assets are the manuscript, the verification evidence generated for this commit (build, axiom
audit, principal statements and import closure) and SHA-256 checksums. To repeat the verification,
run `bash lean-bcck/scripts/ci.sh` from the root of the repository.

The BCCK formalization is under the Apache License 2.0. The manuscript and the bundled PAM sources
are under CC BY 4.0.

The AI models GPT-6.1 Sol, GPT-6.2 Sol and Claude Opus 5.5 carried out the Lean formalization under
the supervision of Fabrice Baudoin and Alexandre Reber. Claude Opus 5.6 polished and checked it, and
wrote the paper-level statements.

This work is supported by the European Research Council (ERC) through the RanGe project (grant
agreement No. 101199772) under the European Union's Horizon Europe programme.

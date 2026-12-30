# Intermittency for the parabolic Anderson model in Lean 4

[![Verify formalization](https://github.com/fbaudoin/bcck-lean/actions/workflows/verify.yml/badge.svg)](https://github.com/fbaudoin/bcck-lean/actions/workflows/verify.yml)

This Lean 4 library formalizes the main results of *Intermittency for the parabolic Anderson model on spaces with sub-Gaussian heat kernel estimates* by Fabrice Baudoin, Hongyi Chen, Li Chen and Søren Kjærsgaard ([arXiv:2610.20421](https://arxiv.org/abs/2610.20421)).

The parabolic Anderson model is the stochastic heat equation

$$
\partial_t u=\Delta u+\beta\,u\,\dot W_\alpha,\qquad u(0,\cdot)=u_0\in L^\infty(X,\mu).
$$

Here $\Delta$ is the generator of a strongly local regular Dirichlet form on an Ahlfors $d_h$-regular metric measure space $(X,d,\mu)$. Its heat kernel satisfies two-sided sub-Gaussian estimates with walk dimension $d_w\geq 2$. The Gaussian noise $W_\alpha$ is white in time. In space it is white for $\alpha=0$, and for $\alpha>0$ its covariance is the kernel of $(-\Delta)^{-2\alpha}$. For which $\alpha$ is the equation well posed, and how fast do the moments of $u$ grow?

[Paper (PDF)](paper-revised/bcck-formalization-revision.pdf) ·
[TeX source](paper-revised/bcck-formalization-revision.tex) ·
[Main statements](lean-bcck/BCCK/Paper/Statements.lean) ·
[Comparison with the paper](docs/paper-review.md) ·
[Module guide](docs/module-guide.md) ·
[Changelog](CHANGELOG.md)

## Main theorems

The declarations belong to the namespace `BCCK.StandingAssumption` and are in [`BCCK.Paper.Statements`](lean-bcck/BCCK/Paper/Statements.lean). Each theorem has a `_colored` form for $\alpha>0$ and a `_white` form for $\alpha=0$. The parameter $\alpha$ satisfies

$$
\frac{d_h}{2d_w}-\frac12<\alpha<\frac{d_h}{2d_w}
$$

in the colored case, and $d_h<d_w$ in the white case. Set $D=(1+2\alpha)d_w-d_h>0$.

| Paper | Mathematical content | Lean declarations |
| --- | --- | --- |
| A | There is a unique mild solution whose second moments are bounded on $(0,T]\times X$ for every $T$. It is given by its Wiener chaos expansion, and its moments of every real order $p\geq 2$ are bounded on $(0,T]\times X$. If $u_0\geq 0$ then $u(t,x)\geq 0$ a.s., and $u(t,x)>0$ a.s. if moreover $u_0\neq 0$ | `theoremA_colored`, `theoremA_white` |
| B | Under the weak Bakry–Émery condition $\mathrm{wBE}(\kappa)$, the solution has a jointly continuous modification that is locally Hölder continuous of every order below $D/(2d_w)$ in time and below $\min\lbrace\kappa,D/2\rbrace$ in space. The moments of its increments satisfy the corresponding estimate | `theoremB_colored`, `theoremB_white`, `increment_moments_colored`, `increment_moments_white` |
| C | For every real $p\geq 1$ and every nonzero nonnegative $u_0$, the limit $\lambda_p(\beta)=\lim_{t\to\infty}t^{-1}\log\mathbb E[u(t,x)^p]$ exists, is finite, and depends neither on $x$ nor on $u_0$ | `theoremC_colored`, `theoremC_white` |
| D | $\lambda_p(\beta)\leq C\,p\,(\beta^2(p-1))^{d_w/D}$ for $p\geq 2$ and $\lambda_p(\beta)\geq c\,p\,(\beta^2(p-1))^{d_w/D}$ for $p>1$. Moreover $\lambda_1(\beta)=0$, and $p\mapsto\lambda_p(\beta)/p$ is strictly increasing on $[1,\infty)$ and tends to $\infty$ | `theoremD_colored`, `theoremD_white` |

In D the constants $c$ and $C$ are chosen **before** $\beta$ and $p$. They depend only on $\alpha$ and on the data of the standing assumption. The exponent $\lambda_p(\beta)$ is defined without reference to a noise, and C holds for every noise with the given covariance and every solution in the class of A.

The library also contains the fundamental solution and its stochastic flow ([`BCCK.Paper.Flow`](lean-bcck/BCCK/Paper/Flow.lean)) and the infinite Sierpiński gasket, with the scaling identity in law of the solution under $(t,x)\mapsto(5^nt,2^nx)$, $n\in\mathbb Z$, and the resulting identity for $\lambda_p$ ([`BCCK.Paper.Gasket`](lean-bcck/BCCK/Paper/Gasket.lean)).

## What is assumed

* **The standing assumption.** All theorems start from one hypothesis `S : StandingAssumption X A V`, which is [Assumption 2.1](lean-bcck/BCCK/StandingAssumption.lean) of the paper. Its fields are the data and the properties listed there. Symmetry, conservativeness and the Chapman–Kolmogorov identity of the heat kernel are derived from them.
* **It is satisfiable.** [`GasketStanding.exists_standingAssumption`](lean-bcck/BCCK/GasketStanding.lean) proves the standing assumption for the infinite Sierpiński gasket, with its canonical Dirichlet form, heat kernel and diffusion.
* **Theorem B** takes $\mathrm{wBE}(\kappa)$ as a hypothesis, as in the paper. `StandingAssumption.exists_weakBakryEmery` proves that it always holds for some $\kappa\in(0,1)$ when $X$ is complete.
* **Cited results.** Theorems A–D do not take any theorem from the literature as a hypothesis. The exact formula of Ghosal and Lin on $\mathbb R$ is a hypothesis only in the comparison that follows Theorem D ([`CitedGhosalLinActualRate`](lean-bcck/BCCK/CitedGhosalLinActualRate.lean)). The named examples of spaces other than the gasket are cited in the paper and not formalized as instances of the assumption.
* **Edition of the paper.** The formalized text is the revision of 3 December 2026 in [paper-revised/](paper-revised/README.md). Unlike arXiv version 1, it includes the bound on second moments in the definition of a mild solution. Version 1 is kept in `references/`.

The simulations and figures of the paper are not formalized. The manuscript is divided into 889 assertions, and the [coverage inventory](docs/current-coverage.json) gives for each one its status, its Lean declarations and an explanation: 715 are formalized in Lean, 150 are documentary, 16 concern simulations and figures, and eight belong to arguments dropped in the revision. Whether a Lean statement expresses a sentence of the paper is a review judgement, and nobody has independently certified that the 889 assertions cover the whole text.

## Build and verify

Install [Elan](https://github.com/leanprover/elan) and run these commands. The versions of Lean and Mathlib are fixed in [lean-toolchain](lean-bcck/lean-toolchain) and [lake-manifest.json](lean-bcck/lake-manifest.json). A first build takes hours and about 20 GB of disk space.

```sh
git clone https://github.com/fbaudoin/bcck-lean.git
cd bcck-lean/lean-bcck
lake exe cache get
lake build BCCK.Paper
lake env lean BCCK/Paper.lean
```

The last command prints the principal statements and the axioms they depend on, which are `propext`, `Classical.choice` and `Quot.sound`. No proof uses `sorry`.

To run the same verification as GitHub Actions, use `bash lean-bcck/scripts/ci.sh` from the root of the repository. It needs Python 3. It builds the full library, checks the axioms of every declaration of `BCCK`, private ones included, and checks the release manifest and the coverage inventory.

## Use the library

```lean
import BCCK.Paper.Statements

open BCCK

#check @StandingAssumption.theoremA_colored
#check @StandingAssumption.theoremD_white
#check @StandingAssumption.coloredLyapunov
```

Both packages belong together: `lean-bcck/` contains the library `BCCK`, and `lean/` contains the library `PAM` on which it depends (stochastic integration, Gaussian analysis and the finite approximations of the gasket). The theorems above and the results in the [endpoint index](docs/paper-endpoints.json) use 1,303 of the 1,763 `BCCK` modules and 308 of the 310 `PAM` modules. `import BCCK` loads the whole library.

## Citation

For the mathematical results, cite the [paper](https://arxiv.org/abs/2610.20421). For the formalization, use the [software citation](CITATION.cff) and include the tag or commit you used. Version 1.0.0 is archived at [doi:10.5281/zenodo.25791694](https://doi.org/10.5281/zenodo.25791694), and [doi:10.5281/zenodo.25791693](https://doi.org/10.5281/zenodo.25791693) always resolves to the latest archived version. The [release procedure](docs/release-checklist.md) describes how a release is verified and archived.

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

The Lean code in `lean-bcck/` and `lean/`, the scripts and the documentation are released under the [Apache License 2.0](LICENSE).

The PAM sources in `lean/` belong to Fabrice Baudoin and his coauthors, who agreed to this license. They come from the Moment-growth snapshot `3cc99baf9b347ebcef5d1da462251ec7bb9445aa`, with the source hashes listed in [PAM provenance](PAM-DEPENDENCIES.json).

The paper is not covered by the Apache license. The manuscript in `paper-revised/`, the original preprint in `references/` and the passages of the paper quoted in `notes/` and `docs/` are the work of Fabrice Baudoin, Hongyi Chen, Li Chen and Søren Kjærsgaard, and are under [Creative Commons Attribution 4.0 International](LICENSES/CC-BY-4.0.txt) ([arXiv:2610.20421v1](https://arxiv.org/abs/2610.20421v1)).

The version at tag `v0.1.0` was released under CC BY 4.0. Other third-party dependencies retain their respective licenses.

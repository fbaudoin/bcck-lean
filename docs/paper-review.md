# Paper-level correspondence review

**Target:** the repository manuscript dated 3 December 2026; TeX SHA-256
`1564fa5a1dc040c7680fa11d12ed980241bba2698b98c9ee0a19e35c51ecf713`.
The original arXiv v1 is archived separately. No statement of the manuscript or
existing proof is changed by the release organization.

## Principal declarations

Theorems A–D are stated from the bundled
[Assumption 2.1](../lean-bcck/BCCK/StandingAssumption.lean) in
[`BCCK.Paper.Statements`](../lean-bcck/BCCK/Paper/Statements.lean). These are the statements to
read first; the table below lists the declarations they are derived from.

The [paper entry point](../lean-bcck/BCCK/Paper.lean) checks the elaborated types
and prints recursive axiom dependencies of each declaration in the
[endpoint index](paper-endpoints.json). The selected names below are their
canonical names, not aliases with weaker types. Full clause-level bindings,
source-line ranges and dispositions are in the [current coverage](current-coverage.json).

| Paper statement | Lean endpoint(s), in namespace `BCCK` | Source hypothesis / quantifier check |
| --- | --- | --- |
| A: existence and uniqueness | [`ColoredBoundedUniqueness.exists_unique_bounded`](../lean-bcck/BCCK/ColoredBoundedUniqueness.lean), [`AmendedTheoremA.White.exists_unique_amended`](../lean-bcck/BCCK/AmendedTheoremA.lean) | Given original isonormal data; uniformly bounded finite-window second moments for the colored competitor. White existence includes the same bound. Equality is a.s. for each fixed point, not simultaneous equality of arbitrary versions. |
| A: chaos, moments and positivity | [`AmendedTheoremA`](../lean-bcck/BCCK/AmendedTheoremA.lean), [`AmendedTheoremAMoments`](../lean-bcck/BCCK/AmendedTheoremAMoments.lean), [`WhiteChaosMomentRate`](../lean-bcck/BCCK/WhiteChaosMomentRate.lean) | Actual L² chaos on given noise, including degree zero. Real q ≥ 2 and bounded time windows; positivity uses nonnegative a.e. data and nonzero L∞ class, not pointwise nonzero representatives. |
| Mild integrability | [`RevisedMildMomentClass`](../lean-bcck/BCCK/RevisedMildMomentClass.lean) | The square-integrability bound and adaptedness give a genuine stochastic convolution, colored in the original negative Sobolev space and white in product L². |
| B: Hölder continuity | [`AmendedTheoremB.Colored.holder_modification` and `.White.holder_modification`](../lean-bcck/BCCK/AmendedTheoremB.lean) | A single jointly measurable modification is selected first, then an a.s. continuity event on which all strict temporal/spatial exponents on bounded positive-time cylinders hold. Closed-ball estimates imply the open-ball version. |
| Structural weak Bakry–Émery | [`SourceStandingHeatHarnackApplication.source`](../lean-bcck/BCCK/SourceStandingHeatHarnackApplication.lean) | Uses the same semigroup, form and generator, all-start transition laws, Ahlfors volume and two-sided sub-Gaussian bounds; concludes existence of the exponent and constant before time, points and bounded profile. |
| C: real-order Lyapunov exponents | [`AmendedTheoremC.exists_rate`](../lean-bcck/BCCK/AmendedTheoremC.lean), [`SourceWhiteLyapunovRate.exists_rate`](../lean-bcck/BCCK/SourceWhiteLyapunovRate.lean) | A finite real rate for each real q ≥ 1 precedes the point, measurable nonnegative nonzero bounded initial data and all eligible competitors. |
| D: quantitative intermittency | [`AmendedTheoremD.main`](../lean-bcck/BCCK/AmendedTheoremD.lean), [`AmendedTheoremDWhite.main`](../lean-bcck/BCCK/AmendedTheoremDWhite.lean) | Constants precede the coupling and real order; lower threshold q > 1, upper q ≥ 2, strict monotonicity on [1,∞) and divergence. The rate is identified by the actual logarithmic moment limits. |
| Fundamental kernel and flow | [Paper flow entry point](../lean-bcck/BCCK/Paper/Flow.lean), groups `kernel`, `kernel-laws` and `kernel-moments` | Interval-noise measurability, nonnegative kernels, deterministic-time disjoint-interval independence, stationarity, composition at fixed points/a.e. rows, reversal modulo null sets, and finite-order moment majorants. |
| Gasket well-posedness and scaling | [`GasketAmendedTheoremA`](../lean-bcck/BCCK/GasketAmendedTheoremA.lean), [`GasketCanonicalSolutionDilation`](../lean-bcck/BCCK/GasketCanonicalSolutionDilation.lean), [`GasketCanonicalRateDilation`](../lean-bcck/BCCK/GasketCanonicalRateDilation.lean) | Canonical form, normalized measure and heat kernel. Arbitrary integer dilations and joint indexed-family law, not just one-point distributions. Rate identity for real q ≥ 1. |

## Standing inputs and auxiliary binder review

* `GasketStanding.exists_standingAssumption` proves that the canonical infinite gasket satisfies
  `StandingAssumption` with its Hausdorff and walk dimensions. The bundled hypothesis is therefore
  satisfiable, and Theorems A–D apply to the gasket.
* `StandingAssumption` contains clauses (i), (ii), (iv) and (v) of Assumption 2.1. Unboundedness
  follows from the two volume bounds and clause (iii), `P_t 1 = 1`, from the transition laws.
  Local compactness and the geodesic property are not used. Completeness of `X` is an instance
  argument of the statements that use it (Theorem B and the existence of a wBE exponent).

* The heat kernel component record `SourceHeatKernelProperties.SemigroupData`
  carries the original L² semigroup, generator graph, self-adjointness and
  literal kernel representation. `TransitionData` carries all-start transition
  laws. The theorem `of_source_components` derives the nonnegative, symmetric,
  conservative, pointwise Chapman–Kolmogorov contract on the positive-time
  zero extension. It does not take kernel symmetry or CK as additional input.
* `AhlforsProper.properSpace`, `AhlforsSeparability.secondCountable_of_ahlfors`
  and `AhlforsMeasure.sigmaFinite` derive the corresponding spatial instances.
  The positive heat-kernel lower bound gives full support and strict positivity.
  The complete metric and diffusion path hypotheses are the standing ones.
* The colored noise exponents use r = d_h/d_w and the inequalities
  0 < α, 2α < r, 0 < 1+2α−r. These are precisely the positive-order branch
  of the manuscript's admissibility conditions; the white branch uses r < 1.
  See `Parameters` and `SourceWhiteMild.white_range`.
* `IsonormalData.Data` specifies the given measurable centered Gaussian field
  with the stated covariance and a.e. linearity. Its actual L² isometry,
  filtration and integral constructions are derived. Hilbert bases used in the
  construction are choices in the specified Hilbert spaces, not a covariance
  or stochastic-integral assumption. Completion of the probability space is
  the usual completion used for almost-sure and predictable representatives.
* The solution types use jointly measurable adapted literal weighted fields,
  not only abstract coefficient sequences. `RevisedMildMomentClass` derives
  genuine integration membership from the revised finite-window bound.
  Time-zero fields are a convention of the nonnegative-time Lean representation;
  the paper's values and uniqueness are at positive time.
* The older endpoints `AmendedTheoremC.exists_rate` and `AmendedTheoremD.main` choose the rate
  and the constants after the noise and the Hilbert basis. The paper-level statements remove
  this dependence. `NoiseLaw.chaos_moment_eq` shows that chaos sums with the same kernels have
  the same real moments for any two isonormal processes over the same Hilbert space, on any two
  complete probability spaces and with any two Hilbert bases. The exponents
  `StandingAssumption.coloredLyapunov` and `StandingAssumption.whiteLyapunov` are therefore
  functions of the standing data, α, β and q. `theoremC_colored` and `theoremC_white` identify
  them with the moment limits for every noise, and no noise occurs in `theoremD_colored` or
  `theoremD_white`. This is the dependence of constants stated before Theorem D in the paper.
* `increment_moments_colored` and `increment_moments_white` are the increment estimate of the
  theorem on Hölder regularity (`thm:Holder`), for every solution in the moment class. The
  constant is chosen after the standing data, α, the wBE exponent and constant, β, the time
  interval, the two orders, the moment order and a bound N ≥ ‖u₀‖_∞. It is chosen before the
  probability space, the noise and the initial condition.
* For the gasket, `GasketSourceHeatData` instantiates the original semigroup,
  generator, process and heat kernel contracts, and the canonical scaling
  theorem is about joint distributions on arbitrary indexed families.

## Scope and limits of this review

The 889 stable assertions have 715 Lean, 150 documentary, 16 excluded
simulation/figure, and eight superseded dispositions; zero remain pending in
the adopted revised scope. External results such as the general Ghosal–Lin
exact real-order identity, and general geometric examples, are documented
rather than silently added as logical axioms. The original paper's broader
mild-solution definition is not the target.

This review checks the source-level endpoint statements and their recorded
correspondences, with particular attention to quantifiers, same-noise
identification, and how the standing component data enter. It is not a new
independent atom-by-atom or kernel-level verification. The reproducible
verification commands check hashes, coverage dispositions, endpoint names,
elaborated types and recursive axiom dependencies; they do not automatically
prove that an English or LaTeX sentence is equivalent to a Lean proposition.
The ledger as it stood before the revision of its records, with the earlier
limitations and decisions, is preserved at tag `v0.1.0`. The completeness of the
division of the manuscript into 889 assertions has not been independently
certified.

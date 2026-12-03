module

public import PAM.HeatSourceFixedSign
public import PAM.BoundedHeatContinuity
public import PAM.BoundedHeatSolution

/-!
# The deterministic source associated with a covariance column

The column is an arbitrary real function; it need not be bounded or positive.
For nonnegative bounded physical initial data the heat mean has continuous time
sections and is nonnegative. Consequently its product with a fixed column has
integrable weighted time sections and a fixed sign at each vertex. This does not
identify the mean or the resulting convolution with any stochastic expectation.
-/

@[expose] public section

open MeasureTheory Set
open scoped Classical NNReal

namespace PAM.LocallyFiniteGraph.WeightedGraph

noncomputable section

variable {V : Type*} (G : WeightedGraph V)

/-- The paper's source `β m(s,y) Λ(y,z)`, with the fixed column supplied as `c`.
The existing heat curve is clamped to zero time at negative arguments. -/
def heatCovarianceSource (f : G.Bounded) (β : ℝ) (c : V → ℝ) (s : ℝ) (y : V) : ℝ :=
  β * (G.boundedHeatEvolution s f y).re * c y

/-- At nonnegative time the source uses exactly the original bounded physical kernel action. -/
theorem heatCovarianceSource_coe (f : G.Bounded) (β : ℝ) (c : V → ℝ)
    (t : ℝ≥0) (y : V) :
    G.heatCovarianceSource f β c t y = β * (G.boundedHeatOperator t f y).re * c y := by
  simp only [heatCovarianceSource, G.boundedHeatEvolution_coe]

/-- Every time section is continuous even when the spatial column is unbounded. -/
theorem continuous_heatCovarianceSource (f : G.Bounded) (β : ℝ) (c : V → ℝ) (y : V) :
    Continuous (fun s ↦ G.heatCovarianceSource f β c s y) := by
  have hc : Continuous (fun s : ℝ ↦ G.boundedHeatEvolution s f y) :=
    (lp.evalCLM ℂ (fun _ : V ↦ ℂ) ⊤ y).continuous.comp
      ((G.continuous_boundedHeatOperator_apply f).comp continuous_real_toNNReal)
  exact (continuous_const.mul (Complex.continuous_re.comp hc)).mul continuous_const

/-- Each kernel-weighted section is integrable on a finite time interval. No bound
on the covariance column or on the full signed source is assumed. -/
theorem integrable_heatCovarianceSource_section (f : G.Bounded) (β : ℝ) (c : V → ℝ)
    (T : ℝ) (x y : V) :
    Integrable (fun s ↦ G.heatTransitionKernel (T-s) x y *
      G.heatCovarianceSource f β c s y) (volume.restrict (Ioc 0 T)) := by
  exact (((G.continuous_heatTransitionKernel x y).comp
    (continuous_const.sub continuous_id)).mul
      (G.continuous_heatCovarianceSource f β c y)).integrableOn_Ioc

/-- Nonnegative physical initial data give a fixed sign in time at each vertex.
The sign may vary with the column, and even `β` is allowed to be signed. -/
theorem heatCovarianceSource_fixedSign (f : G.Bounded)
    (hf : ∀ y, (f y).im = 0 ∧ 0 ≤ (f y).re) (β : ℝ) (c : V → ℝ) (T : ℝ) (y : V) :
    (∀ᵐ s ∂volume.restrict (Ioc 0 T), 0 ≤ G.heatCovarianceSource f β c s y) ∨
      (∀ᵐ s ∂volume.restrict (Ioc 0 T), G.heatCovarianceSource f β c s y ≤ 0) := by
  have hm (s : ℝ) : 0 ≤ (G.boundedHeatEvolution s f y).re :=
    (G.boundedHeatOperator_nonneg (Real.toNNReal s) f hf y).2
  rcases le_total 0 (β * c y) with hc | hc
  · left
    exact Filter.Eventually.of_forall (fun s ↦ by
      dsimp only [heatCovarianceSource]
      nlinarith [mul_nonneg hc (hm s)])
  · right
    exact Filter.Eventually.of_forall (fun s ↦ by
      dsimp only [heatCovarianceSource]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hc (hm s)])

variable [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]

/-- The only remaining convergence hypothesis for the paper's deterministic source is
unconditional convergence of the signed integrated spatial series. -/
theorem integrable_heatCovarianceSource_of_summable (f : G.Bounded)
    (hf : ∀ y, (f y).im = 0 ∧ 0 ≤ (f y).re) (β : ℝ) (c : V → ℝ)
    (T : ℝ) (hT : 0 ≤ T) (x : V)
    (hsum : Summable (fun y ↦ ∫ s in (0 : ℝ)..T,
      G.heatTransitionKernel (T-s) x y * G.heatCovarianceSource f β c s y)) :
    Integrable (fun p : V × ℝ ↦ G.heatTransitionKernel (T-p.2) x p.1 *
      G.heatCovarianceSource f β c p.2 p.1)
      (Measure.count.prod (volume.restrict (Ioc 0 T))) :=
  G.integrable_heatSource_of_summable_fixedSign (G.heatCovarianceSource f β c)
    (fun y ↦ (G.continuous_heatCovarianceSource f β c y).measurable) T hT x
    (G.integrable_heatCovarianceSource_section f β c T x)
    (G.heatCovarianceSource_fixedSign f hf β c T) hsum

/-- A supplied finite-set sum value is the deterministic convolution value.
This conclusion makes no stochastic covariance identification. -/
theorem heatSourceConvolution_heatCovarianceSource_eq_of_hasSum (f : G.Bounded)
    (hf : ∀ y, (f y).im = 0 ∧ 0 ≤ (f y).re) (β : ℝ) (c : V → ℝ)
    (T : ℝ) (hT : 0 ≤ T) (x : V) (a : ℝ)
    (hsum : HasSum (fun y ↦ ∫ s in (0 : ℝ)..T,
      G.heatTransitionKernel (T-s) x y * G.heatCovarianceSource f β c s y) a) :
    G.heatSourceConvolution (G.heatCovarianceSource f β c) T x = a := by
  rw [G.heatSourceConvolution_eq_tsum _ T hT x
    (G.integrable_heatCovarianceSource_of_summable f hf β c T hT x hsum.summable)]
  exact hsum.tsum_eq

/-- The paper's deterministic source satisfies the original finite-row integral equation
at all earlier times, conditional on signed spatial convergence at the terminal time. -/
theorem heatCovarianceSource_integral_equation (f : G.Bounded)
    (hf : ∀ y, (f y).im = 0 ∧ 0 ≤ (f y).re) (β : ℝ) (c : V → ℝ)
    (T r : ℝ) (hr : 0 ≤ r) (hrT : r ≤ T)
    (hsum : ∀ x, Summable (fun y ↦ ∫ s in (0 : ℝ)..T,
      G.heatTransitionKernel (T-s) x y * G.heatCovarianceSource f β c s y)) (x : V) :
    G.heatSourceConvolution (G.heatCovarianceSource f β c) r x =
      (∫ s in (0 : ℝ)..r, G.heatCovarianceSource f β c s x) +
      ∫ s in (0 : ℝ)..r,
        (∑ z ∈ G.neighbors x, G.transition x z *
          G.heatSourceConvolution (G.heatCovarianceSource f β c) s z) -
          G.heatSourceConvolution (G.heatCovarianceSource f β c) s x :=
  G.heatSourceConvolution_integral_equation_of_le (G.heatCovarianceSource f β c)
    (fun y ↦ (G.continuous_heatCovarianceSource f β c y).measurable) T r hr hrT
    (fun z ↦ G.integrable_heatCovarianceSource_of_summable f hf β c T
      (hr.trans hrT) z (hsum z)) x

end

end PAM.LocallyFiniteGraph.WeightedGraph

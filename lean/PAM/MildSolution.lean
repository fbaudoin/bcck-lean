module

public import PAM.SingleSiteStochasticIntegral
public import PAM.L2StochasticLimit
public import PAM.HeatCovariancePairing
public import PAM.PredictableMomentBound
public import PAM.NNRealTimeIntegral

/-!
# Actual mild identities and their mean

The field is scalar and predictable on the original completed natural filtration.
Its spatial stochastic series consists of the constructed physical single-site
components. `HasSum` retains the net over every finite vertex subset. This is a
definition of a solution class and implications for its members, not existence.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal Topology

noncomputable section

namespace PAM.MildSolution

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- A predictable scalar field in the manuscript's uniform finite-horizon L² class.
The moment bound is an arbitrary finite upper bound, so no real supremum is used. -/
structure Field where
  value : ℝ≥0 → V → Ω → ℝ
  predictable : ∀ y, IsStronglyPredictable
    (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) (fun s ω ↦ value s y ω)
  sectionL2 : ∀ t y, MemLp (value t y) 2 μ
  momentBound : ∀ T : ℝ≥0, ∃ M : ℝ, 0 ≤ M ∧
    ∀ t : ℝ≥0, t ≤ T → ∀ y, (∫ ω, (value t y ω) ^ 2 ∂μ) ≤ M

/-- The deterministic real heat profile, as an actual constant scalar L² class. -/
def heatTerm (f : G.Bounded) (t : ℝ≥0) (x : V) : Lp ℝ 2 μ :=
  (show MemLp (fun _ : Ω ↦ (G.boundedHeatOperator t f x).re) 2 μ by
    have := N.gaussian.isProbabilityMeasure
    exact memLp_const _).toLp _

omit [μ.IsComplete] in
/-- The deterministic L² class has the prescribed physical value almost everywhere. -/
theorem heatTerm_ae_eq (f : G.Bounded) (t : ℝ≥0) (x : V) :
    heatTerm G N f t x =ᵐ[μ] (fun _ : Ω ↦ (G.boundedHeatOperator t f x).re) :=
  MemLp.coeFn_toLp _

omit [μ.IsComplete] in
/-- The expectation of the deterministic heat term is its physical value. -/
theorem integral_heatTerm (f : G.Bounded) (t : ℝ≥0) (x : V) :
    (∫ ω, heatTerm G N f t x ω ∂μ) = (G.boundedHeatOperator t f x).re := by
  have := N.gaussian.isProbabilityMeasure
  rw [integral_congr_ae (heatTerm_ae_eq G N f t x)]
  simp

namespace Field

variable {N} (u : Field N)

/-- Every scalar time section as its genuine L² class. -/
def sectionLp (t : ℝ≥0) (x : V) : Lp ℝ 2 μ :=
  (u.sectionL2 t x).toLp (u.value t x)

/-- The L² representative retains the original supplied scalar field a.e. -/
theorem sectionLp_ae_eq (t : ℝ≥0) (x : V) :
    u.sectionLp t x =ᵐ[μ] u.value t x :=
  (u.sectionL2 t x).coeFn_toLp

/-- The manuscript moment class supplies local scalar product energy. This is
proved before the stochastic component is defined, including covariance-null sites. -/
theorem localL2 (y : V) (T : ℝ≥0) :
    MemLp ((Ioc 0 T ×ˢ univ).indicator (fun p : ℝ≥0 × Ω ↦ u.value p.1 y p.2)) 2
      (HilbertStepEnergy.timeMeasure.prod μ) := by
  have := N.gaussian.isProbabilityMeasure
  rcases u.momentBound T with ⟨M, _, hM⟩
  exact PredictableMomentBound.memLp_horizon_of_moment_bound _
    (fun s ω ↦ u.value s y ω) (u.predictable y) (fun t ↦ u.sectionL2 t y)
    T M (fun t ht ↦ hM t ht y)

/-- The constructed single-site stochastic heat component with the original masses. -/
def component (β : ℝ) (t : ℝ≥0) (x y : V) : Lp ℝ 2 μ :=
  SingleSiteStochasticIntegral.component G N (fun s ω ↦ u.value s y ω)
    (u.predictable y) (u.localL2 y) β t x y

/-- Each actual stochastic heat component is centered. -/
theorem component_mean_zero (β : ℝ) (t : ℝ≥0) (x y : V) :
    (∫ ω, u.component G β t x y ω ∂μ) = 0 :=
  SingleSiteStochasticIntegral.component_mean_zero G N _ _ _ β t x y

end Field

/-- An actual mild solution: the constructed spatial stochastic series converges
unconditionally in L² to the physical field minus its deterministic heat term. -/
structure Solution (f : G.Bounded) (β : ℝ) where
  field : Field N
  mild : ∀ t x, HasSum (field.component G β t x)
    (field.sectionLp t x - heatTerm G N f t x)

namespace Solution

variable {G N} {f : G.Bounded} {β : ℝ} (S : Solution G N f β)

/-- The original scalar predictable field of a mild solution. -/
def value : ℝ≥0 → V → Ω → ℝ := S.field.value

/-- Expectation passes through the actual unconditional L² mild sum. -/
theorem mean (t : ℝ≥0) (x : V) :
    (∫ ω, S.value t x ω ∂μ) = (G.boundedHeatOperator t f x).re := by
  have := N.gaussian.isProbabilityMeasure
  have hz := L2StochasticLimit.integral_eq_zero_of_hasSum
    (S.field.component G β t x) (S.field.sectionLp t x - heatTerm G N f t x)
    (S.mild t x) (S.field.component_mean_zero G β t x)
  have hsub : (∫ ω, (S.field.sectionLp t x - heatTerm G N f t x) ω ∂μ) =
      (∫ ω, S.value t x ω ∂μ) - (G.boundedHeatOperator t f x).re := by
    have hiU : Integrable (S.field.sectionLp t x) μ :=
      (Lp.memLp (S.field.sectionLp t x)).integrable (by norm_num)
    have hiD : Integrable (heatTerm G N f t x) μ :=
      (Lp.memLp (heatTerm G N f t x)).integrable (by norm_num)
    rw [integral_congr_ae (Lp.coeFn_sub _ _)]
    change (∫ ω, S.field.sectionLp t x ω - heatTerm G N f t x ω ∂μ) = _
    rw [integral_sub hiU hiD,
      integral_congr_ae (S.field.sectionLp_ae_eq t x), integral_heatTerm]
    rfl
  exact sub_eq_zero.mp (hsub.symm.trans hz)

end Solution

end PAM.MildSolution

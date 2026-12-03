module

public import PAM.ElementaryItoIsometry

/-!
# Orthogonality of predictable increments on successive intervals

Coefficients may be unbounded L² random variables. The later coefficient can
depend on the entire completed spatial past, including the earlier increment.
The centered future increment is factored out only after the product of the
two past factors has been proved integrable.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace PAM.PredictableOrthogonality

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]

/-- An elementary predictable increment is L², with independence derived from
the full Gaussian law on the completed spatial filtration. -/
theorem step_memLp (W : ℝ≥0 → V → Ω → ℝ) (Λ : V → V → ℝ)
    (hWm : ∀ t x, Measurable (W t x))
    (hG : IsGaussianProcess (fun p : ℝ≥0 × V ↦ W p.1 p.2) μ)
    (hcenter : ∀ t x, (∫ ω, W t x ω ∂μ) = 0)
    (hmoment : ∀ s t x y,
      (∫ ω, W s x ω * W t y ω ∂μ) = min (s : ℝ) t * Λ x y)
    {a b : ℝ≥0} (hab : a ≤ b) (y : V) (H : Ω → ℝ)
    (hHm : Measurable[SpatialNoiseFiltration.completedNatural W hWm μ a] H)
    (hH : MemLp H 2 μ) :
    MemLp (fun ω ↦ H ω * (W b y ω - W a y ω)) 2 μ := by
  have hp := SimpleStochasticIntegral.indepFun_of_past
    (SpatialNoiseFiltration.indep_completedNatural_pair W Λ hWm hG hcenter hmoment
      hab hab y y) hHm
  exact IndependentL2.memLp_mul (hp.comp measurable_id measurable_fst) hH
    ((hG.hasGaussianLaw_eval (b, y)).memLp_two.sub
      (hG.hasGaussianLaw_eval (a, y)).memLp_two)

/-- Elementary predictable increments have zero expectation, with their
integrability obtained from the L² inputs and derived independence. -/
theorem step_integral_eq_zero (W : ℝ≥0 → V → Ω → ℝ) (Λ : V → V → ℝ)
    (hWm : ∀ t x, Measurable (W t x))
    (hG : IsGaussianProcess (fun p : ℝ≥0 × V ↦ W p.1 p.2) μ)
    (hcenter : ∀ t x, (∫ ω, W t x ω ∂μ) = 0)
    (hmoment : ∀ s t x y,
      (∫ ω, W s x ω * W t y ω ∂μ) = min (s : ℝ) t * Λ x y)
    {a b : ℝ≥0} (hab : a ≤ b) (y : V) (H : Ω → ℝ)
    (hHm : Measurable[SpatialNoiseFiltration.completedNatural W hWm μ a] H)
    (hH : MemLp H 2 μ) :
    (∫ ω, H ω * (W b y ω - W a y ω) ∂μ) = 0 := by
  have := hG.isProbabilityMeasure
  have ha := (hG.hasGaussianLaw_eval (a, y)).memLp_two
  have hb := (hG.hasGaussianLaw_eval (b, y)).memLp_two
  have hzero : (∫ ω, W b y ω - W a y ω ∂μ) = 0 := by
    rw [integral_sub (hb.integrable (by norm_num)) (ha.integrable (by norm_num)),
      hcenter, hcenter, sub_self]
  have hp := SimpleStochasticIntegral.indepFun_of_past
    (SpatialNoiseFiltration.indep_completedNatural_pair W Λ hWm hG hcenter hmoment
      hab hab y y) hHm
  exact (IndependentL2.integrable_mul_and_integral_eq_zero
    (hp.comp measurable_id measurable_fst) (hH.integrable (by norm_num))
    ((hb.sub ha).integrable (by norm_num)) hzero).2

/-- Once both endpoints lie in the past, the whole earlier predictable
increment is measurable there. No path regularity is required. -/
theorem measurable_step_terminal (W : ℝ≥0 → V → Ω → ℝ)
    (hWm : ∀ t x, Measurable (W t x)) {a b c : ℝ≥0}
    (hac : a ≤ c) (hbc : b ≤ c) (y : V) (H : Ω → ℝ)
    (hHm : Measurable[SpatialNoiseFiltration.completedNatural W hWm μ a] H) :
    Measurable[SpatialNoiseFiltration.completedNatural W hWm μ c]
      (fun ω ↦ H ω * (W b y ω - W a y ω)) := by
  exact (hHm.mono ((SpatialNoiseFiltration.completedNatural W hWm μ).mono hac) le_rfl).mul
    ((SpatialNoiseFiltration.measurable_completedNatural W hWm hbc y).sub
      (SpatialNoiseFiltration.measurable_completedNatural W hWm hac y))

/-- Every L² variable measurable in the completed past is orthogonal to a
later predictable increment with an arbitrary L² past coefficient. The
product of the two past variables need only be L¹. -/
theorem past_mul_step_integral_eq_zero (W : ℝ≥0 → V → Ω → ℝ) (Λ : V → V → ℝ)
    (hWm : ∀ t x, Measurable (W t x))
    (hG : IsGaussianProcess (fun p : ℝ≥0 × V ↦ W p.1 p.2) μ)
    (hcenter : ∀ t x, (∫ ω, W t x ω ∂μ) = 0)
    (hmoment : ∀ s t x y,
      (∫ ω, W s x ω * W t y ω ∂μ) = min (s : ℝ) t * Λ x y)
    {c d : ℝ≥0} (hcd : c ≤ d) (z : V) (X K : Ω → ℝ)
    (hXm : Measurable[SpatialNoiseFiltration.completedNatural W hWm μ c] X)
    (hKm : Measurable[SpatialNoiseFiltration.completedNatural W hWm μ c] K)
    (hX : MemLp X 2 μ) (hK : MemLp K 2 μ) :
    (∫ ω, X ω * (K ω * (W d z ω - W c z ω)) ∂μ) = 0 := by
  have := hG.isProbabilityMeasure
  have hc := (hG.hasGaussianLaw_eval (c, z)).memLp_two
  have hd := (hG.hasGaussianLaw_eval (d, z)).memLp_two
  have hzero : (∫ ω, W d z ω - W c z ω ∂μ) = 0 := by
    rw [integral_sub (hd.integrable (by norm_num)) (hc.integrable (by norm_num)),
      hcenter, hcenter, sub_self]
  have hp := SimpleStochasticIntegral.indepFun_of_past
    (SpatialNoiseFiltration.indep_completedNatural_pair W Λ hWm hG hcenter hmoment
      hcd hcd z z) (hXm.mul hKm)
  have hf := IndependentL2.integrable_mul_and_integral_eq_zero
    (hp.comp measurable_id measurable_fst) (hX.integrable_mul hK)
    ((hd.sub hc).integrable (by norm_num)) hzero
  simpa only [Function.comp_apply, id_eq, Pi.mul_apply, mul_assoc] using hf.2

/-- Predictable increments on successive intervals are orthogonal even when
the later coefficient depends on the entire earlier increment. -/
theorem cross_interval_integral_eq_zero (W : ℝ≥0 → V → Ω → ℝ) (Λ : V → V → ℝ)
    (hWm : ∀ t x, Measurable (W t x))
    (hG : IsGaussianProcess (fun p : ℝ≥0 × V ↦ W p.1 p.2) μ)
    (hcenter : ∀ t x, (∫ ω, W t x ω ∂μ) = 0)
    (hmoment : ∀ s t x y,
      (∫ ω, W s x ω * W t y ω ∂μ) = min (s : ℝ) t * Λ x y)
    {a b c d : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (y z : V) (H K : Ω → ℝ)
    (hHm : Measurable[SpatialNoiseFiltration.completedNatural W hWm μ a] H)
    (hKm : Measurable[SpatialNoiseFiltration.completedNatural W hWm μ c] K)
    (hH : MemLp H 2 μ) (hK : MemLp K 2 μ) :
    (∫ ω, (H ω * (W b y ω - W a y ω)) *
      (K ω * (W d z ω - W c z ω)) ∂μ) = 0 := by
  exact past_mul_step_integral_eq_zero W Λ hWm hG hcenter hmoment hcd z
    (fun ω ↦ H ω * (W b y ω - W a y ω)) K
    (measurable_step_terminal W hWm (hab.trans hbc) hbc y H hHm) hKm
    (step_memLp W Λ hWm hG hcenter hmoment hab y H hHm hH) hK

end PAM.PredictableOrthogonality

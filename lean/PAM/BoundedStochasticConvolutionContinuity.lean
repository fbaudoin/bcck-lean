module

public import PAM.BoundedStochasticConvolution
public import PAM.HorizonContinuity
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Terminal-time continuity of the actual stochastic heat components

The integrand changes with the terminal heat parameter. Its finite cutoff is
controlled in product L² by a fixed larger heat row; dominated convergence
also treats the moving cutoff boundary, which is product null.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace PAM.BoundedStochasticConvolution

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

private def heatCutoff (u : MildSolution.Field N) (β : ℝ) (t : ℝ≥0) (x y : V) :
    ElementaryPredictableLp.Target G N :=
  LocallyPredictableLp.horizon
    (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ t
    (SingleSiteStochasticIntegral.field G N
      (fun s ω ↦ SingleSiteStochasticIntegral.heatMultiplier G β t x y s * u.value s y ω)
      (SingleSiteStochasticIntegral.stronglyPredictable_heatCoefficient G N
        (fun s ω ↦ u.value s y ω) (u.predictable y) β t x y)
      (SingleSiteStochasticIntegral.memLp_heatCoefficient G N
        (fun s ω ↦ u.value s y ω) (u.predictable y) (u.localL2 y) β t x y) y)

private def heatCutoffValue (u : MildSolution.Field N) (β : ℝ)
    (t : ℝ≥0) (x y : V) (p : ℝ≥0 × Ω) :=
  (Ioc 0 t ×ˢ univ).indicator
    (fun p : ℝ≥0 × Ω ↦
      (β * G.heatTransitionKernel ((t : ℝ) - p.1) x y * u.value p.1 y p.2) •
        CoordinateNoiseIntegral.vector G N y) p

private theorem heatCutoff_ae_eq (u : MildSolution.Field N) (β : ℝ)
    (t : ℝ≥0) (x y : V) :
    (heatCutoff G N u β t x y).val =ᵐ[HilbertStepEnergy.timeMeasure.prod μ]
      heatCutoffValue G N u β t x y := by
  exact (LocallyPredictableLp.horizon_ae_eq _ μ t _).trans
    ((SingleSiteStochasticIntegral.field_ae_eq G N _ _ _ y).indicator)

private theorem norm_heatCutoffValue_le (u : MildSolution.Field N) (β : ℝ)
    (R t : ℝ≥0) (ht : t ≤ R) (x y : V) (p : ℝ≥0 × Ω) :
    ‖heatCutoffValue G N u β t x y p‖ ≤
      (|β| * Real.exp R * G.heatTransitionKernel R x y) *
        ‖(Ioc 0 R ×ˢ univ).indicator
          (fun p : ℝ≥0 × Ω ↦
            u.value p.1 y p.2 • CoordinateNoiseIntegral.vector G N y) p‖ := by
  by_cases hp : p ∈ Ioc 0 t ×ˢ (univ : Set Ω)
  · have hpR : p ∈ Ioc 0 R ×ˢ (univ : Set Ω) :=
      ⟨⟨hp.1.1, hp.1.2.trans ht⟩, hp.2⟩
    rw [heatCutoffValue, indicator_of_mem hp, indicator_of_mem hpR]
    have hcomp := heatTransitionKernel_le G R (R - (t - p.1))
      (tsub_le_self) x y
    have htime : (R : ℝ) - (R - (t - p.1) : ℝ≥0) = (t : ℝ) - p.1 := by
      rw [NNReal.coe_sub (le_trans (tsub_le_self) ht),
        NNReal.coe_sub hp.1.2]
      ring
    rw [htime] at hcomp
    have hn := G.heatTransitionKernel_nonneg ((t : ℝ) - p.1)
      (sub_nonneg.mpr (show (p.1 : ℝ) ≤ t from hp.1.2)) x y
    simp only [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hn]
    calc
      _ = |β| * G.heatTransitionKernel ((t : ℝ) - p.1) x y *
          (|u.value p.1 y p.2| * ‖CoordinateNoiseIntegral.vector G N y‖) := by ring
      _ ≤ |β| * (Real.exp R * G.heatTransitionKernel R x y) *
          (|u.value p.1 y p.2| * ‖CoordinateNoiseIntegral.vector G N y‖) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcomp (abs_nonneg _))
          (mul_nonneg (abs_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  · rw [heatCutoffValue, indicator_of_notMem hp, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
      (G.heatTransitionKernel_nonneg R R.coe_nonneg x y)) (norm_nonneg _)

private theorem stronglyMeasurable_heatCutoffValue (u : MildSolution.Field N) (β : ℝ)
    (t : ℝ≥0) (x y : V) : StronglyMeasurable (heatCutoffValue G N u β t x y) := by
  exact (((SingleSiteStochasticIntegral.stronglyPredictable_heatCoefficient G N
    (fun s ω ↦ u.value s y ω) (u.predictable y) β t x y).smul_const
      (CoordinateNoiseIntegral.vector G N y)).mono
        (PredictableHilbertLp.predictable_le _)).indicator
          (measurableSet_Ioc.prod MeasurableSet.univ)

private theorem tendsto_heatCutoff (u : MildSolution.Field N) (β : ℝ)
    (t : ℝ≥0) (x y : V) :
    Tendsto (fun a : ℝ≥0 ↦ heatCutoff G N u β a x y) (𝓝 t)
      (𝓝 (heatCutoff G N u β t x y)) := by
  have := N.gaussian.isProbabilityMeasure
  let R := t + 1
  have htR : t ≤ R := le_add_of_nonneg_right zero_le_one
  let D := |β| * Real.exp R * G.heatTransitionKernel R x y
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    (G.heatTransitionKernel_nonneg R R.coe_nonneg x y)
  let base := (Ioc 0 R ×ˢ (univ : Set Ω)).indicator
    (fun p : ℝ≥0 × Ω ↦ u.value p.1 y p.2 • CoordinateNoiseIntegral.vector G N y)
  have hbase : MemLp base 2 (HilbertStepEnergy.timeMeasure.prod μ) :=
    PredictableScalarMultiplier.memLp_horizon_smul (fun s ω ↦ u.value s y ω)
      (CoordinateNoiseIntegral.vector G N y) (u.localL2 y) R
  let dom := fun p ↦ (2 * D) • base p
  have hdom : MemLp dom 2 (HilbertStepEnergy.timeMeasure.prod μ) :=
    hbase.const_smul (2 * D)
  let cut := fun a ↦ heatCutoffValue G N u β (min a R) x y
  let ref := heatCutoffValue G N u β t x y
  have hcap : Tendsto (fun a : ℝ≥0 ↦ min a R) (𝓝 t) (𝓝 t) := by
    simpa only [min_eq_left htR] using
      (show Continuous (fun a : ℝ≥0 ↦ min a R) from
        continuous_id.min continuous_const).continuousAt.tendsto (x := t)
  have heLp : Tendsto (fun a : ℝ≥0 ↦ eLpNorm (cut a - ref) 2
      (HilbertStepEnergy.timeMeasure.prod μ)) (𝓝 t) (𝓝 0) := by
    apply HorizonContinuity.tendsto_eLpNorm_zero _ dom hdom
    · intro a
      exact (stronglyMeasurable_heatCutoffValue G N u β (min a R) x y).aestronglyMeasurable.sub
        (stronglyMeasurable_heatCutoffValue G N u β t x y).aestronglyMeasurable
    · intro a p
      calc
        ‖(cut a - ref) p‖ ≤ ‖cut a p‖ + ‖ref p‖ := norm_sub_le _ _
        _ ≤ D * ‖base p‖ + D * ‖base p‖ := add_le_add
          (norm_heatCutoffValue_le G N u β R (min a R) (min_le_right _ _) x y p)
          (norm_heatCutoffValue_le G N u β R t htR x y p)
        _ = ‖dom p‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]; ring
    · have hae : ∀ᵐ p : ℝ≥0 × Ω ∂HilbertStepEnergy.timeMeasure.prod μ, p.1 ≠ t := by
        rw [ae_iff]
        simpa using HorizonContinuity.boundary_null (μ := μ) t
      filter_upwards [hae] with p hp
      by_cases hp0 : p.1 = 0
      · apply tendsto_const_nhds.congr'
        apply Eventually.of_forall
        intro a
        simp [cut, ref, heatCutoffValue, hp0]
      rcases lt_or_gt_of_ne hp with hpt | htp
      · have hp0' : 0 < p.1 := bot_lt_iff_ne_bot.mpr hp0
        have hc := ((G.continuous_heatTransitionKernel x y).continuousAt.tendsto.comp
          ((NNReal.continuous_coe.continuousAt.tendsto.comp hcap).sub_const
            (p.1 : ℝ))).const_mul β
        have hv := (hc.mul_const (u.value p.1 y p.2)).smul_const
          (CoordinateNoiseIntegral.vector G N y)
        have hsub := hv.sub (tendsto_const_nhds (x :=
          (β * G.heatTransitionKernel ((t : ℝ) - p.1) x y * u.value p.1 y p.2) •
            CoordinateNoiseIntegral.vector G N y))
        simp only [sub_self] at hsub
        apply hsub.congr'
        filter_upwards [hcap.eventually (eventually_gt_nhds hpt)] with a ha
        simp [cut, ref, heatCutoffValue, hp0', hpt.le, ha.le]
      · apply tendsto_const_nhds.congr'
        filter_upwards [hcap.eventually (eventually_lt_nhds htp)] with a ha
        simp [cut, ref, heatCutoffValue, not_le.mpr htp, not_le.mpr ha]
  have htarget : Tendsto (fun a : ℝ≥0 ↦ heatCutoff G N u β (min a R) x y) (𝓝 t)
      (𝓝 (heatCutoff G N u β t x y)) := by
    rw [tendsto_subtype_rng, Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    apply heLp.congr'
    apply Eventually.of_forall
    intro a
    exact (eLpNorm_congr_ae ((heatCutoff_ae_eq G N u β (min a R) x y).sub
      (heatCutoff_ae_eq G N u β t x y))).symm
  apply htarget.congr'
  filter_upwards [eventually_lt_nhds (lt_add_one t)] with a ha
  rw [min_eq_left ha.le]

/-- Each actual heat component is continuous in stochastic L² as its terminal
heat-kernel parameter and its integration horizon change together. -/
theorem continuous_component (u : MildSolution.Field N) (β : ℝ) (x y : V) :
    Continuous (fun t : ℝ≥0 ↦ u.component G β t x y) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (FullPredictableIntegral.integral G N).continuous.continuousAt.tendsto.comp
    (tendsto_heatCutoff G N u β t x y)

/-- Each component is measurable with respect to its actual terminal completed past. -/
theorem aestronglyMeasurable_component (u : MildSolution.Field N) (β : ℝ)
    (t : ℝ≥0) (x y : V) :
    AEStronglyMeasurable[SpatialNoiseFiltration.completedNatural N.W N.measurable μ t]
      (u.component G β t x y) μ :=
  LocalStochasticIntegral.aestronglyMeasurable_atTime G N t _

/-- A single fixed heat row dominates every component on a finite time horizon. -/
theorem norm_component_le_on_horizon (u : MildSolution.Field N) (β : ℝ)
    (R t : ℝ≥0) (ht : t ≤ R) (x y : V) (L M : ℝ)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hdiag : N.covariance y y ≤ L)
    (hbound : ∀ s ≤ R, (∫ ω, (u.value s y ω) ^ 2 ∂μ) ≤ M) :
    ‖u.component G β t x y‖ ≤
      (Real.sqrt (L * β ^ 2 * Real.exp R ^ 2 * ((R : ℝ) * M)) * Real.exp R) *
        G.heatTransitionKernel R x y := by
  have hBi : IntegrableOn (fun _ : ℝ≥0 ↦ M) (Ioc 0 t)
      HilbertStepEnergy.timeMeasure := integrableOn_const (by
    rw [HilbertStepEnergy.timeMeasure_Ioc]
    exact ENNReal.ofReal_ne_top)
  have hn := norm_component_le G N u β t x y L hL hdiag (fun _ ↦ M)
    (fun _ _ ↦ hM) hBi (fun s hs ↦ hbound s (hs.2.trans ht))
  have htR : (t : ℝ) ≤ R := ht
  have hmul : L * β ^ 2 * Real.exp t ^ 2 * ((t : ℝ) * M) ≤
      L * β ^ 2 * Real.exp R ^ 2 * ((R : ℝ) * M) := by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr htR) 2) (by positivity)
    · exact mul_le_mul_of_nonneg_right htR hM
    · positivity
    · positivity
  have hc : G.heatTransitionKernel t x y ≤ Real.exp R * G.heatTransitionKernel R x y := by
    have h := heatTransitionKernel_le G R (R - t) tsub_le_self x y
    simpa only [NNReal.coe_sub ht, sub_sub_cancel] using h
  have hi : (∫ s in Ioc 0 t, M ∂HilbertStepEnergy.timeMeasure) = (t : ℝ) * M := by
    rw [setIntegral_const, HilbertStepEnergy.timeMeasure_real_Ioc 0 t bot_le]
    simp
  rw [hi] at hn
  calc
    _ ≤ Real.sqrt (L * β ^ 2 * Real.exp t ^ 2 * ((t : ℝ) * M)) *
        G.heatTransitionKernel t x y := hn
    _ ≤ Real.sqrt (L * β ^ 2 * Real.exp R ^ 2 * ((R : ℝ) * M)) *
        (Real.exp R * G.heatTransitionKernel R x y) := mul_le_mul
      (Real.sqrt_le_sqrt hmul) hc
      (G.heatTransitionKernel_nonneg t t.coe_nonneg x y) (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- The constructed unconditional spatial convolution is continuous in stochastic L².
Uniform summable tails are obtained from a fixed larger terminal heat row. -/
theorem continuous_convolution (u : MildSolution.Field N) (β : ℝ)
    (L : ℝ) (hL : 0 ≤ L) (hdiag : ∀ y, N.covariance y y ≤ L) (x : V) :
    Continuous (fun t : ℝ≥0 ↦ convolution G N u β t x) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let R := t + 1
  rcases u.momentBound R with ⟨M, hM, hbound⟩
  let C := Real.sqrt (L * β ^ 2 * Real.exp R ^ 2 * ((R : ℝ) * M)) * Real.exp R
  have hs : Summable (fun y ↦ C * G.heatTransitionKernel R x y) :=
    (G.summable_heatKernel_mass R R.coe_nonneg x).mul_left C
  have hc : Continuous (fun a : ℝ≥0 ↦ ∑' y, u.component G β (min a R) x y) := by
    apply continuous_tsum (fun y ↦ (continuous_component G N u β x y).comp
      (continuous_id.min continuous_const)) hs
    intro y a
    exact norm_component_le_on_horizon G N u β R (min a R) (min_le_right _ _) x y
      L M hL hM (hdiag y) (fun s hs ↦ hbound s hs y)
  apply hc.continuousAt.congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds (lt_add_one t)] with a ha
  rw [show min a R = a from min_eq_left ha.le]
  rfl

/-- The actual infinite spatial convolution is measurable with respect to its completed
terminal past; this is derived from its L² finite-set convergence. -/
theorem aestronglyMeasurable_convolution (u : MildSolution.Field N) (β : ℝ)
    (L : ℝ) (hL : 0 ≤ L) (hdiag : ∀ y, N.covariance y y ≤ L) (t : ℝ≥0) (x : V) :
    AEStronglyMeasurable[SpatialNoiseFiltration.completedNatural N.W N.measurable μ t]
      (convolution G N u β t x) μ := by
  classical
  apply (isClosed_aestronglyMeasurable
    ((SpatialNoiseFiltration.completedNatural N.W N.measurable μ).le t)).mem_of_tendsto
      (hasSum_component G N u β t x L hL hdiag)
  apply Eventually.of_forall
  intro F
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact aestronglyMeasurable_zero.congr (Lp.coeFn_zero ℝ 2 μ).symm
  | @insert y F hy hF =>
    rw [Finset.sum_insert hy]
    exact ((aestronglyMeasurable_component G N u β t x y).add hF).congr
      (Lp.coeFn_add _ _).symm

end PAM.BoundedStochasticConvolution

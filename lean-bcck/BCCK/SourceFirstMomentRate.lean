module
public import BCCK.HeatInitialRate
public import BCCK.WhiteMildWellposedness
public import BCCK.ColoredChaosMildSolution

/-! # First moment and zero logarithmic growth rate on the original BCCK solutions -/
@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.SourceFirstMomentRate

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p) (r C : ℝ) (hC : 0 ≤ C)
  (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t^(-r))
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (β : ℝ)
  {P : Measure Ω} [P.IsComplete]

section white
variable (hr : r < 1) (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))
local notation "u" => WhiteChaosJointField.field μ p heat.measurable heat.nonneg heat.mass
  heat.symmetric heat.chapman r C (fun t ht x ↦ hu t ht x x) hr hC β u₀ h₀ hb D basis
local notation "S" => WhiteMildWellposedness.constructed μ p heat.measurable heat.nonneg heat.mass
  heat.symmetric heat.chapman r C (fun t ht x ↦ hu t ht x x) hr hC β u₀ h₀ hb D basis

include D basis in
/-- The actual constructed white solution has the original heat first moment. -/
theorem white_mean (t : ℝ) (ht : 0 < t) (x : X) :
    (∫ ω, u ((t,x),ω) ∂P) = HeatInitialProfile.value μ p u₀ t x := by
  let T : ℝ≥0 := ⟨t,ht.le⟩
  have hm := WhiteMildMean.integral_value μ p heat.measurable D basis u₀ β S T x
  exact hm
end white

section colored
variable (γ : ℝ) (hγ : 0 < γ) (hγr : 2*γ < r) (hD : 0 < 1+2*γ-r)
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p heat.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p heat.measurable)))
local notation "u" => ColoredChaosJointField.field μ p heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis
local notation "I" => ColoredChaosMildSolution.process μ p heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis
local notation "J" => fun T x ↦ ColoredChaosConvolution.term μ p heat r C hu γ hγ hγr hC hD
  u₀ h₀ hb β D basis T x

/-- The original colored scalar integral is centered at every actual terminal. -/
theorem colored_integral_mean (T : ℝ≥0) (x : X) :
    (∫ ω, I T x T ω ∂P) = 0 := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  unfold ColoredChaosMildSolution.process ColoredScalarTermProcess.process GivenScalarIntegral.process
    GivenFiniteAdaptedIntegral.process GivenAdaptedIntegral.process GivenPredictableIntegral.process
  exact (integral_congr_ae (PAM.ContinuousIntegralVersion.process_ae_eq_original _ _ _ T)).trans
    (PAM.HorizonAdapted.process_mean_zero _ _ _ T)

/-- The actual constructed colored solution has the original heat first moment. -/
theorem colored_mean (t : ℝ) (ht : 0 < t) (x : X) :
    (∫ ω, u ((t,x),ω) ∂P) = HeatInitialProfile.value μ p u₀ t x := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let T : ℝ≥0 := ⟨t,ht.le⟩
  have hm := ColoredChaosMildSolution.mild_ae_all μ p heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis T x
  have he : (fun ω ↦ u ((t,x),ω)) =ᵐ[P]
      (fun ω ↦ HeatInitialProfile.value μ p u₀ t x + β * I T x T ω) := hm
  have hL := ColoredChaosMildSolution.memLp_terminal μ p heat r C hu γ hγ hγr hC hD u₀ h₀ hb β
    D basis T x
  rw [integral_congr_ae he,integral_add (integrable_const _)
    ((hL.integrable (by norm_num)).const_mul β),integral_const_mul,
    colored_integral_mean μ p heat r C hC hu u₀ h₀ hb β γ hγ hγr hD D basis T x,
    mul_zero,add_zero,integral_const,probReal_univ,smul_eq_mul,one_mul]
end colored

variable (dw c : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hCp : 0 < C)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu' : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  (hn : 0 ≤ᵐ[μ] u₀) (hne : ¬ u₀ =ᵐ[μ] 0)

include hdw hc hCp hl hu' hn hne in
/-- The first-moment logarithmic rate of both constructed original fields is zero at every point. -/
theorem both (x : X) :
    (∀ (hr : r < 1) (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
      {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ)),
      Tendsto (fun t ↦ Real.log (∫ ω, WhiteChaosJointField.field μ p heat.measurable heat.nonneg
        heat.mass heat.symmetric heat.chapman r C (fun t ht y ↦ hu t ht y y)
          hr hC β u₀ h₀ hb D basis ((t,x),ω) ∂P) / t) atTop (𝓝 0)) ∧
    (∀ (γ : ℝ) (hγ : 0 < γ) (hγr : 2*γ < r) (hD : 0 < 1+2*γ-r)
      (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p heat.measurable) Ω P)
      {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p heat.measurable))),
      Tendsto (fun t ↦ Real.log (∫ ω, ColoredChaosJointField.field μ p heat r C hu γ hγ hγr hC hD
        u₀ h₀ hb β D basis ((t,x),ω) ∂P) / t) atTop (𝓝 0)) := by
  have ht := HeatInitialRate.tendsto μ p heat.mass r dw c C hdw hc hCp hl hu' u₀ hb hn hne x
  constructor
  · intro hr D ι basis
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t h
    rw [white_mean μ p heat r C hC hu u₀ h₀ hb β hr D basis t h x]
  · intro γ hγ hγr hD D ι basis
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t h
    rw [colored_mean μ p heat r C hC hu u₀ h₀ hb β γ hγ hγr hD D basis t h x]
end BCCK.SourceFirstMomentRate

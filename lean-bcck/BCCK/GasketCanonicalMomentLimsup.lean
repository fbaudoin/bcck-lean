module
public import BCCK.GasketCanonicalDampedMoments

/-! # Exact critical upper rates of the canonical gasket absolute moments -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BCCK.GasketDilationSpace
noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.GasketCanonicalMomentLimsup
open GasketDilationSpace GasketDimensions GasketNormalizedMeasure
open GasketCanonicalSolutionDilation GasketCanonicalMildSolution GasketCanonicalDampedMoments

local instance : SigmaFinite normalized := GasketNormalizedMeasure.sigmaFinite
local notation "μ" => normalized
local notation "p" => GasketCanonicalHeat.kernel
local notation "heat" => GasketSourceHeatData.kernelProperties

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (β : ℝ) (f : Space → ℝ) (hf : Measurable f) (hfb : MemLp f ∞ μ)

/-- The literal white extended-log limsup is bounded by the critical damping rate. -/
theorem white_upper (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
    (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ)) (q : ℝ) (hq : 2 ≤ q) (x : Space) :
    PAM.MomentUpperRate.upperRate
      (fun t : ℝ≥0 ↦ ENNReal.ofReal (∫ ω, |white D basis β f hf hfb ((t,x),ω)|^q ∂P)) ≤
      ((q * whiteCritical β q / 2 : ℝ) : EReal) := by
  have hv (t : ℝ≥0) (ω : Ω) := white_value β f hf hfb D basis t x ω
  simp_rw [← hv]
  exact WhiteChaosMomentRate.upperRate_le_critical μ p (heat).measurable (heat).nonneg
    (heat).mass (heat).symmetric (heat).chapman exponent heatConstant (fun s hs y ↦ upper s hs y y)
    exponent_lt_one heatConstant_pos.le β f hf hfb D basis (whiteSolution β f hf hfb D basis) q hq x

/-- The same literal limsup at every admissible positive Sobolev order. -/
theorem colored_upper (α : ℝ) (hα : 0 < α) (ha : Parameters.Admissible hausdorff walk α)
    (D : IsonormalData.Data (RieszSobolev.Sobolev μ α p (heat).measurable) Ω P)
    (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ α p (heat).measurable)))
    (q : ℝ) (hq : 2 ≤ q) (x : Space) :
    PAM.MomentUpperRate.upperRate
      (fun t : ℝ≥0 ↦ ENNReal.ofReal (∫ ω, |colored α D basis hα ha β f hf hfb ((t,x),ω)|^q ∂P)) ≤
      ((q * coloredCritical α β q / 2 : ℝ) : EReal) := by
  let M := ColoredChaosMomentRate.moment μ p heat exponent heatConstant upper α hα
    (color_range α ha).1 heatConstant_pos.le (color_range α ha).2 f hf hfb β D basis q
  have heq : (fun t : ℝ≥0 ↦ ∫ ω, |colored α D basis hα ha β f hf hfb ((t,x),ω)|^q ∂P)
      =ᶠ[atTop] (fun t ↦ M t x) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
    have ht' : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
    have he := ColoredChaosJointField.field_ae μ p heat exponent heatConstant upper α hα
      (color_range α ha).1 heatConstant_pos.le (color_range α ha).2 f hf hfb β D basis t ht' x
    rw [show M t x = _ from dite_eq_left ht']
    apply integral_congr_ae
    filter_upwards [he] with ω h
    exact congrArg (fun z : ℝ ↦ |z|^q) h
  have hu : PAM.MomentUpperRate.upperRate
      (fun t : ℝ≥0 ↦ ENNReal.ofReal (∫ ω, |colored α D basis hα ha β f hf hfb ((t,x),ω)|^q ∂P)) =
      PAM.MomentUpperRate.upperRate (fun t ↦ ENNReal.ofReal (M t x)) := by
    unfold PAM.MomentUpperRate.upperRate
    apply limsup_congr
    filter_upwards [heq] with t h
    rw [h]
  rw [hu]
  exact ColoredChaosMomentRate.upperRate_le_critical μ p heat exponent heatConstant upper α hα
    (color_range α ha).1 heatConstant_pos.le (color_range α ha).2 f hf hfb β D basis q hq x

end BCCK.GasketCanonicalMomentLimsup

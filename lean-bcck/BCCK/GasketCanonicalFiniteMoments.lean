module
public import BCCK.GasketCanonicalMildSolution
public import BCCK.WhiteChaosMomentRate
public import BCCK.ColoredChaosMomentRate

/-! # Finite-time absolute moments of the actual gasket fields -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BCCK.GasketDilationSpace
noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.GasketCanonicalFiniteMoments
open GasketDilationSpace GasketDimensions GasketNormalizedMeasure
open GasketCanonicalSolutionDilation GasketCanonicalMildSolution

local instance : SigmaFinite normalized := GasketNormalizedMeasure.sigmaFinite
local notation "μ" => normalized
local notation "p" => GasketCanonicalHeat.kernel
local notation "heat" => GasketSourceHeatData.kernelProperties

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (β : ℝ) (f : Space → ℝ) (hf : Measurable f) (hfb : MemLp f ∞ μ)

/-- The original white field has integrable absolute real moments, bounded
uniformly over all gasket points and all positive times in a finite window. -/
theorem white_finite (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
    (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ)) (q : ℝ) (hq : 2 ≤ q) (T : ℝ≥0) :
    ∃ B : ℝ, ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ x : Space,
      Integrable (fun ω ↦ |white D basis β f hf hfb ((t,x),ω)|^q) P ∧
        (∫ ω, |white D basis β f hf hfb ((t,x),ω)|^q ∂P) ≤ B := by
  let v := whiteSolution β f hf hfb D basis
  obtain ⟨B,hB⟩ := WhiteChaosMomentRate.finite_time_moments μ p (heat).measurable
    (heat).nonneg (heat).mass (heat).symmetric (heat).chapman exponent heatConstant
    (fun s hs y ↦ upper s hs y y) exponent_lt_one heatConstant_pos.le β f hf hfb D basis v q hq T
  let ρ := (WhiteChaosHigherMoments.whiteConstant exponent heatConstant * (q-1) * β^2) ^
    (1-exponent)⁻¹ + 1
  have hρ : (WhiteChaosHigherMoments.whiteConstant exponent heatConstant * (q-1) * β^2) ^
      (1-exponent)⁻¹ < ρ := by dsimp [ρ]; linarith
  refine ⟨B,?_⟩
  intro t ht htT x
  have hm := (WhiteChaosMomentRate.moment_le_exp μ p (heat).measurable
    (heat).nonneg (heat).mass (heat).symmetric (heat).chapman exponent heatConstant
    (fun s hs y ↦ upper s hs y y) exponent_lt_one heatConstant_pos.le β f hf hfb D basis v q hq
    ρ hρ t (NNReal.coe_pos.mpr ht) x).1
  exact ⟨hm,hB t ht htT x⟩

/-- The same bound holds for the original field at every strictly positive
admissible Sobolev order, including for signed bounded initial data. -/
theorem colored_finite (α : ℝ) (hα : 0 < α) (ha : Parameters.Admissible hausdorff walk α)
    (D : IsonormalData.Data (RieszSobolev.Sobolev μ α p (heat).measurable) Ω P)
    (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ α p (heat).measurable)))
    (q : ℝ) (hq : 2 ≤ q) (T : ℝ≥0) :
    ∃ B : ℝ, ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ x : Space,
      Integrable (fun ω ↦ |colored α D basis hα ha β f hf hfb ((t,x),ω)|^q) P ∧
        (∫ ω, |colored α D basis hα ha β f hf hfb ((t,x),ω)|^q ∂P) ≤ B := by
  obtain ⟨B,hB⟩ := ColoredChaosMomentRate.finite_time_moments μ p heat exponent heatConstant upper α hα
    (color_range α ha).1 heatConstant_pos.le (color_range α ha).2 f hf hfb β D basis q hq T
  let ρ := ColoredChaosHigherMoments.critical α exponent heatConstant β q + 1
  have hρ : ColoredChaosHigherMoments.critical α exponent heatConstant β q < ρ := by
    dsimp [ρ]
    linarith
  refine ⟨B,?_⟩
  intro t ht htT x
  have ht' : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  have he := ColoredChaosJointField.field_ae μ p heat exponent heatConstant upper α hα
    (color_range α ha).1 heatConstant_pos.le (color_range α ha).2 f hf hfb β D basis t ht' x
  let g := ColoredSourceChaosSum.value μ p heat exponent heatConstant upper α hα
    (color_range α ha).1 heatConstant_pos.le (color_range α ha).2 f hf hfb β D basis t ht' x
  have hmoment : (fun ω ↦ |colored α D basis hα ha β f hf hfb ((t,x),ω)|^q)
      =ᵐ[P] (fun ω ↦ |g ω|^q) :=
    he.mono (fun _ h ↦ congrArg (fun z : ℝ ↦ |z|^q) h)
  have hm := (ColoredChaosMomentRate.moment_le_exp μ p heat exponent heatConstant upper α hα
    (color_range α ha).1 heatConstant_pos.le (color_range α ha).2 f hf hfb β D basis q hq ρ hρ t ht' x).1
  refine ⟨hm.congr (EventuallyEq.symm hmoment),?_⟩
  rw [integral_congr_ae hmoment]
  simpa only [ColoredChaosMomentRate.moment,dite_eq_left ht'] using hB t ht htT x

end BCCK.GasketCanonicalFiniteMoments

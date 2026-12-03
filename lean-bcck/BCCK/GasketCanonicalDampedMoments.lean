module
public import BCCK.GasketCanonicalFiniteMoments

/-! # The source damped moment estimates for both original gasket fields -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BCCK.GasketDilationSpace
noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.GasketCanonicalDampedMoments
open GasketDilationSpace GasketDimensions GasketNormalizedMeasure
open GasketCanonicalSolutionDilation GasketCanonicalMildSolution

local instance : SigmaFinite normalized := GasketNormalizedMeasure.sigmaFinite
local notation "μ" => normalized
local notation "p" => GasketCanonicalHeat.kernel
local notation "heat" => GasketSourceHeatData.kernelProperties

/-- Critical damping at real order q for zero spatial color. -/
def whiteCritical (β q : ℝ) : ℝ :=
  (WhiteChaosHigherMoments.whiteConstant exponent heatConstant * (q-1) * β^2) ^ (1-exponent)⁻¹

/-- Critical damping at real order q for positive spatial color. -/
def coloredCritical (α β q : ℝ) : ℝ :=
  ColoredChaosHigherMoments.critical α exponent heatConstant β q

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]

/-- Strict damping bounds every positive time and point, with a prefactor
independent of the bounded initial profile and the noise realization. -/
theorem white_lpNorm (β q ρ : ℝ) (hq : 2 ≤ q) (hρ : whiteCritical β q < ρ) :
    ∃ A : ℝ, ∀ (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
      (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))
      (f : Space → ℝ) (hf : Measurable f) (hfb : MemLp f ∞ μ) (t : ℝ≥0),
      0 < t → ∀ x : Space,
      MemLp (fun ω ↦ white D basis β f hf hfb ((t,x),ω)) (ENNReal.ofReal q) P ∧
        lpNorm (fun ω ↦ white D basis β f hf hfb ((t,x),ω)) (ENNReal.ofReal q) P ≤
          A * Real.exp (ρ*t/2) * lpNorm f ∞ μ := by
  let R := (q-1) * (β^2 * WhiteHeatChainEnergy.lagConstant exponent heatConstant ρ)
  have hρ0 := (WhiteChaosMomentRate.critical_nonneg exponent heatConstant β q hq
    exponent_lt_one heatConstant_pos.le).trans_lt hρ
  have hR : R < 1 := (WhiteChaosHigherMoments.ratio_lt_one_iff exponent heatConstant β q hq ρ hρ0 exponent_lt_one heatConstant_pos.le).mpr hρ
  refine ⟨∑' n : ℕ, (Real.sqrt R)^n,?_⟩
  intro D basis f hf hfb t ht x
  obtain ⟨hm,hbound⟩ := WhiteChaosHigherMoments.solution_lpNorm_le μ p (heat).measurable
    (heat).nonneg (heat).mass (heat).symmetric (heat).chapman exponent heatConstant
    (fun s hs y ↦ upper s hs y y) exponent_lt_one heatConstant_pos.le β f hf hfb D basis
    (whiteSolution β f hf hfb D basis) q hq ρ hρ0 hR t (NNReal.coe_pos.mpr ht) x
  have hv : (fun ω ↦ (whiteSolution β f hf hfb D basis).value ((t,x),ω)) =
      (fun ω ↦ white D basis β f hf hfb ((t,x),ω)) :=
    funext (white_value β f hf hfb D basis t x)
  rw [hv] at hm hbound
  exact ⟨hm,by simpa only [mul_assoc,mul_comm,mul_left_comm,R] using hbound⟩

/-- The same exact damped norm bound for the canonical positive-color field. -/
theorem colored_lpNorm (α : ℝ) (hα : 0 < α) (ha : Parameters.Admissible hausdorff walk α)
    (β q ρ : ℝ) (hq : 2 ≤ q) (hρ : coloredCritical α β q < ρ) :
    ∃ A : ℝ, ∀ (D : IsonormalData.Data (RieszSobolev.Sobolev μ α p (heat).measurable) Ω P)
      (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ α p (heat).measurable)))
      (f : Space → ℝ) (hf : Measurable f) (hfb : MemLp f ∞ μ) (t : ℝ≥0),
      0 < t → ∀ x : Space,
      MemLp (fun ω ↦ colored α D basis hα ha β f hf hfb ((t,x),ω)) (ENNReal.ofReal q) P ∧
        lpNorm (fun ω ↦ colored α D basis hα ha β f hf hfb ((t,x),ω)) (ENNReal.ofReal q) P ≤
          A * Real.exp (ρ*t/2) * lpNorm f ∞ μ := by
  let R := ColoredChaosHigherMoments.ratio α exponent heatConstant β q ρ
  have hρ0 := (ColoredChaosHigherMoments.critical_nonneg α exponent heatConstant β q hq hα
    (color_range α ha).1 heatConstant_pos.le (color_range α ha).2).trans_lt hρ
  have hR : R < 1 := (ColoredChaosHigherMoments.ratio_lt_one_iff α exponent heatConstant β q ρ hq hρ0 hα (color_range α ha).1 heatConstant_pos.le (color_range α ha).2).mpr hρ
  refine ⟨∑' n : ℕ, (Real.sqrt R)^n,?_⟩
  intro D basis f hf hfb t ht x
  have ht' : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  let g := ColoredSourceChaosSum.value μ p heat exponent heatConstant upper α hα
    (color_range α ha).1 heatConstant_pos.le (color_range α ha).2 f hf hfb β D basis t ht' x
  have he : (fun ω ↦ colored α D basis hα ha β f hf hfb ((t,x),ω)) =ᵐ[P] g :=
    ColoredChaosJointField.field_ae μ p heat exponent heatConstant upper α hα
      (color_range α ha).1 heatConstant_pos.le (color_range α ha).2 f hf hfb β D basis t ht' x
  obtain ⟨hm,hbound⟩ := ColoredChaosHigherMoments.lpNorm_value_le μ p heat exponent
    heatConstant upper α hα (color_range α ha).1 heatConstant_pos.le (color_range α ha).2
    f hf hfb β D basis q hq ρ hρ0 hR t ht' x
  refine ⟨hm.ae_eq he.symm,?_⟩
  have hnorm : lpNorm (fun ω ↦ colored α D basis hα ha β f hf hfb ((t,x),ω))
      (ENNReal.ofReal q) P = lpNorm g (ENNReal.ofReal q) P :=
    congrArg ENNReal.toReal (eLpNorm_congr_ae he)
  rw [hnorm]
  simpa only [mul_assoc,mul_comm,mul_left_comm,R,ColoredChaosHigherMoments.ratio] using hbound

end BCCK.GasketCanonicalDampedMoments

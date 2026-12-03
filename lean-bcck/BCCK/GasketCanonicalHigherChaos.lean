module
public import BCCK.GasketCanonicalDampedMoments

/-! # Original higher chaos convergence on the normalized gasket -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal BCCK.GasketDilationSpace
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.GasketCanonicalHigherChaos
open GasketDilationSpace GasketDimensions GasketNormalizedMeasure
open GasketCanonicalSolutionDilation GasketCanonicalMildSolution GasketCanonicalDampedMoments

local instance : SigmaFinite normalized := GasketNormalizedMeasure.sigmaFinite
local notation "μ" => normalized
local notation "p" => GasketCanonicalHeat.kernel
local notation "heat" => GasketSourceHeatData.kernelProperties
local notation "diag" => fun t ht x ↦ upper t ht x x

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (β : ℝ) (f : Space → ℝ) (hf : Measurable f) (hfb : MemLp f ∞ μ)

section White
variable (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))

local notation "K" => WhiteSourceChaosSum.kernels μ p (heat).measurable (heat).nonneg (heat).mass
  (heat).symmetric (heat).chapman exponent heatConstant diag exponent_lt_one heatConstant_pos.le β f hf hfb

/-- Every exact white heat-chaos integral lifts to the same original Lq space,
and the lifted series converges to the canonical terminal field there. -/
theorem white_hasSum (q : ℝ) (hq : 2 ≤ q) (t : ℝ≥0) (ht : 0 < (t : ℝ)) (x : Space) :
    letI : Fact (1 ≤ ENNReal.ofReal q) := ⟨by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)⟩
    ∃ h : MemLp (fun ω ↦ white D basis β f hf hfb ((t,x),ω)) (ENNReal.ofReal q) P,
      HasSum (fun n ↦ (ChaosNelson.memLp_integral D basis q hq n (K t ht x n)).toLp
        (HilbertWienerTransport.integral D basis n (K t ht x n))) (h.toLp _) := by
  let ρ := whiteCritical β q + 1
  have hρ : whiteCritical β q < ρ := by dsimp [ρ]; linarith
  have hρ0 := (WhiteChaosMomentRate.critical_nonneg exponent heatConstant β q hq
    exponent_lt_one heatConstant_pos.le).trans_lt hρ
  have hR := (WhiteChaosHigherMoments.ratio_lt_one_iff exponent heatConstant β q hq ρ hρ0
    exponent_lt_one heatConstant_pos.le).mpr hρ
  obtain ⟨hg,hsum,_⟩ := WhiteChaosHigherMoments.hasSum_lp μ p (heat).measurable (heat).nonneg
    (heat).mass (heat).symmetric (heat).chapman exponent heatConstant diag exponent_lt_one
    heatConstant_pos.le β f hf hfb D basis q hq ρ hρ0 hR t ht x
  let g := WhiteSourceChaosSum.value μ p (heat).measurable (heat).nonneg (heat).mass
    (heat).symmetric (heat).chapman exponent heatConstant diag exponent_lt_one heatConstant_pos.le
    β f hf hfb D basis t ht x
  have he : (fun ω ↦ white D basis β f hf hfb ((t,x),ω)) =ᵐ[P] g :=
    WhiteChaosJointField.field_ae μ p (heat).measurable (heat).nonneg (heat).mass (heat).symmetric
      (heat).chapman exponent heatConstant diag exponent_lt_one heatConstant_pos.le β f hf hfb
      D basis t ht x
  refine ⟨hg.ae_eq he.symm,?_⟩
  rw [MemLp.toLp_congr _ hg he]
  exact hsum

end White

section Colored
variable (α : ℝ) (hα : 0 < α) (ha : Parameters.Admissible hausdorff walk α)
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ α p (heat).measurable) Ω P)
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ α p (heat).measurable)))

local notation "K" => ColoredSourceChaosSum.kernels μ p heat exponent heatConstant upper α hα
  (color_range α ha).1 heatConstant_pos.le (color_range α ha).2 f hf hfb β

/-- At positive admissible color, the exact original chaos terms again sum to
 the constructed field in its original Lq space. -/
theorem colored_hasSum (q : ℝ) (hq : 2 ≤ q) (t : ℝ≥0) (ht : 0 < (t : ℝ)) (x : Space) :
    letI : Fact (1 ≤ ENNReal.ofReal q) := ⟨by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)⟩
    ∃ h : MemLp (fun ω ↦ colored α D basis hα ha β f hf hfb ((t,x),ω)) (ENNReal.ofReal q) P,
      HasSum (fun n ↦ (ChaosNelson.memLp_integral D basis q hq n (K t ht x n)).toLp
        (HilbertWienerTransport.integral D basis n (K t ht x n))) (h.toLp _) := by
  let ρ := coloredCritical α β q + 1
  have hρ : coloredCritical α β q < ρ := by dsimp [ρ]; linarith
  have hρ0 := (ColoredChaosHigherMoments.critical_nonneg α exponent heatConstant β q hq hα
    (color_range α ha).1 heatConstant_pos.le (color_range α ha).2).trans_lt hρ
  have hR := (ColoredChaosHigherMoments.ratio_lt_one_iff α exponent heatConstant β q ρ hq hρ0
    hα (color_range α ha).1 heatConstant_pos.le (color_range α ha).2).mpr hρ
  obtain ⟨hg,hsum,_⟩ := ColoredChaosHigherMoments.hasSum_lp μ p heat exponent heatConstant upper α hα
    (color_range α ha).1 heatConstant_pos.le (color_range α ha).2 f hf hfb β D basis
    q hq ρ hρ0 hR t ht x
  let g := ColoredSourceChaosSum.value μ p heat exponent heatConstant upper α hα
    (color_range α ha).1 heatConstant_pos.le (color_range α ha).2 f hf hfb β D basis t ht x
  have he : (fun ω ↦ colored α D basis hα ha β f hf hfb ((t,x),ω)) =ᵐ[P] g :=
    ColoredChaosJointField.field_ae μ p heat exponent heatConstant upper α hα
      (color_range α ha).1 heatConstant_pos.le (color_range α ha).2 f hf hfb β D basis t ht x
  refine ⟨hg.ae_eq he.symm,?_⟩
  rw [MemLp.toLp_congr _ hg he]
  exact hsum

end Colored

end BCCK.GasketCanonicalHigherChaos

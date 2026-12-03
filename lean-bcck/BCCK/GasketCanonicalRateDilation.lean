module
public import BCCK.GasketCanonicalLyapunovRates
public import BCCK.GasketRatePeriod

/-! # Exact scaling and logarithmic periodicity of the actual gasket rates -/

@[expose] public section
open Filter MeasureTheory
open scoped Topology ENNReal NNReal BCCK.GasketDilationSpace
noncomputable section
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.GasketCanonicalRateDilation
open GasketDilationSpace GasketDimensions GasketNormalizedMeasure
open GasketCanonicalSolutionDilation GasketCanonicalLyapunovRates
open GasketConditionalSolutionDilation (intensity timeScale)

local instance : SigmaFinite normalized := GasketNormalizedMeasure.sigmaFinite
local notation "μ" => normalized
local notation "p" => GasketCanonicalHeat.kernel
local notation "h" => GasketSourceHeatData.kernelProperties

private theorem one_ne_zero : ¬ (fun _ : Space ↦ (1:ℝ)) =ᵐ[μ] 0 := by
  have hμ : μ ≠ 0 := by
    intro he
    have hm := GasketNormalizedMeasure.compact_mass
    rw [he, zero_apply] at hm
    exact zero_ne_one hm
  let : (ae μ).NeBot := ae_neBot.mpr hμ
  intro he
  obtain ⟨_,h'⟩ := he.exists
  exact _root_.one_ne_zero h'

private theorem log_gap (α : ℝ) (ha : Parameters.Admissible hausdorff walk α) :
    0 < (1+2*α)*Real.log 5-Real.log 3 := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : (1+2*α)*Real.log 5-Real.log 3 =
      ((1+2*α)*walk-hausdorff)*Real.log 2 := by
    unfold walk hausdorff GasketSetCorollaries.hausdorffExponent
    field_simp
  rw [he]
  exact mul_pos (Parameters.growth_denominator_pos positive_walk ha) h₂

/-- The paper's stated logarithmic period is strictly positive. -/
theorem period_positive (α : ℝ) (ha : Parameters.Admissible hausdorff walk α) :
    0 < ((1+2*α)*Real.log 5-Real.log 3)/2 :=
  half_pos (log_gap α ha)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete] {ι : Type*}

section White
variable (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))

/-- The actual common real-order rate of the canonical white solution. -/
def whiteRate (q : ℝ) (hq : 1 ≤ q) (β : ℝ) : ℝ :=
  (white_exists D basis β q hq).choose

theorem whiteRate_spec (q : ℝ) (hq : 1 ≤ q) (β : ℝ) :
    0 ≤ whiteRate D basis q hq β ∧
    ∀ (x : Space) (f : Space → ℝ) (hf : Measurable f) (hb : MemLp f ∞ μ),
      0 ≤ᵐ[μ] f → ¬ f =ᵐ[μ] 0 →
      Tendsto (fun t ↦ Real.log (∫ ω, white D basis β f hf hb ((t,x),ω)^q ∂P)/t)
        atTop (𝓝 (whiteRate D basis q hq β)) :=
  (white_exists D basis β q hq).choose_spec

/-- Exact integer scaling at every original real order at least one, white case. -/
theorem white_rate (q : ℝ) (hq : 1 ≤ q) (n : ℤ) (β : ℝ) (hβ : 0 < β) :
    whiteRate D basis q hq (intensity n 0 β) =
      timeScale n * whiteRate D basis q hq β := by
  apply GasketConditionalSolutionDilation.white_rate μ mass_dilation p h heat_dilation
    exponent heatConstant upper heatConstant_pos.le exponent_lt_one D basis
    (whiteRate D basis q hq) q _ GasketInfinitePaths.zero n β hβ
  intro b _ x
  exact (whiteRate_spec D basis q hq b).2 x (fun _ ↦ 1) measurable_const (memLp_top_const 1)
    (Eventually.of_forall (fun _ ↦ zero_le_one)) one_ne_zero

/-- The original log-periodic factor at every real moment order, white case. -/
theorem white_periodic (q : ℝ) (hq : 1 ≤ q) :
    Function.Periodic (fun s ↦ Real.exp (-(2*walk/(walk-hausdorff))*s)*
      whiteRate D basis q hq (Real.exp s)) ((Real.log 5-Real.log 3)/2) := by
  have hp := GasketRatePeriod.periodic_of_one_step (whiteRate D basis q hq) 0
    (log_gap 0 white_admissible) (fun β hβ ↦ by
      simpa only [intensity,timeScale,Int.cast_one,zpow_one] using white_rate D basis q hq 1 β hβ)
  simpa only [mul_zero,add_zero,one_mul,walk,hausdorff,GasketSetCorollaries.hausdorffExponent] using hp

end White

section Colored
variable (α : ℝ) (hα : 0 < α) (ha : Parameters.Admissible hausdorff walk α)
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ α p (h).measurable) Ω P)
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ α p (h).measurable)))

theorem colored_exists (q : ℝ) (hq : 1 ≤ q) (β : ℝ) (hβ : 0 < β) :
    ∃ ℓ : ℝ, 0 ≤ ℓ ∧
      ∀ (x : Space) (f : Space → ℝ) (hf : Measurable f) (hb : MemLp f ∞ μ),
        0 ≤ᵐ[μ] f → ¬ f =ᵐ[μ] 0 →
        Tendsto (fun t ↦ Real.log (∫ ω,
          colored α D basis hα ha β f hf hb ((t,x),ω)^q ∂P)/t) atTop (𝓝 ℓ) := by
  obtain ⟨_,_,_,_,hh⟩ := colored_bounds α hα ha D basis
  obtain ⟨ℓ,hℓ,hlim,_,_⟩ := hh β hβ q hq
  exact ⟨ℓ,hℓ,hlim⟩

/-- The actual common colored rate for positive coupling. -/
def coloredRate (q : ℝ) (hq : 1 ≤ q) (β : ℝ) : ℝ :=
  if hβ : 0 < β then (colored_exists α hα ha D basis q hq β hβ).choose else 0

theorem coloredRate_spec (q : ℝ) (hq : 1 ≤ q) (β : ℝ) (hβ : 0 < β) :
    0 ≤ coloredRate α hα ha D basis q hq β ∧
    ∀ (x : Space) (f : Space → ℝ) (hf : Measurable f) (hb : MemLp f ∞ μ),
      0 ≤ᵐ[μ] f → ¬ f =ᵐ[μ] 0 →
      Tendsto (fun t ↦ Real.log (∫ ω,
        colored α D basis hα ha β f hf hb ((t,x),ω)^q ∂P)/t)
        atTop (𝓝 (coloredRate α hα ha D basis q hq β)) := by
  simp only [coloredRate, dite_eq_left hβ]
  exact (colored_exists α hα ha D basis q hq β hβ).choose_spec

/-- Exact integer scaling at every original real order at least one, colored case. -/
theorem colored_rate (q : ℝ) (hq : 1 ≤ q) (n : ℤ) (β : ℝ) (hβ : 0 < β) :
    coloredRate α hα ha D basis q hq (intensity n α β) =
      timeScale n * coloredRate α hα ha D basis q hq β := by
  apply GasketConditionalSolutionDilation.colored_rate μ mass_dilation p h heat_dilation
    exponent heatConstant upper heatConstant_pos.le α hα (color_range α ha).1 (color_range α ha).2
    D basis (coloredRate α hα ha D basis q hq) q _ GasketInfinitePaths.zero n β hβ
  intro b hb x
  exact (coloredRate_spec α hα ha D basis q hq b hb).2 x (fun _ ↦ 1) measurable_const
    (memLp_top_const 1) (Eventually.of_forall (fun _ ↦ zero_le_one)) one_ne_zero

/-- The original log-periodic factor at every real moment order, colored case. -/
theorem colored_periodic (q : ℝ) (hq : 1 ≤ q) :
    Function.Periodic (fun s ↦ Real.exp (-(2*walk/((1+2*α)*walk-hausdorff))*s)*
      coloredRate α hα ha D basis q hq (Real.exp s))
      (((1+2*α)*Real.log 5-Real.log 3)/2) := by
  have hp := GasketRatePeriod.periodic_of_one_step (coloredRate α hα ha D basis q hq) α
    (log_gap α ha) (fun β hβ ↦ by
      simpa only [intensity,timeScale,Int.cast_one,zpow_one] using
        colored_rate α hα ha D basis q hq 1 β hβ)
  simpa only [walk,hausdorff,GasketSetCorollaries.hausdorffExponent] using hp

end Colored

end BCCK.GasketCanonicalRateDilation

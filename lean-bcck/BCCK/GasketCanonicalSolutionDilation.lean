module
public import BCCK.GasketConditionalSolutionDilation
public import BCCK.GasketSourceHeatData

/-! # Exact integer scaling for both original gasket solution branches -/

@[expose] public section
open MeasureTheory ProbabilityTheory Function
open scoped ENNReal NNReal BCCK.GasketDilationSpace
noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.GasketCanonicalSolutionDilation
open GasketDilationSpace GasketDimensions GasketNormalizedMeasure GasketCanonicalHeat
open GasketConditionalSolutionDilation

local instance : SigmaFinite normalized := GasketNormalizedMeasure.sigmaFinite
local notation "μ" => normalized
local notation "p" => GasketCanonicalHeat.kernel
local notation "heat" => GasketSourceHeatData.kernelProperties

/-- The exact heat exponent on the original gasket for either noise. -/
def exponent : ℝ := hausdorff / walk

theorem exponent_nonneg : 0 ≤ exponent :=
  (div_pos positive_hausdorff positive_walk).le

theorem exponent_lt_one : exponent < 1 :=
  (div_lt_one positive_walk).mpr hausdorff_lt_walk

/-- A fixed bound for the proved canonical heat kernel, at all positive times and points. -/
def heatConstant : ℝ := GasketCanonicalHeat.uniform_upper_bound.choose

theorem heatConstant_pos : 0 < heatConstant :=
  GasketCanonicalHeat.uniform_upper_bound.choose_spec.1

theorem upper (t : ℝ) (ht : 0 < t) (x y : Space) :
    p t x y ≤ heatConstant*t^(-exponent) := by
  simpa only [exponent, heatConstant, neg_div] using GasketCanonicalHeat.uniform_upper_bound.choose_spec.2 t ht x y

theorem mass_dilation (n : ℤ) : μ = ENNReal.ofReal (massScale n) • (μ).map (dilation n) :=
  GasketNormalizedMeasure.dilation_measure n

theorem heat_dilation (n : ℤ) (t : ℝ) (ht : 0 < t) (x y : Space) :
    p (timeScale n*t) (dilation n x) (dilation n y) = (massScale n)⁻¹*p t x y := by
  simpa only [timeScale,massScale,zpow_neg] using GasketCanonicalHeat.dilation_identity n t ht x y

/-- The pullback of any original bounded initial class under the actual dilation. -/
theorem memLp_dilation (n : ℤ) (f : Space → ℝ) (hf : MemLp f ∞ μ) :
    MemLp (f ∘ dilation n) ∞ μ :=
  WhiteHeatKernelDilation.memLp_profile μ (dilation n) (massScale n) (mass_pos n)
    (mass_dilation n) f hf

theorem color_range (α : ℝ) (hα : Parameters.Admissible hausdorff walk α) :
    2*α < exponent ∧ 0 < 1+2*α-exponent := by
  obtain ⟨_,h1,h2⟩ := (Parameters.admissible_iff positive_walk).mp hα
  exact ⟨h1,sub_pos.mpr h2⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete] {ι : Type*}

section White

variable (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))

/-- The original white jointly measurable solution on the supplied noise. -/
def white (β : ℝ) (f : Space → ℝ) (hf : Measurable f) (hfb : MemLp f ∞ μ) :
    (ℝ × Space) × Ω → ℝ :=
  WhiteChaosJointField.field μ p (heat).measurable (heat).nonneg (heat).mass (heat).symmetric
    (heat).chapman exponent heatConstant (fun t ht x ↦ upper t ht x x)
    exponent_lt_one heatConstant_pos.le β f hf hfb D basis

/-- The source white integer scaling law in joint distribution on every
family of positive times and original points. -/
theorem white_field (n : ℤ) (β : ℝ)
    (f : Space → ℝ) (hf : Measurable f) (hfb : MemLp f ∞ μ)
    {I : Type*} (t : I → ℝ) (ht : ∀ i, 0 < t i) (x : I → Space) :
    IdentDistrib
      (fun ω i ↦ white D basis (intensity n 0 β) (f ∘ dilation n)
        (hf.comp (dilation n).measurable) (memLp_dilation n f hfb) ((t i,x i),ω))
      (fun ω i ↦ white D basis β f hf hfb ((timeScale n*t i,dilation n (x i)),ω)) P P := by
  exact GasketConditionalSolutionDilation.white_field μ mass_dilation p heat heat_dilation
    exponent heatConstant upper heatConstant_pos.le exponent_lt_one D basis n β f hf hfb t ht x

end White

section Colored

variable (α : ℝ)
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ α p (heat).measurable) Ω P)
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ α p (heat).measurable)))

/-- The original positively colored jointly measurable solution on the supplied noise. -/
def colored (hα : 0 < α) (ha : Parameters.Admissible hausdorff walk α)
    (β : ℝ) (f : Space → ℝ) (hf : Measurable f) (hfb : MemLp f ∞ μ) :
    (ℝ × Space) × Ω → ℝ :=
  ColoredChaosJointField.field μ p heat exponent heatConstant upper α hα
    (color_range α ha).1 heatConstant_pos.le (color_range α ha).2 f hf hfb β D basis

/-- The source positive-color integer scaling law for arbitrary original
admissible positive Sobolev order, at every family of positive times and points. -/
theorem colored_field (hα : 0 < α) (ha : Parameters.Admissible hausdorff walk α)
    (n : ℤ) (β : ℝ) (f : Space → ℝ) (hf : Measurable f) (hfb : MemLp f ∞ μ)
    {I : Type*} (t : I → ℝ) (ht : ∀ i, 0 < t i) (x : I → Space) :
    IdentDistrib
      (fun ω i ↦ colored α D basis hα ha (intensity n α β) (f ∘ dilation n)
        (hf.comp (dilation n).measurable) (memLp_dilation n f hfb) ((t i,x i),ω))
      (fun ω i ↦ colored α D basis hα ha β f hf hfb ((timeScale n*t i,dilation n (x i)),ω)) P P := by
  exact GasketConditionalSolutionDilation.colored_field μ mass_dilation p heat heat_dilation
    exponent heatConstant upper heatConstant_pos.le α hα (color_range α ha).1 (color_range α ha).2
    D basis n β f hf hfb t ht x

end Colored

end BCCK.GasketCanonicalSolutionDilation

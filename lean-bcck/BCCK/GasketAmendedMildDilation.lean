module

public import BCCK.GasketAmendedTheoremA
public import BCCK.AmendedTheoremA
public import BCCK.GasketColoredMildDilation
public import BCCK.GasketWhiteMildDilation

/-! # The finite-time second moment survives the source gasket scaling -/

@[expose] public section
open MeasureTheory
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1300000

namespace BCCK.GasketAmendedMildDilation

open GasketDilationSpace GasketConditionalSolutionDilation GasketPhysicalIntegrandDilation
open PhysicalIntegrandDilation GasketCanonicalSolutionDilation GasketCanonicalMildSolution

local instance : SigmaFinite GasketNormalizedMeasure.normalized := GasketNormalizedMeasure.sigmaFinite
local notation "μ" => GasketNormalizedMeasure.normalized
local notation "p" => GasketCanonicalHeat.kernel
local notation "k" => GasketSourceHeatData.kernelProperties
local notation "hp" => GasketSourceHeatData.kernelProperties.measurable

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete] {ι : Type*}

/-- Positive time dilation and deterministic spatial reindexing retain the finite-window bound. -/
theorem bounded_rescaled {X Y : Type*} (P : Measure Ω)
    (u : (ℝ≥0 × Y) × Ω → ℝ) (a : ℝ≥0) (ha : 0 < a) (F : X → Y)
    (hu : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ y : Y,
      ∫ ω, u ((t, y), ω) ^ 2 ∂P ≤ M) :
    ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ x : X,
      ∫ ω, u ((a * t, F x), ω) ^ 2 ∂P ≤ M := by
  intro T
  obtain ⟨M, hM⟩ := hu (a * T)
  exact ⟨M, fun t ht hle x ↦ hM (a * t) (mul_pos ha ht)
    (mul_le_mul_of_nonneg_left hle ha.le) (F x)⟩

/-- The canonical white gasket field belongs to Definition 2.19's revised moment class. -/
theorem white_bounded (β : ℝ) (f : Space → ℝ) (hf : Measurable f) (hfb : MemLp f ∞ μ)
    (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
    (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ)) :
    ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ x : Space,
      ∫ ω, (whiteSolution β f hf hfb D basis).value ((t, x), ω) ^ 2 ∂P ≤ M :=
  AmendedTheoremA.White.bounded μ p k exponent heatConstant upper exponent_lt_one
    heatConstant_pos.le β f hf hfb D basis (whiteSolution β f hf hfb D basis)

/-- The actual rescaled white mild field is again in the amended moment class. -/
theorem white_solution_bounded (n : ℤ) (β : ℝ) (f : Space → ℝ) (hf : Measurable f) (hfb : MemLp f ∞ μ)
    (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P) (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ)) :
    ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ x : Space,
      ∫ ω, (GasketWhiteMildDilation.solution n D basis f β
        (whiteSolution β f hf hfb D basis)).value ((t, x), ω) ^ 2 ∂P ≤ M :=
  bounded_rescaled P (whiteSolution β f hf hfb D basis).value
    (clockScale (timeScale n) (time_pos n)) (time_pos n) (dilation n)
    (white_bounded β f hf hfb D basis)

variable (n : ℤ) (α : ℝ)
local notation "H" => RieszSobolev.Sobolev μ α p hp
local notation "J" => RieszNoiseDilation.spatial μ (dilation n) (timeScale n) (massScale n)
  (time_pos n) (mass_pos n) (mass_dilation n) p hp (heat_dilation n) α

/-- The original rescaled colored mild field keeps the exact revised finite-time moment condition. -/
theorem colored_solution_bounded (D : IsonormalData.Data H Ω P)
    (basis : HilbertBasis ι ℝ (TemporalNoise.Space H)) (f : Space → ℝ) (β : ℝ)
    (u : ColoredMildCompetitor.Solution μ p hp α D basis f β)
    (hu : ColoredBoundedUniqueness.Bounded μ p k α f β D basis u) :
    ColoredBoundedUniqueness.Bounded μ p k α (f ∘ dilation n) (intensity n α β)
      (IsonormalTimeTransport.data D (SpacetimeNoiseDilation.isometry (timeScale n) (time_pos n) J))
      basis (GasketColoredMildDilation.solution n α D basis f β u) :=
  bounded_rescaled P u.value (clockScale (timeScale n) (time_pos n)) (time_pos n) (dilation n) hu

end BCCK.GasketAmendedMildDilation

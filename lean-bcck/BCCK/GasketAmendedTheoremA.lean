module
public import BCCK.GasketCanonicalMildSolution
public import BCCK.ColoredBoundedUniqueness

/-! # Theorem A on the infinite Sierpiński gasket (revised source, P186-05)

For every admissible `α`, every `β` and every bounded measurable initial profile, the canonical
gasket field is a mild solution; it is the unique one in the white case, and the unique one
with locally bounded second moments (Definition `def:mild-PAM-solution`(ii)) in the colored case.
This instantiates the general amended Theorem A with the canonical gasket heat kernel.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BCCK.GasketDilationSpace
noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.GasketAmendedTheoremA
open GasketDilationSpace GasketDimensions GasketNormalizedMeasure GasketCanonicalSolutionDilation
open GasketCanonicalMildSolution

local instance : SigmaFinite normalized := GasketNormalizedMeasure.sigmaFinite
local notation "μ" => normalized
local notation "p" => GasketCanonicalHeat.kernel
local notation "heat" => GasketSourceHeatData.kernelProperties

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (β : ℝ) (f : Space → ℝ) (hf : Measurable f) (hfb : MemLp f ∞ μ)

include hf hfb in
/-- White noise on the gasket: existence, and uniqueness among all mild solutions. -/
theorem white_exists_unique (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
    (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ)) :
    ∃ s : WhiteMildCompetitor.Solution μ p (heat).measurable D basis f β,
      ∀ v : WhiteMildCompetitor.Solution μ p (heat).measurable D basis f β,
        ∀ (t : ℝ≥0) (x : Space),
          (fun ω ↦ v.value ((t,x),ω)) =ᵐ[P] fun ω ↦ s.value ((t,x),ω) :=
  ⟨whiteSolution β f hf hfb D basis, fun v t x ↦ white_unique β f hf hfb D basis v t x⟩

/-- The canonical colored gasket field has locally bounded second moments. -/
theorem colored_bounded (α : ℝ) (hα : 0 < α) (ha : Parameters.Admissible hausdorff walk α)
    (D : IsonormalData.Data (RieszSobolev.Sobolev μ α p (heat).measurable) Ω P)
    (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ α p (heat).measurable))) :
    ColoredBoundedUniqueness.Bounded μ p heat α f β D basis
      (coloredSolution β f hf hfb α hα ha D basis) :=
  ColoredBoundedUniqueness.constructed_bounded μ p heat exponent heatConstant upper α hα
    (color_range α ha).1 heatConstant_pos.le f β D basis (color_range α ha).2 hf hfb

/-- Colored noise on the gasket: uniqueness in the amended class. -/
theorem colored_unique (α : ℝ) (hα : 0 < α) (ha : Parameters.Admissible hausdorff walk α)
    (D : IsonormalData.Data (RieszSobolev.Sobolev μ α p (heat).measurable) Ω P)
    (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ α p (heat).measurable)))
    (v : ColoredMildCompetitor.Solution μ p (heat).measurable α D basis f β)
    (hv : ColoredBoundedUniqueness.Bounded μ p heat α f β D basis v) (t : ℝ≥0) (x : Space) :
    (fun ω ↦ v.value ((t,x),ω)) =ᵐ[P] fun ω ↦ colored α D basis hα ha β f hf hfb ((t,x),ω) :=
  ColoredBoundedUniqueness.unique μ p heat exponent heatConstant upper α hα
    (color_range α ha).1 heatConstant_pos.le f β D basis v
    (coloredSolution β f hf hfb α hα ha D basis) hv
    (colored_bounded β f hf hfb α hα ha D basis) t x

include hf hfb in
/-- Colored noise on the gasket: existence and uniqueness in the amended class. -/
theorem colored_exists_unique (α : ℝ) (hα : 0 < α) (ha : Parameters.Admissible hausdorff walk α)
    (D : IsonormalData.Data (RieszSobolev.Sobolev μ α p (heat).measurable) Ω P)
    (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ α p (heat).measurable))) :
    ∃ s : ColoredMildCompetitor.Solution μ p (heat).measurable α D basis f β,
      ColoredBoundedUniqueness.Bounded μ p heat α f β D basis s ∧
      ∀ v : ColoredMildCompetitor.Solution μ p (heat).measurable α D basis f β,
        ColoredBoundedUniqueness.Bounded μ p heat α f β D basis v →
        ∀ (t : ℝ≥0) (x : Space),
          (fun ω ↦ v.value ((t,x),ω)) =ᵐ[P] fun ω ↦ s.value ((t,x),ω) :=
  ⟨coloredSolution β f hf hfb α hα ha D basis, colored_bounded β f hf hfb α hα ha D basis,
    fun v hv t x ↦ colored_unique β f hf hfb α hα ha D basis v hv t x⟩

end BCCK.GasketAmendedTheoremA

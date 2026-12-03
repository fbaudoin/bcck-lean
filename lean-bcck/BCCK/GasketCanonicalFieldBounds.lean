module
public import BCCK.GasketCanonicalSolutionDilation

/-! # The actual chaos fields are independent of the upper-bound witnesses -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal BCCK.GasketDilationSpace
noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.GasketCanonicalFieldBounds
open GasketDilationSpace GasketDimensions GasketNormalizedMeasure
open GasketCanonicalSolutionDilation

local instance : SigmaFinite normalized := GasketNormalizedMeasure.sigmaFinite
local notation "μ" => normalized
local notation "p" => GasketCanonicalHeat.kernel
local notation "h" => GasketSourceHeatData.kernelProperties

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete] {ι : Type*}
variable (C : ℝ) (hC : 0 ≤ C) (hu : ∀ t > 0, ∀ x y : Space, p t x y ≤ C*t^(-exponent))

section White
variable (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))

theorem white_ae (β : ℝ) (f : Space → ℝ) (hf : Measurable f) (hfb : MemLp f ∞ μ)
    (t : ℝ) (ht : 0 < t) (x : Space) :
    (fun ω ↦ WhiteChaosJointField.field μ p (h).measurable (h).nonneg (h).mass
      (h).symmetric (h).chapman exponent C (fun t ht x ↦ hu t ht x x)
      exponent_lt_one hC β f hf hfb D basis ((t,x),ω)) =ᵐ[P]
      fun ω ↦ white D basis β f hf hfb ((t,x),ω) := by
  have h₁ := WhiteChaosJointField.field_ae μ p (h).measurable (h).nonneg (h).mass
    (h).symmetric (h).chapman exponent C (fun t ht x ↦ hu t ht x x)
    exponent_lt_one hC β f hf hfb D basis t ht x
  have h₂ := WhiteChaosJointField.field_ae μ p (h).measurable (h).nonneg (h).mass
    (h).symmetric (h).chapman exponent heatConstant (fun t ht x ↦ upper t ht x x)
    exponent_lt_one heatConstant_pos.le β f hf hfb D basis t ht x
  have he : WhiteSourceChaosSum.value μ p (h).measurable (h).nonneg (h).mass
      (h).symmetric (h).chapman exponent C (fun t ht x ↦ hu t ht x x)
      exponent_lt_one hC β f hf hfb D basis t ht x =
    WhiteSourceChaosSum.value μ p (h).measurable (h).nonneg (h).mass (h).symmetric
      (h).chapman exponent heatConstant (fun t ht x ↦ upper t ht x x)
      exponent_lt_one heatConstant_pos.le β f hf hfb D basis t ht x := by
    simp only [WhiteSourceChaosSum.value]
    congr 1
  rw [he] at h₁
  exact h₁.trans h₂.symm

end White

section Colored
variable (α : ℝ) (hα : 0 < α) (ha : Parameters.Admissible hausdorff walk α)
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ α p (h).measurable) Ω P)
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ α p (h).measurable)))

theorem colored_ae (β : ℝ) (f : Space → ℝ) (hf : Measurable f) (hfb : MemLp f ∞ μ)
    (t : ℝ) (ht : 0 < t) (x : Space) :
    (fun ω ↦ ColoredChaosJointField.field μ p h exponent C hu α hα
      (color_range α ha).1 hC (color_range α ha).2 f hf hfb β D basis ((t,x),ω)) =ᵐ[P]
      fun ω ↦ colored α D basis hα ha β f hf hfb ((t,x),ω) := by
  have h₁ := ColoredChaosJointField.field_ae μ p h exponent C hu α hα
    (color_range α ha).1 hC (color_range α ha).2 f hf hfb β D basis t ht x
  have h₂ := ColoredChaosJointField.field_ae μ p h exponent heatConstant upper α hα
    (color_range α ha).1 heatConstant_pos.le (color_range α ha).2 f hf hfb β D basis t ht x
  have he : ColoredSourceChaosSum.value μ p h exponent C hu α hα
      (color_range α ha).1 hC (color_range α ha).2 f hf hfb β D basis t ht x =
    ColoredSourceChaosSum.value μ p h exponent heatConstant upper α hα
      (color_range α ha).1 heatConstant_pos.le (color_range α ha).2 f hf hfb β D basis t ht x := by
    simp only [ColoredSourceChaosSum.value]
    congr 1
  rw [he] at h₁
  exact h₁.trans h₂.symm

end Colored
end BCCK.GasketCanonicalFieldBounds

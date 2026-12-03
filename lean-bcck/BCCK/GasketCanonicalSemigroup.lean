module
public import BCCK.ClosedFormSemigroup
public import BCCK.GasketHeatKernel
public import BCCK.GasketSemigroupRecurrence
public import BCCK.GasketYosidaOrder

/-! # The canonical positive conservative semigroup on the actual normalized gasket -/

@[expose] public section
open Filter MeasureTheory Set
open scoped BCCK.GasketDilationSpace ENNReal NNReal Topology
noncomputable section

namespace BCCK.GasketCanonicalSemigroup
open GasketDilationSpace GasketNormalizedMeasure GasketEnergyHilbert

local notation "ν" => normalized
local notation "H" => Lp ℝ (2:ℝ≥0∞) ν
local notation "𝒥" => GasketEnergyHilbert.inclusion
local notation "h𝒥" => GasketEnergyHilbert.ambient_norm_le
local notation "hD" => GasketRegularDirichletForm.dense_inclusion

/-- The evolution associated to the actual closed form on the normalized gasket. -/
abbrev operator : ℝ≥0 → H →L[ℝ] H :=
  ClosedFormSemigroup.operator 𝒥 h𝒥 hD

theorem strong_tendsto (t : ℝ≥0) (f : H) :
    Tendsto (fun n ↦ ContractiveOperatorExponential.evolution
      (ClosedFormYosidaApproximants.approximant 𝒥 n) (t:ℝ) f) atTop (𝓝 (operator t f)) :=
  (ClosedFormSemigroup.family 𝒥 h𝒥 hD).tendsto_limit t f

/-- The canonical evolution preserves nonnegativity almost everywhere. -/
theorem positive (t : ℝ≥0) (f : H) (hf : ∀ᵐ x ∂ν, 0 ≤ f x) :
    ∀ᵐ x ∂ν, 0 ≤ operator t f x :=
  (GasketYosidaOrder.strong_limit_order t t.property (operator t) (strong_tendsto t)).1 f hf

/-- The canonical evolution preserves the unit interval almost everywhere. -/
theorem unit_interval (t : ℝ≥0) (f : H) (hf : ∀ᵐ x ∂ν, f x ∈ Icc 0 1) :
    ∀ᵐ x ∂ν, operator t f x ∈ Icc 0 1 :=
  (GasketYosidaOrder.strong_limit_order t t.property (operator t) (strong_tendsto t)).2 f hf

/-- The actual associated positive semigroup required by the gasket heat kernel construction. -/
def semigroup : GasketHeatKernel.Semigroup where
  operator := operator
  continuous_orbit := ClosedFormSemigroup.continuous_orbit 𝒥 h𝒥 hD
  contraction := ClosedFormSemigroup.contraction 𝒥 h𝒥 hD
  symmetric := ClosedFormSemigroup.symmetric 𝒥 h𝒥 hD
  add := ClosedFormSemigroup.add 𝒥 h𝒥 hD
  zero := ClosedFormSemigroup.zero 𝒥 h𝒥 hD
  associated := ClosedFormSemigroup.associated 𝒥 h𝒥 hD
  positive := positive

/-- The canonical semigroup preserves normalized Hausdorff mass of nonnegative
integrable L² data at every nonnegative time. -/
theorem preserves_mass (t : ℝ≥0) (f : H) (hf : ∀ᵐ x ∂ν, 0 ≤ f x)
    (hf₁ : Integrable (f : Space → ℝ) ν) :
    Integrable (operator t f : Space → ℝ) ν ∧
      (∫ x, operator t f x ∂ν) = ∫ x, f x ∂ν :=
  GasketSemigroupRecurrence.conservative_of_association
    operator semigroup.continuous_orbit semigroup.contraction semigroup.add
    positive semigroup.zero semigroup.associated semigroup.symmetric unit_interval f hf hf₁ t

end BCCK.GasketCanonicalSemigroup

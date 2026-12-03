module
public import BCCK.SourceRieszSpectralAgreement

/-! # The source inverse power at all nonnegative orders -/

@[expose] public section
open MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace BCCK.SourceNonnegativeInversePower

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  (s : SourceHeatKernelProperties.SemigroupData μ p)

local notation "H" => Lp ℂ (2 : ℝ≥0∞) μ

/-- Positive orders use the original spectral inverse. At order zero
the domain is the whole original Hilbert space and the map is the identity. -/
def operator (α : ℝ≥0) : H →ₗ.[ℂ] H :=
  if h : 0 < (α : ℝ) then SourceRieszSpectralAgreement.inverse μ p k r C hu s α h
  else (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤

@[simp] theorem operator_zero :
    operator μ p k r C hu s 0 = (LinearMap.id : H →ₗ[ℂ] H).toPMap ⊤ := by
  simp [operator]

theorem operator_pos (α : ℝ≥0) (h : 0 < (α : ℝ)) :
    operator μ p k r C hu s α = SourceRieszSpectralAgreement.inverse μ p k r C hu s α h := by
  rw [operator, dite_eq_left h]

end BCCK.SourceNonnegativeInversePower

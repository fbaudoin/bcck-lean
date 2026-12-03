module
public import BCCK.GasketKernelMassAE
public import BCCK.GasketHeatMassUpgrade
public import BCCK.GasketHeatDilation

/-! # Conservative heat of the original normalized gasket form -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketCanonicalHeat
open GasketDilationSpace GasketNormalizedMeasure
open GasketCanonicalSemigroup

/-- The literal pointwise heat kernel of the original closed regular gasket form. -/
abbrev kernel : ℝ → Space → Space → ℝ := GasketHeatKernel.kernel semigroup

theorem preserves_mass (t : ℝ) (ht : 0 < t) (x : Space) :
    (∫⁻ y, ENNReal.ofReal (kernel t x y) ∂normalized) = 1 :=
  GasketHeatMassUpgrade.rowMass_eq_one semigroup GasketKernelMassAE.rowMass_le_one
    (fun s hs r hr y ↦ GasketKernelMassAE.rowMass_add s r hs hr y) t ht x

theorem integrable_row (t : ℝ) (ht : 0 < t) (x : Space) :
    Integrable (kernel t x) normalized :=
  GasketHeatMassUpgrade.row_integrable semigroup t ht x (by
    change (∫⁻ y, ENNReal.ofReal (kernel t x y) ∂normalized) ≠ ∞
    rw [preserves_mass t ht x]
    exact ENNReal.one_ne_top)

theorem integral_one (t : ℝ) (ht : 0 < t) (x : Space) :
    (∫ y, kernel t x y ∂normalized) = 1 := by
  rw [GasketHeatMassUpgrade.row_integral semigroup t ht x]
  change ((∫⁻ y, ENNReal.ofReal (kernel t x y) ∂normalized)).toReal = 1
  rw [preserves_mass t ht x,ENNReal.toReal_one]

/-- Exact pointwise original heat identity at every integer dilation. -/
theorem dilation_identity (n : ℤ) (t : ℝ) (ht : 0 < t) (x y : Space) :
    kernel ((5:ℝ)^n*t) (dilation n x) (dilation n y) = (3:ℝ)^(-n) * kernel t x y :=
  GasketHeatDilation.kernel_dilation semigroup n t ht x y

theorem uniform_upper_bound : ∃ C : ℝ, 0 < C ∧ ∀ t > 0, ∀ x y : Space,
    kernel t x y ≤ C * t^(-GasketDimensions.hausdorff/GasketDimensions.walk) :=
  GasketHeatKernel.uniform_upper_bound semigroup

theorem continuousOn_kernel :
    ContinuousOn (fun z : ℝ × (Space × Space) ↦ kernel z.1 z.2.1 z.2.2)
      {z | 0 < z.1} :=
  GasketHeatKernel.continuousOn_kernel semigroup

theorem measurable_kernel :
    Measurable (fun z : ℝ × (Space × Space) ↦ kernel z.1 z.2.1 z.2.2) :=
  GasketHeatKernel.measurable_kernel semigroup

theorem nonnegative_kernel (t : ℝ) (ht : 0 < t) (x y : Space) :
    0 ≤ kernel t x y :=
  GasketHeatKernel.nonnegative_kernel semigroup t ht x y

theorem symmetric_kernel (t : ℝ) (x y : Space) :
    kernel t x y = kernel t y x :=
  GasketHeatKernel.symmetric_kernel semigroup t x y

theorem chapman_kolmogorov (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (x y : Space) :
    Integrable (fun z ↦ kernel s x z * kernel t z y) normalized ∧
      (∫ z, kernel s x z * kernel t z y ∂normalized) = kernel (s+t) x y :=
  GasketHeatKernel.chapman_kolmogorov semigroup s t hs ht x y

end BCCK.GasketCanonicalHeat

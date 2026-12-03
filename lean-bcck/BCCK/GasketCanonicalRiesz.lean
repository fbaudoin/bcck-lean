module
public import BCCK.GasketCanonicalWalkDimension
public import BCCK.HeatDilationRiesz

/-! # Exact positive-order covariance bounds on the original intrinsic gasket -/

@[expose] public section
open MeasureTheory
open scoped ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketCanonicalRiesz
open GasketDilationSpace GasketDimensions GasketIntrinsicMetric

local notation "p" => GasketCanonicalHeat.kernel

/-- Pointwise two-sided bounds on the original Gamma-normalized covariance at every
off-diagonal pair and every admissible positive noise order. -/
theorem two_sided (α : ℝ) (hα : 0 < α) (hαmax : α < Real.log 3/(2*Real.log 5)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x y : Space, x ≠ y →
      ENNReal.ofReal (c*(distance x y)^(2*α*walk-hausdorff)) ≤ RieszKernel.kernel (2*α) p x y ∧
      RieszKernel.kernel (2*α) p x y ≤ ENNReal.ofReal (C*(distance x y)^(2*α*walk-hausdorff)) := by
  have hadm := (admissible_iff α).mpr ⟨hα.le,hαmax⟩
  have hαr := ((Parameters.admissible_iff positive_walk).mp hadm).2.1
  have hw : (1:ℝ) < walk := (by norm_num : (1:ℝ)<2).trans_le two_le_walk
  obtain ⟨c,C,hc,hC,h⟩ := GasketCanonicalWalkDimension.walk_dimension.2.2
  exact @RieszKernel.two_sided Space inferInstance GasketIntrinsicMetric.metric p
    GasketCanonicalHeat.measurable_kernel hausdorff walk (2*α) c C hw (mul_pos two_pos hα)
    hαr hc hC
    (fun t ht x y ↦ by simpa only [metric_dist,distance,neg_div,neg_mul,mul_assoc] using (h t ht x y).1)
    (fun t ht x y ↦ by simpa only [metric_dist,distance,neg_div,neg_mul,mul_assoc] using (h t ht x y).2)

/-- The actual extended covariance retains the exact scaling factor on the literal gasket. -/
theorem dilation (α : ℝ) (n : ℤ) (x y : Space) :
    RieszKernel.kernel (2*α) p (GasketDilationSpace.dilation n x) (GasketDilationSpace.dilation n y) =
      ENNReal.ofReal ((5:ℝ)^(2*α*n)*(3:ℝ)^(-n))*RieszKernel.kernel (2*α) p x y :=
  HeatDilationRiesz.gasket_covariance p GasketCanonicalHeat.measurable_kernel n
    (GasketDilationSpace.dilation n) (GasketDilationSpace.dilation n).measurable
    (GasketCanonicalHeat.dilation_identity n) α x y

end BCCK.GasketCanonicalRiesz

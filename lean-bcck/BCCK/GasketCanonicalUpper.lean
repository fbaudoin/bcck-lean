module
public import BCCK.GasketHeatAverageDilation
public import BCCK.GasketUnitWeightedAverage
public import BCCK.GasketDaviesScale
public import BCCK.GasketDyadicArithmetic

/-! # Full sub-Gaussian upper bound for the actual canonical gasket heat kernel -/

@[expose] public section
open scoped BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketCanonicalUpper
open GasketDilationSpace GasketIntrinsicMetric GasketDimensions GasketDyadicArithmetic
open GasketHeatPointwiseUpper GasketHeatAverageDilation GasketGlobalHarmonicWeight

local notation "d" => distance
local notation "S" => GasketCanonicalSemigroup.semigroup

theorem subgaussian_average :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ t > 0, ∀ x y : Space, ∀ r > 0,
      r ≤ d x y/4 →
      normalizedAverage S t x y r ≤ A * Real.exp (-c*travelExponent t x y) := by
  obtain ⟨η,ω,hη,hω,hunit⟩ := GasketUnitWeightedAverage.exists_unit_bound
  obtain ⟨c,hc,hs⟩ := GasketDaviesScale.optimize η (ω+1) hη (by linarith)
  refine ⟨Real.exp (2*η*diameterBound),c,Real.exp_pos _,hc,fun t ht x y r hr hgap ↦ ?_⟩
  have hxy : 0 < d x y := by linarith
  obtain ⟨n,hn⟩ := hs (d x y) t hxy ht
  let x' := dilation (-n) x
  let y' := dilation (-n) y
  let q := (2:ℝ)^n
  let r' := r/q
  let t' := t/(5:ℝ)^n
  have hq : 0 < q := by dsimp [q]; positivity
  have h5 : 0 < (5:ℝ)^n := by positivity
  have hr' : 0 < r' := div_pos hr hq
  have ht' : 0 < t' := div_pos ht h5
  have hd : d x' y' = d x y / q := by
    change d (dilation (-n) x) (dilation (-n) y) = _
    rw [distance_dilation,scale_distance_inverse,div_eq_mul_inv,mul_comm]
  have hr'g : r' ≤ d x' y'/4 := by
    rw [hd]
    change r/q ≤ d x y/q/4
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right hgap hq.le
  have hx : dilation n x' = x := by
    simpa only [neg_neg] using GasketEnergyDensity.dilation_inverse (-n) x
  have hy : dilation n y' = y := by
    simpa only [neg_neg] using GasketEnergyDensity.dilation_inverse (-n) y
  have hR : (2:ℝ)^n*r' = r := by
    change q*(r/q) = r
    rw [mul_div_cancel₀ _ hq.ne']
  have htT : (5:ℝ)^n*t' = t := mul_div_cancel₀ _ h5.ne'
  have havg := kernelAverage_dilation n t' ht' x' y' r'
  rw [htT,hx,hy,hR] at havg
  rw [havg]
  apply (hunit t' ht' x' y' r' hr' hr'g).trans
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [hd]
  have he : ω*t' - η*(d x y/q)/2 ≤ -c*travelExponent t x y := by
    change ω*(t/(5:ℝ)^n) - η*(d x y/q)/2 ≤ _
    have hopt : (ω+1)*t/(5:ℝ)^n - η*d x y/(2*q) ≤ -c*travelExponent t x y := by
      rw [← scale_walk n]
      exact hn
    have hωt : ω*(t/(5:ℝ)^n) ≤ (ω+1)*t/(5:ℝ)^n := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) ht.le) h5.le
    have hden : η*(d x y/q)/2 = η*d x y/(2*q) := by
      field_simp
    rw [hden]
    linarith
  linarith

/-- The canonical normalized gasket kernel has the original pointwise sub-Gaussian upper bound. -/
theorem subgaussian_upper :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t > 0, ∀ x y : Space,
      GasketCanonicalHeat.kernel t x y ≤
        C*t^(-(hausdorff/walk))*Real.exp (-c*((d x y)^walk/t)^(1/(walk-1))) := by
  obtain ⟨A,c,hA,hc,h⟩ := subgaussian_average
  exact GasketCanonicalPointwiseUpper.subgaussian_upper_of_averaged A c hA hc h

end BCCK.GasketCanonicalUpper

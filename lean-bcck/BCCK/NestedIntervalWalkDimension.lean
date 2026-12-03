module

public import BCCK.EuclideanGaussianSource
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The one-dimensional Gaussian diagonal forces the diffusive walk scale -/

@[expose] public section
open Filter
open scoped Topology
noncomputable section

namespace BCCK.NestedIntervalWalkDimension

theorem no_lower_of_inverse_sqrt (d a c : ℝ) (hd : 2 < d) (hc : 0 < c) :
    ¬ (∀ t > 0, c * t ^ (-(1:ℝ)/d) ≤ a * t ^ (-(1:ℝ)/2)) := by
  intro h
  let e : ℝ := 1/2-1/d
  have hd₀ : 0 < d := by linarith
  have he : 0 < e := sub_pos.mpr ((div_lt_iff₀ hd₀).mpr (by linarith))
  have hlim : Tendsto (fun t : ℝ ↦ a * t ^ (-e)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop he).const_mul a
  have hc' : ∀ᶠ t : ℝ in atTop, c ≤ a * t ^ (-e) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have h₁ := mul_le_mul_of_nonneg_right (h t ht) (Real.rpow_nonneg ht.le (1/d))
    rw [mul_assoc, mul_assoc, ← Real.rpow_add ht, ← Real.rpow_add ht,
      show -(1:ℝ)/d + 1/d = 0 by ring, Real.rpow_zero, mul_one,
      show -(1:ℝ)/2 + 1/d = -e by dsimp [e]; ring] at h₁
    exact h₁
  exact (not_le_of_gt hc) (le_of_tendsto_of_tendsto tendsto_const_nhds hlim hc')

theorem gaussian_diagonal (t : ℝ) (ht : 0 < t) (x : EuclideanGaussianHeat.Space 1) :
    EuclideanGaussianSource.sourceKernel 1 t x x =
      (Real.sqrt (4*Real.pi))⁻¹ * t ^ (-(1:ℝ)/2) := by
  rw [EuclideanGaussianSource.sourceKernel, PositiveTimeHeat.zeroExtend_of_pos _ ht,
    EuclideanGaussianHeat.power_formula t ht]
  simp

/-- Even at one point, the original one-dimensional Gaussian heat kernel
cannot have the source two-sided power with d_h = 1 and d_w > 2 at all times. -/
theorem gaussian_no_two_sided (d : ℝ) (hd : 2 < d) (x : EuclideanGaussianHeat.Space 1) :
    ¬ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t > 0,
      c * t ^ (-(1:ℝ)/d) ≤ EuclideanGaussianSource.sourceKernel 1 t x x ∧
        EuclideanGaussianSource.sourceKernel 1 t x x ≤ C * t ^ (-(1:ℝ)/d) := by
  rintro ⟨c,C,hc,_,h⟩
  apply no_lower_of_inverse_sqrt d ((Real.sqrt (4*Real.pi))⁻¹) c hd hc
  intro t ht
  simpa only [gaussian_diagonal t ht x] using (h t ht).1

/-- The same obstruction holds for the doubled Gaussian diagonal at the
reflecting endpoint of the half-line image kernel. -/
theorem doubled_gaussian_no_lower (d c : ℝ) (hd : 2 < d) (hc : 0 < c) :
    ¬ ∀ t > 0, c * t ^ (-(1:ℝ)/d) ≤
      2 * EuclideanGaussianSource.sourceKernel 1 t 0 0 := by
  intro h
  apply no_lower_of_inverse_sqrt d (2 * (Real.sqrt (4*Real.pi))⁻¹) c hd hc
  intro t ht
  simpa only [gaussian_diagonal t ht 0, mul_assoc] using h t ht

end BCCK.NestedIntervalWalkDimension

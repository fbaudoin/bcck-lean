module

public import PAM.MellinPowerIntegral

/-! # The scalar integral in BCCK's smoothed covariance estimate

This module proves the normalized positive-order time integral in
`eq:two-point-kernel` of the supplied source (lines 457–470). The heat-kernel
convolution identity and its covariance interpretation are separate obligations.
The white-noise endpoint is not obtained by setting alpha to zero here.
-/

@[expose] public section

open MeasureTheory Set

namespace BCCK.HeatCovarianceIntegral

/-- Absolute integrability of the scalar heat majorant, including its singularity at zero. -/
theorem integrable (α r s : ℝ) (hα : 0 < α) (hαr : 2 * α < r) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ t ^ (2 * α - 1) * (t + 2 * s) ^ (-r)) (Ioi 0) :=
  PAM.MellinPowerIntegral.integrable_shift (2 * α) r (2 * s)
    (mul_pos two_pos hα) hαr (mul_pos two_pos hs)

/-- Exact Gamma normalization of the positive-order covariance majorant. -/
theorem normalized (α r s : ℝ) (hα : 0 < α) (hαr : 2 * α < r) (hs : 0 < s) :
    (Real.Gamma (2 * α))⁻¹ *
      (∫ t in Ioi (0 : ℝ), t ^ (2 * α - 1) * (t + 2 * s) ^ (-r)) =
        (2 * s) ^ (2 * α - r) * Real.Gamma (r - 2 * α) / Real.Gamma r :=
  PAM.MellinPowerIntegral.normalized_integral_shift (2 * α) r (2 * s)
    (mul_pos two_pos hα) hαr (mul_pos two_pos hs)

/-- The majorant has precisely the source's power of time, with a positive explicit constant. -/
theorem normalized_scaling (α r : ℝ) (hα : 0 < α) (hαr : 2 * α < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s →
      (Real.Gamma (2 * α))⁻¹ *
        (∫ t in Ioi (0 : ℝ), t ^ (2 * α - 1) * (t + 2 * s) ^ (-r)) =
          C * s ^ (2 * α - r) := by
  refine ⟨2 ^ (2 * α - r) * Real.Gamma (r - 2 * α) / Real.Gamma r, ?_, ?_⟩
  · exact div_pos (mul_pos (Real.rpow_pos_of_pos two_pos _)
      (Real.Gamma_pos_of_pos (sub_pos.mpr hαr)))
      (Real.Gamma_pos_of_pos ((mul_pos two_pos hα).trans hαr))
  · intro s hs
    rw [normalized α r s hα hαr hs, Real.mul_rpow (by norm_num) hs.le]
    ring

end BCCK.HeatCovarianceIntegral

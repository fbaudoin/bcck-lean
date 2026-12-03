module

public import BCCK.HilbertWienerTransport

/-! # Exact real-order two energy in a given original scalar representative -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace BCCK.L2ScalarRepresentativeEnergy
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The actual real absolute power at order two is the ordinary square. -/
theorem abs_rpow_two (x : ℝ) : |x| ^ (2 : ℝ) = x ^ (2 : ℕ) := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, Real.rpow_natCast, sq_abs]

/-- Exact raw section integrability and square norm under the original noise measure. -/
theorem integrable_and_eq (u : Ω → ℝ) (v : Lp ℝ 2 P) (h : u =ᵐ[P] v) :
    Integrable (fun ω ↦ |u ω| ^ (2 : ℝ)) P ∧
      (∫ ω, |u ω| ^ (2 : ℝ) ∂P) = ‖v‖ ^ (2 : ℕ) := by
  constructor
  · simpa only [abs_rpow_two] using ((Lp.memLp v).ae_eq h.symm).integrable_sq
  · have he : (∫ ω, u ω ^ 2 ∂P) = ∫ ω, v ω ^ 2 ∂P := by
      apply integral_congr_ae
      filter_upwards [h] with ω hω
      rw [hω]
    simp only [abs_rpow_two]
    rw [he, ← real_inner_self_eq_norm_sq, PAM.L2Pairing.inner_eq_integral_mul]
    simp only [pow_two]

end BCCK.L2ScalarRepresentativeEnergy

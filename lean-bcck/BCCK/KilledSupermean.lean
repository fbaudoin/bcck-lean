module
public import BCCK.OscillationMinorization

/-! Signed supermean comparisons from an actual killed/survival decomposition.
The exit part retains its true mass and signed boundary bounds. No exit-at-horizon
nullness, finite ambient spatial mass or caloric assertion is presumed. -/
open MeasureTheory Set
@[expose] public section
noncomputable section
namespace BCCK.KilledSupermean

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]

/-- Exact signed boundary bounds, including negative lower values. -/
theorem boundary_bounds (ν : Measure Ω) [IsFiniteMeasure ν] (g : Ω → ℝ)
    (hi : Integrable g ν) (m M : ℝ) (hlo : ∀ᵐ ω ∂ν, m ≤ g ω)
    (hhi : ∀ᵐ ω ∂ν, g ω ≤ M) :
    m * ν.real univ ≤ ∫ ω, g ω ∂ν ∧ (∫ ω, g ω ∂ν) ≤ M * ν.real univ := by
  constructor
  · have h := integral_mono_ae (integrable_const m) hi hlo
    simpa only [integral_const, smul_eq_mul, mul_comm m] using h
  · have h := integral_mono_ae hi (integrable_const M) hhi
    simpa only [integral_const, smul_eq_mul, mul_comm M] using h

/-- The true residual mass gives both supermean inequalities by signed linearity. -/
theorem of_split (μ : Measure X) (k f : X → ℝ) (hk : Integrable k μ)
    (hi : Integrable (fun x ↦ k x * f x) μ) (m M u e : ℝ)
    (hsplit : u = (∫ x, k x * f x ∂μ) + e)
    (hlo : m * (1 - ∫ x, k x ∂μ) ≤ e)
    (hhi : e ≤ M * (1 - ∫ x, k x ∂μ)) :
    (∫ x, k x * (f x - m) ∂μ) ≤ u - m ∧
      (∫ x, k x * (M - f x) ∂μ) ≤ M - u := by
  have hel : (∫ x, k x * (f x - m) ∂μ) =
      (∫ x, k x * f x ∂μ) - m * (∫ x, k x ∂μ) := by
    simp_rw [mul_sub]
    rw [integral_sub hi (hk.mul_const m), integral_mul_const, mul_comm _ m]
  have heh : (∫ x, k x * (M - f x) ∂μ) =
      M * (∫ x, k x ∂μ) - (∫ x, k x * f x ∂μ) := by
    simp_rw [mul_sub]
    rw [integral_sub (hk.mul_const M) hi, integral_mul_const, mul_comm _ M]
  rw [hel, heh]
  constructor <;> nlinarith

/-- A genuine finite residual measure, its total-mass identity, and bounded boundary
values derive the supermean comparisons. Neither comparison is a supplied premise. -/
theorem of_boundary_integral (μ : Measure X) (k f : X → ℝ) (hk : Integrable k μ)
    (hi : Integrable (fun x ↦ k x * f x) μ)
    (ν : Measure Ω) [IsFiniteMeasure ν] (g : Ω → ℝ) (hgi : Integrable g ν)
    (m M u : ℝ) (hmass : (∫ x, k x ∂μ) + ν.real univ = 1)
    (hsplit : u = (∫ x, k x * f x ∂μ) + ∫ ω, g ω ∂ν)
    (hlo : ∀ᵐ ω ∂ν, m ≤ g ω) (hhi : ∀ᵐ ω ∂ν, g ω ≤ M) :
    (∫ x, k x * (f x - m) ∂μ) ≤ u - m ∧
      (∫ x, k x * (M - f x) ∂μ) ≤ M - u := by
  have hmass' : ν.real univ = 1 - ∫ x, k x ∂μ := by linarith
  have hbound := boundary_bounds ν g hgi m M hlo hhi
  rw [hmass'] at hbound
  exact of_split μ k f hk hi m M u _ hsplit hbound.1 hbound.2

end BCCK.KilledSupermean

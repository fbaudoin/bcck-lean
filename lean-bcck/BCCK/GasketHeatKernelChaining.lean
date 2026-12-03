module
public import BCCK.GasketHeatDiagonalScaling

/-! # Quantitative chaining through intrinsic gasket balls -/

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketHeatKernelChaining
open GasketDilationSpace GasketDimensions GasketHeatKernel GasketHeatEvaluation
open GasketIntrinsicMetric GasketNormalizedMeasure

local notation "μ" => normalized
local notation "B" => GasketBallVolume.ball
local notation "a" => (hausdorff / walk)

private theorem near_step {η τ : ℝ} {z w u v : Space}
    (hstep : distance z w ≤ η/2*τ^(1/walk))
    (hu : u ∈ B z (η/4*τ^(1/walk))) (hv : v ∈ B w (η/4*τ^(1/walk))) :
    distance u v ≤ η * τ^(1/walk) := by
  change distance u z < η/4*τ^(1/walk) at hu
  change distance v w < η/4*τ^(1/walk) at hv
  have htri := (distance_triangle u z v).trans (add_le_add le_rfl (distance_triangle z w v))
  rw [distance_comm w v] at htri
  linarith

theorem ball_scaled_volume (c q τ : ℝ) (hc : 0 < c) (hq : 0 < q) (hτ : 0 < τ)
    (hvol : ∀ x : Space, ∀ r > 0, ENNReal.ofReal (c*r^hausdorff) ≤ μ (B x r))
    (x : Space) :
    (c*q^hausdorff) * τ^a ≤ (μ).real (B x (q*τ^(1/walk))) := by
  have hr : 0 < q*τ^(1/walk) := mul_pos hq (Real.rpow_pos_of_pos hτ _)
  have h := ENNReal.toReal_mono (ball_finite x _ hr) (hvol x _ hr)
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ c * (q*τ^(1/walk))^hausdorff),
    Real.mul_rpow hq.le (Real.rpow_nonneg hτ.le _), ← Real.rpow_mul hτ.le,
    show 1 / walk * hausdorff = a by ring, ← mul_assoc] at h
  exact h

variable (S : Semigroup)
variable {l η : ℝ} (hnear : ∀ t : ℝ, 0 < t → ∀ x y : Space,
  distance x y ≤ η * t^(1/walk) → l*t^(-a) ≤ kernel S t x y)

include hnear in
/-- Each positive-volume intermediate ball contributes the same dimensionless factor. -/
theorem chain_bound (hl : 0 < l) (hη : 0 < η) (v β τ : ℝ)
    (hβ : 0 ≤ β) (hβv : β ≤ l*v) (hτ : 0 < τ)
    (hvol : ∀ x : Space, v*τ^a ≤ (μ).real (B x (η/4*τ^(1/walk))))
    (z : ℕ → Space) (n : ℕ)
    (hstep : ∀ i ≤ n, distance (z i) (z (i+1)) ≤ η/2*τ^(1/walk))
    (x y : Space) (hx : x ∈ B (z 0) (η/4*τ^(1/walk)))
    (hy : y ∈ B (z (n+1)) (η/4*τ^(1/walk))) :
    l*β^n*τ^(-a) ≤ kernel S ((n+1:ℕ)*τ) x y := by
  let r := η/4*τ^(1/walk)
  have hr : 0 < r := mul_pos (by positivity) (Real.rpow_pos_of_pos hτ _)
  have htpos : 0 < τ^(-a) := Real.rpow_pos_of_pos hτ _
  induction n generalizing y with
  | zero =>
    simpa only [pow_zero,mul_one,Nat.zero_add,Nat.cast_one,one_mul] using
      hnear τ hτ x y (near_step (hstep 0 le_rfl) hx hy)
  | succ n ih =>
    have hnτ : 0 < ((n+1:ℕ):ℝ)*τ := mul_pos (by positivity) hτ
    let A := B (z (n+1)) r
    let p : Space → ℝ := fun w ↦ kernel S ((n+1:ℕ)*τ) x w * kernel S τ w y
    have hCK := chapman_kolmogorov S ((n+1:ℕ)*τ) τ hnτ hτ x y
    let C := (l*β^n*τ^(-a)) * (l*τ^(-a))
    have hloc : ∫ _w in A, C ∂μ ≤ ∫ w in A, p w ∂μ := by
      apply setIntegral_mono_on (integrableOn_const (ball_finite _ _ hr))
        hCK.1.integrableOn (ball_measurable _ _)
      intro w hw
      have h1 := ih (fun i hi ↦ hstep i (hi.trans (Nat.le_succ n))) w hw
      have h2 := hnear τ hτ w y (near_step (hstep (n+1) le_rfl) hw hy)
      exact mul_le_mul h1 h2 (mul_nonneg hl.le htpos.le)
        (nonnegative_kernel S _ hnτ x w)
    have hglob : ∫ w in A, p w ∂μ ≤ ∫ w, p w ∂μ :=
      integral_mono_measure Measure.restrict_le_self
        (Eventually.of_forall (fun w ↦ mul_nonneg (nonnegative_kernel S _ hnτ x w)
          (nonnegative_kernel S _ hτ w y))) hCK.1
    rw [setIntegral_const,smul_eq_mul] at hloc
    have hvol' := mul_le_mul_of_nonneg_right (hvol (z (n+1))) (show 0 ≤ C by
      unfold C
      positivity)
    have hall := hvol'.trans (hloc.trans hglob)
    change v*τ^a*C ≤ ∫ w, kernel S ((n+1:ℕ)*τ) x w * kernel S τ w y ∂μ at hall
    rw [hCK.2] at hall
    have htime : ((n+1:ℕ):ℝ)*τ+τ = ((n+1+1:ℕ):ℝ)*τ := by push_cast; ring
    rw [htime] at hall
    change l*β^(n+1)*τ^(-a) ≤ _
    apply le_trans _ hall
    have he : τ^a*τ^(-a) = 1 := by
      rw [← Real.rpow_add hτ,add_neg_cancel,Real.rpow_zero]
    have hC : v*τ^a*C = l*β^n*τ^(-a)*(l*v) := by
      unfold C
      calc
        _ = (τ^a*τ^(-a)) * (l * β^n * τ^(-a) * (l*v)) := by ring
        _ = _ := by rw [he,one_mul]
    rw [hC,pow_succ]
    calc
      _ = l*β^n*τ^(-a)*β := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hβv (by positivity)

end BCCK.GasketHeatKernelChaining

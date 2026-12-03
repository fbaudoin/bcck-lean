module

public import PAM.HeatKernelComparison
public import PAM.HeatKernelDuhamel

/-!
# Integrated generator bounds for the original transition-mass kernel

The first-step formula bounds the integral of the original transition row;
exponential time comparison bounds the kernel integral. Their sum controls the
absolute graph generator, exactly as in the deterministic part of `lem:covariance-test`.
All interval integrals below have continuous, genuinely integrable integrands.
-/

@[expose] public section

open scoped BigOperators Classical

namespace PAM.LocallyFiniteGraph.WeightedGraph

noncomputable section

variable {V : Type*} (G : WeightedGraph V)

/-- Time comparison retains the original target mass in the transition-mass kernel. -/
theorem heatTransitionKernel_time_comparison (r τ : ℝ) (hr : 0 ≤ r) (hrt : r ≤ τ)
    (x y : V) :
    G.heatTransitionKernel r x y ≤ Real.exp (τ - r) * G.heatTransitionKernel τ x y := by
  change G.heatKernel r x y * G.mass y ≤
    Real.exp (τ - r) * (G.heatKernel τ x y * G.mass y)
  calc
    _ ≤ (Real.exp (τ - r) * G.heatKernel τ x y) * G.mass y :=
      mul_le_mul_of_nonneg_right (G.heatKernel_time_comparison r τ hr hrt x y)
        (show 0 ≤ G.mass y from (G.mass_pos y).le)
    _ = _ := mul_assoc _ _ _

/-- The finite real row difference is exactly the original complex graph Laplacian. -/
theorem ofReal_heatTransitionKernel_generator (t : ℝ) (x y : V) :
    ((G.heatTransitionRow t x y - G.heatTransitionKernel t x y : ℝ) : ℂ) =
      G.laplacian (fun z ↦ (G.heatTransitionKernel t z y : ℂ)) x := by
  rw [G.laplacian_eq_transitionAction_sub]
  simp only [Complex.ofReal_sub, heatTransitionRow, transitionAction,
    Complex.ofReal_sum, Complex.ofReal_mul]

/-- The absolute generator is genuinely interval integrable, including at time zero. -/
theorem intervalIntegrable_abs_heatTransitionKernel_generator (τ : ℝ) (x y : V) :
    IntervalIntegrable
      (fun r ↦ |G.heatTransitionRow r x y - G.heatTransitionKernel r x y|)
      MeasureTheory.volume 0 τ :=
  ((G.continuous_heatTransitionRow x y).sub
    (G.continuous_heatTransitionKernel x y)).abs.intervalIntegrable 0 τ

/-- Exponential comparison bounds the time integral of a transition-mass coefficient. -/
theorem integral_heatTransitionKernel_le (τ : ℝ) (hτ : 0 ≤ τ) (x y : V) :
    (∫ r in (0 : ℝ)..τ, G.heatTransitionKernel r x y) ≤
      τ * Real.exp τ * G.heatTransitionKernel τ x y := by
  calc
    _ ≤ ∫ _ in (0 : ℝ)..τ, Real.exp τ * G.heatTransitionKernel τ x y := by
      apply intervalIntegral.integral_mono_on hτ
        ((G.continuous_heatTransitionKernel x y).intervalIntegrable 0 τ)
        (continuous_const.intervalIntegrable 0 τ)
      intro r hr
      have he : Real.exp (τ - r) ≤ Real.exp τ := Real.exp_le_exp.mpr (by linarith [hr.1])
      exact (G.heatTransitionKernel_time_comparison r τ hr.1 hr.2 x y).trans
        (mul_le_mul_of_nonneg_right he (G.heatTransitionKernel_nonneg τ hτ x y))
    _ = _ := by simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_assoc]

/-- The first-step formula bounds the time integral of the original transition row. -/
theorem integral_heatTransitionRow_le (τ : ℝ) (hτ : 0 ≤ τ) (x y : V) :
    (∫ r in (0 : ℝ)..τ, G.heatTransitionRow r x y) ≤
      Real.exp τ * G.heatTransitionKernel τ x y := by
  have hw : Continuous (fun r ↦ Real.exp (-(τ - r)) * G.heatTransitionRow r x y) :=
    (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).mul
      (G.continuous_heatTransitionRow x y)
  have hb := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hτ
    ((G.continuous_heatTransitionRow x y).intervalIntegrable 0 τ)
    ((continuous_const.mul hw).intervalIntegrable 0 τ) (fun r hr ↦ by
      have he : 1 ≤ Real.exp τ * Real.exp (-(τ - r)) := by
        rw [← Real.exp_add, show τ + -(τ - r) = r from by ring]
        exact Real.one_le_exp_iff.mpr hr.1
      calc
        G.heatTransitionRow r x y = 1 * G.heatTransitionRow r x y := (one_mul _).symm
        _ ≤ (Real.exp τ * Real.exp (-(τ - r))) * G.heatTransitionRow r x y :=
          mul_le_mul_of_nonneg_right he (G.heatTransitionRow_nonneg r hr.1 x y)
        _ = Real.exp τ * (Real.exp (-(τ - r)) * G.heatTransitionRow r x y) :=
          mul_assoc _ _ _)
  change (∫ r in (0 : ℝ)..τ, G.heatTransitionRow r x y) ≤
    ∫ r in (0 : ℝ)..τ, Real.exp τ *
      (Real.exp (-(τ - r)) * G.heatTransitionRow r x y) at hb
  rw [intervalIntegral.integral_const_mul] at hb
  have hf := G.heatTransitionKernel_firstStep τ x y
  have hd : 0 ≤ Real.exp (-τ) * (if x = y then (1 : ℝ) else 0) := by
    positivity
  exact hb.trans (mul_le_mul_of_nonneg_left (by linarith [hf]) (Real.exp_pos τ).le)

/-- The integrated absolute generator estimate used in `lem:covariance-test`. -/
theorem integral_abs_heatTransitionKernel_generator_le (τ : ℝ) (hτ : 0 ≤ τ) (x y : V) :
    (∫ r in (0 : ℝ)..τ, |G.heatTransitionRow r x y - G.heatTransitionKernel r x y|) ≤
      Real.exp τ * (1 + τ) * G.heatTransitionKernel τ x y := by
  have hrow := (G.continuous_heatTransitionRow x y).intervalIntegrable
    (μ := MeasureTheory.volume) 0 τ
  have hkernel := (G.continuous_heatTransitionKernel x y).intervalIntegrable
    (μ := MeasureTheory.volume) 0 τ
  calc
    _ ≤ ∫ r in (0 : ℝ)..τ, G.heatTransitionRow r x y + G.heatTransitionKernel r x y := by
      apply intervalIntegral.integral_mono_on hτ
        (G.intervalIntegrable_abs_heatTransitionKernel_generator τ x y) (hrow.add hkernel)
      intro r hr
      have hrp := G.heatTransitionRow_nonneg r hr.1 x y
      have hkp := G.heatTransitionKernel_nonneg r hr.1 x y
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ = (∫ r in (0 : ℝ)..τ, G.heatTransitionRow r x y) +
        ∫ r in (0 : ℝ)..τ, G.heatTransitionKernel r x y :=
      intervalIntegral.integral_add hrow hkernel
    _ ≤ Real.exp τ * G.heatTransitionKernel τ x y +
        τ * Real.exp τ * G.heatTransitionKernel τ x y :=
      add_le_add (G.integral_heatTransitionRow_le τ hτ x y)
        (G.integral_heatTransitionKernel_le τ hτ x y)
    _ = _ := by ring

/-- The same estimate stated with the original graph Laplacian on physical kernel values. -/
theorem integral_norm_laplacian_heatTransitionKernel_le (τ : ℝ) (hτ : 0 ≤ τ) (x y : V) :
    (∫ r in (0 : ℝ)..τ,
      ‖G.laplacian (fun z ↦ (G.heatTransitionKernel r z y : ℂ)) x‖) ≤
      Real.exp τ * (1 + τ) * G.heatTransitionKernel τ x y := by
  simp_rw [← G.ofReal_heatTransitionKernel_generator, Complex.norm_real, Real.norm_eq_abs]
  exact G.integral_abs_heatTransitionKernel_generator_le τ hτ x y

end

end PAM.LocallyFiniteGraph.WeightedGraph

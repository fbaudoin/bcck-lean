module
public import BCCK.IncrementMomentArithmetic
public import BCCK.ShiftedPowerWindow

/-! # Exact ordinary source moment bound from the three genuine stochastic increments -/
@[expose] public section
open MeasureTheory Filter
noncomputable section
namespace BCCK.StochasticIncrementMoments

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
  {u a b c : Ω → ℝ} (p : ℝ) (hp : 2 ≤ p)
  (hu : AEMeasurable u P) (he : ∀ᵐ ω ∂P, u ω = a ω+b ω+c ω)
  (ha : Integrable (fun ω ↦ |a ω| ^ p) P)
  (hb : Integrable (fun ω ↦ |b ω| ^ p) P)
  (hc : Integrable (fun ω ↦ |c ω| ^ p) P)

include hp hu he ha hb hc in
/-- The sum uses the actual three moments and keeps the exact target powers. -/
theorem moment_le (x t Cx Ct Cs : ℝ) (x0 : 0 ≤ x) (t0 : 0 ≤ t)
    (hCx : 0 ≤ Cx) (hCt : 0 ≤ Ct) (hCs : 0 ≤ Cs)
    (ha' : (∫ ω, |a ω| ^ p ∂P)^(2/p) ≤ Cx*x^2)
    (hb' : (∫ ω, |b ω| ^ p ∂P)^(2/p) ≤ Ct*t^2)
    (hc' : (∫ ω, |c ω| ^ p ∂P)^(2/p) ≤ Cs*t^2) :
    Integrable (fun ω ↦ |u ω| ^ p) P ∧
      (∫ ω, |u ω| ^ p ∂P) ≤
        (3 : ℝ)^(p-1) * (Cx^(p/2)+Ct^(p/2)+Cs^(p/2)) * (x^p+t^p) := by
  have hp0 := zero_lt_two.trans_le hp
  have ha'' := IncrementMomentArithmetic.from_squared hp0
    (integral_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)) hCx x0 ha'
  have hb'' := IncrementMomentArithmetic.from_squared hp0
    (integral_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)) hCt t0 hb'
  have hc'' := IncrementMomentArithmetic.from_squared hp0
    (integral_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)) hCs t0 hc'
  have h := IncrementMomentArithmetic.sum_le P p (one_le_two.trans hp) hu he ha hb hc
  refine ⟨h.1,h.2.trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
  refine (add_le_add (add_le_add ha'' hb'') hc'').trans ?_
  have hn₁ := mul_nonneg (Real.rpow_nonneg hCx (p/2)) (Real.rpow_nonneg t0 p)
  have hn₂ := mul_nonneg (Real.rpow_nonneg hCt (p/2)) (Real.rpow_nonneg x0 p)
  have hn₃ := mul_nonneg (Real.rpow_nonneg hCs (p/2)) (Real.rpow_nonneg x0 p)
  nlinarith only [hn₁,hn₂,hn₃]

/-- A positive lag power divided by its power exponent is uniformly bounded on a finite window. -/
theorem terminal_mass_le {t T a : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) (ha : -1 < a) :
    t^(a+1)/(a+1) ≤ T^(a+1)/(a+1) :=
  div_le_div_of_nonneg_right (Real.rpow_le_rpow ht hT (by linarith)) (by linarith)

/-- The original short-interval exponent can be reduced to any strict allowed temporal exponent. -/
theorem short_mass_le {t T a θ : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) (hθ : 0 ≤ θ)
    (ha : -1 < a) (hθa : 2*θ ≤ a+1) :
    t^(a+1)/(a+1) ≤ T^(a+1-2*θ)/(a+1)*t^(2*θ) := by
  have h := ShiftedPowerWindow.lag_power_le (a+1) (2*θ) t T hθa ht hT (by linarith)
  exact (div_le_div_of_nonneg_right h (by linarith : 0 ≤ a+1)).trans_eq
    (mul_div_right_comm _ _ _)

end BCCK.StochasticIncrementMoments

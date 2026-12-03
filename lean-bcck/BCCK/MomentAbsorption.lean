module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Scalar absorption for the actual bracket moment bound -/

@[expose] public section
namespace BCCK.MomentAbsorption

/-- A mixed moment estimate absorbs its smaller power with a finite uniform constant. -/
theorem le_of_mixed (x y A B θ : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hθ : θ < 1)
    (h : x ≤ A*x^θ*y^(1-θ)+B*y) :
    x ≤ (2*B + (2*A)^(1/(1-θ))) * y := by
  by_cases hxy : x ≤ 2*B*y
  · refine hxy.trans ?_
    rw [add_mul]
    exact le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg (by positivity) _) hy)
  · have hx' : 0 < x := (by positivity : 0 ≤ 2*B*y).trans_lt (lt_of_not_ge hxy)
    have hxp : 0 < x^θ := Real.rpow_pos_of_pos hx' _
    have hsplit : x^θ*x^(1-θ)=x := by rw [← Real.rpow_add hx', show θ+(1-θ)=1 by ring,
      Real.rpow_one]
    have h₁ : x ≤ 2*A*x^θ*y^(1-θ) := by linarith
    have h₂ : x^(1-θ) ≤ (2*A)*y^(1-θ) := by
      apply le_of_mul_le_mul_left _ hxp
      calc
        x^θ*x^(1-θ) = x := hsplit
        _ ≤ 2*A*x^θ*y^(1-θ) := h₁
        _ = x^θ*((2*A)*y^(1-θ)) := by ring
    have hη : 0 < 1-θ := sub_pos.mpr hθ
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg hx _) h₂
      (one_div_nonneg.mpr hη.le)
    have hm : (1-θ)*(1/(1-θ))=1 := by field_simp
    rw [Real.mul_rpow (by positivity : 0 ≤ 2*A) (Real.rpow_nonneg hy _),
      ← Real.rpow_mul hx, ← Real.rpow_mul hy, hm, Real.rpow_one, Real.rpow_one] at hh
    refine hh.trans ?_
    rw [add_mul]
    exact le_add_of_nonneg_left (by positivity)

end BCCK.MomentAbsorption

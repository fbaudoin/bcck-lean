module
public import BCCK.GasketDimensions

/-! # Exact chain length and sub-Gaussian exponent for continuous gasket scales -/

@[expose] public section
noncomputable section

namespace BCCK.GasketChainingScale
open GasketDimensions

local notation "w" => walk

theorem walk_minus_one_pos : 0 < w-1 := by linarith [two_le_walk]

/-- A positive integer chain at this length has steps in the near-diagonal walk scale. -/
theorem step_of_length (d t η : ℝ) (hd : 0 ≤ d) (ht : 0 < t) (hη : 0 < η)
    (N : ℕ) (hN : 0 < N)
    (hNq : (2*d/(η*t^(1/w)))^(w/(w-1)) ≤ (N:ℝ)) :
    d/(N:ℝ) ≤ η/2*(t/(N:ℝ))^(1/w) := by
  have htw : 0 < t^(1/w) := Real.rpow_pos_of_pos ht _
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hq : 0 ≤ 2*d/(η*t^(1/w)) := by positivity
  have hζ : 0 ≤ 1-1/w := by
    rw [sub_nonneg, div_le_one positive_walk]
    linarith [two_le_walk]
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hq _) hNq hζ
  have hcon : w/(w-1)*(1-1/w) = 1 := by
    field_simp [positive_walk.ne',walk_minus_one_pos.ne']
  rw [← Real.rpow_mul hq,hcon,Real.rpow_one,Real.rpow_sub hN',Real.rpow_one] at h
  rw [Real.div_rpow ht.le hN'.le]
  apply (div_le_iff₀ hN').mpr
  have hh := (div_le_iff₀ (mul_pos hη htw)).mp h
  have hf :
      η/2*(t^(1/w)/(N:ℝ)^(1/w))*(N:ℝ) =
        ((N:ℝ)/(N:ℝ)^(1/w)*(η*t^(1/w)))/2 := by ring
  rw [hf]
  linarith

/-- The explicit chain-length power is the source's sub-Gaussian exponent times a constant. -/
theorem distance_scale (d t η : ℝ) (hd : 0 ≤ d) (ht : 0 < t) (hη : 0 < η) :
    (2*d/(η*t^(1/w)))^(w/(w-1)) =
      (2/η)^(w/(w-1)) * (d^w/t)^(1/(w-1)) := by
  have hd' : 0 ≤ d/t^(1/w) := by positivity
  rw [show 2*d/(η*t^(1/w)) = (2/η)*(d/t^(1/w)) by ring,
    Real.mul_rpow (by positivity : 0 ≤ (2:ℝ)/η) hd']
  congr 1
  rw [Real.div_rpow hd (Real.rpow_nonneg ht.le _), Real.div_rpow (Real.rpow_nonneg hd _) ht.le,
    ← Real.rpow_mul ht.le, ← Real.rpow_mul hd]
  have he : (1/w)*(w/(w-1)) = 1/(w-1) := by
    field_simp [positive_walk.ne',walk_minus_one_pos.ne']
  rw [he, div_eq_mul_inv w (w-1),one_div]

end BCCK.GasketChainingScale

module

public import BCCK.EuclideanGaussianHeat
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Counterexample to the printed Chen–Huang time-increment estimate -/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace BCCK.ChenHuangTimeIncrementCounterexample

/-- Chen–Huang (1.7) uses variance equal to elapsed time and generator Δ/2. -/
def gaussian (d : ℕ) (t : ℝ) (x : EuclideanGaussianHeat.Space d) : ℝ :=
  (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * t))

/-- Half the elapsed time in the project's Δ normalization is the cited Gaussian. -/
theorem gaussian_eq_half_heat (d : ℕ) (t : ℝ) (ht : 0 < t)
    (x : EuclideanGaussianHeat.Space d) :
    gaussian d t x = EuclideanGaussianHeat.kernel (t / 2) x 0 := by
  have hbase : 0 < 2 * Real.pi * t := by positivity
  rw [gaussian, EuclideanGaussianHeat.kernel_formula _ (half_pos ht), dist_zero_right]
  rw [show 4 * Real.pi * (t / 2) = 2 * Real.pi * t by ring,
    show 4 * (t / 2) = 2 * t by ring]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hbase.le]
  rw [← Real.rpow_natCast ((2 * Real.pi * t) ^ (-(1 / 2 : ℝ))) d,
    ← Real.rpow_mul hbase.le]
  rw [show -(d : ℝ) / 2 = -(1 / 2 : ℝ) * (d : ℝ) by ring]

/-- Comparison constant and time factor as printed in (3.2). -/
def bound (d : ℕ) (α C t t' : ℝ) (x : EuclideanGaussianHeat.Space d) : ℝ :=
  C * t ^ (-α / 2) * gaussian d (4 * t') x * (t' - t) ^ (α / 2)

@[simp]
theorem gaussian_origin (d : ℕ) (t : ℝ) :
    gaussian d t 0 = (2 * Real.pi * t) ^ (-(d : ℝ) / 2) := by
  simp [gaussian]

/-- At the origin the fixed time-one Gaussian is positive, while the second row decays. -/
theorem tendsto_difference (d : ℕ) (hd : 0 < d) :
    Tendsto (fun t' : ℝ ↦ |gaussian d 1 0 - gaussian d t' 0|) atTop
      (𝓝 (gaussian d 1 0)) := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have he : 0 < (d : ℝ) / 2 := by positivity
  have hscale : 0 < 2 * Real.pi := by positivity
  have hg : Tendsto (fun t' : ℝ ↦ gaussian d t' 0) atTop (𝓝 0) := by
    have hp := tendsto_rpow_neg_atTop he
    have hm := hp.const_mul ((2 * Real.pi) ^ (-(d : ℝ) / 2))
    rw [mul_zero] at hm
    refine hm.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t' ht'
    rw [gaussian_origin, Real.mul_rpow hscale.le ht']
    congr 2
    ring
  have hpos : 0 < gaussian d 1 0 := by
    rw [gaussian_origin]
    exact Real.rpow_pos_of_pos (by positivity) _
  simpa only [sub_zero, abs_of_pos hpos] using
    (tendsto_const_nhds.sub hg :
      Tendsto (fun t' : ℝ ↦ gaussian d 1 0 - gaussian d t' 0) atTop
        (𝓝 (gaussian d 1 0 - 0))).abs

/-- The cited right side tends to zero at time one when the dimension exceeds the exponent. -/
theorem tendsto_bound (d : ℕ) (α C : ℝ) (hα : 0 < α) (hαd : α < d) (hC : 0 ≤ C) :
    Tendsto (fun t' : ℝ ↦ bound d α C 1 t' 0) atTop (𝓝 0) := by
  have hγ : 0 < ((d : ℝ) - α) / 2 := by positivity
  have hscale : 0 < 8 * Real.pi := by positivity
  have hm := (tendsto_rpow_neg_atTop hγ).const_mul (C * (8 * Real.pi) ^ (-(d : ℝ) / 2))
  rw [mul_zero] at hm
  refine squeeze_zero' ?_ ?_ hm
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t' ht'
    rw [bound, gaussian_origin]
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t' ht'
    have ht : 0 < t' := zero_lt_one.trans_le ht'
    have hπt : 2 * Real.pi * (4 * t') = 8 * Real.pi * t' := by ring
    have hpow := Real.rpow_le_rpow (sub_nonneg.mpr ht') (sub_le_self t' zero_le_one) (show 0 ≤ α / 2 by positivity)
    rw [bound, Real.one_rpow, mul_one, gaussian_origin, hπt, Real.mul_rpow hscale.le ht.le]
    calc
      _ ≤ C * ((8 * Real.pi) ^ (-(d : ℝ) / 2) * t' ^ (-(d : ℝ) / 2)) *
        t' ^ (α / 2) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (C * (8 * Real.pi) ^ (-(d : ℝ) / 2)) *
        (t' ^ (-(d : ℝ) / 2) * t' ^ (α / 2)) := by ring
      _ = _ := by
        rw [← Real.rpow_add ht]
        congr 2
        ring

/-- For each comparison constant the printed estimate eventually fails at x=0 and t=1. -/
theorem eventually_failure (d : ℕ) (α C : ℝ) (hα : 0 < α)
    (hαd : α < d) (hC : 0 ≤ C) :
    ∀ᶠ t' : ℝ in atTop, 1 ≤ t' ∧
      bound d α C 1 t' 0 < |gaussian d 1 0 - gaussian d t' 0| := by
  have hd : 0 < d := Nat.cast_pos.mp (hα.trans hαd)
  have hpos : 0 < gaussian d 1 0 := by
    rw [gaussian_origin]
    exact Real.rpow_pos_of_pos (by positivity) _
  have h := (tendsto_bound d α C hα hαd hC).eventually_lt (tendsto_difference d hd) hpos
  filter_upwards [eventually_ge_atTop (1 : ℝ), h] with t' ht' h'
  exact ⟨ht', h'⟩

/-- There is no time-uniform constant in the published inequality (3.2). -/
theorem no_uniform_bound (d : ℕ) (α : ℝ) (hα : 0 < α) (_hα₁ : α ≤ 1) (hαd : α < d) :
    ¬ ∃ C > 0, ∀ (t t' : ℝ) (x : EuclideanGaussianHeat.Space d), 0 < t → t ≤ t' →
      |gaussian d t x - gaussian d t' x| ≤ bound d α C t t' x := by
  rintro ⟨C, hC, hbound⟩
  obtain ⟨t', ht', hfail⟩ := (eventually_failure d α C hα hαd hC.le).exists
  exact (not_lt_of_ge (hbound 1 t' 0 zero_lt_one ht')) hfail

end BCCK.ChenHuangTimeIncrementCounterexample

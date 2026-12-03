module

public import BCCK.DensePositiveTimeGrid
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # DyadicCollarGrid foundations

The actual dyadic partition has positive increments, retains the horizon, and
refines by exact inclusion. Its mesh tends to zero and its union meets every
neighborhood of every point of the compact time interval, including zero.
These grid facts supply reflected positive-time collar products without a
boundary-nullity assumption or bare measurable-ball time slicing.
-/

@[expose] public section
open Set Filter
open scoped Topology NNReal Classical
noncomputable section
namespace BCCK.DyadicCollarGrid

def step (h : ℝ≥0) (n : ℕ) : ℝ≥0 := h / (2 : ℝ≥0)^n

def grid (h : ℝ≥0) (n : ℕ) : Finset ℝ≥0 :=
  (Finset.Icc 1 (2^n)).image (fun j : ℕ ↦ (j : ℝ≥0) * step h n)

theorem step_pos (h : ℝ≥0) (hh : 0 < h) (n : ℕ) : 0 < step h n := by
  unfold step
  positivity

theorem positive (h : ℝ≥0) (hh : 0 < h) (n : ℕ) : ∀ u ∈ grid h n, 0 < u := by
  intro u hu
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
  have hj' : 0 < j := (Finset.mem_Icc.mp hj).1
  exact mul_pos (Nat.cast_pos.mpr hj') (step_pos h hh n)

theorem le_horizon (h : ℝ≥0) (n : ℕ) : ∀ u ∈ grid h n, u ≤ h := by
  intro u hu
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
  have hj' : (j : ℝ≥0) ≤ 2^n := by exact_mod_cast (Finset.mem_Icc.mp hj).2
  calc
    _ ≤ (2 : ℝ≥0)^n * step h n := mul_le_mul_of_nonneg_right hj' (zero_le : 0 ≤ step h n)
    _ = h := by rw [step, mul_div_cancel₀ _ (by positivity)]

theorem horizon_mem (h : ℝ≥0) (n : ℕ) : h ∈ grid h n := by
  apply Finset.mem_image.mpr
  refine ⟨2^n, Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) n), le_rfl⟩, ?_⟩
  simp only [Nat.cast_pow, Nat.cast_ofNat, step]
  exact mul_div_cancel₀ _ (by positivity)

theorem step_succ (h : ℝ≥0) (n : ℕ) : 2 * step h (n+1) = step h n := by
  dsimp only [step]
  rw [pow_succ]
  field_simp

theorem subset_succ (h : ℝ≥0) (n : ℕ) : grid h n ⊆ grid h (n+1) := by
  intro u hu
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
  apply Finset.mem_image.mpr
  refine ⟨2*j, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega, ?_⟩, ?_⟩
  · simpa only [pow_succ, Nat.mul_comm] using Nat.mul_le_mul_left 2 (Finset.mem_Icc.mp hj).2
  · rw [Nat.cast_mul, Nat.cast_ofNat]
    calc
      _ = (j : ℝ≥0) * (2 * step h (n+1)) := by ring
      _ = _ := by rw [step_succ]

theorem monotone (h : ℝ≥0) : Monotone (grid h) := monotone_nat_of_le_succ (subset_succ h)

theorem exists_near (h : ℝ≥0) (hh : 0 < h) (n : ℕ) (u : ℝ≥0) (hu : u ≤ h) :
    ∃ v ∈ grid h n, dist u v ≤ (step h n : ℝ) := by
  have hd := step_pos h hh n
  by_cases hu0 : u = 0
  · subst u
    refine ⟨step h n, ?_, ?_⟩
    · apply Finset.mem_image.mpr
      refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, ?_⟩, ?_⟩
      · exact Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) n)
      · simp
    · simp [NNReal.dist_eq]
  · let j := Nat.ceil (u / step h n)
    have hj0 : 1 ≤ j := Nat.one_le_ceil_iff.mpr (div_pos (pos_iff_ne_zero.mpr hu0) hd)
    have hjN : j ≤ 2^n := by
      apply Nat.ceil_le.mpr
      rw [div_le_iff₀ hd]
      simp only [Nat.cast_pow, Nat.cast_ofNat]
      rw [step, mul_div_cancel₀ _ (by positivity)]
      exact hu
    have hbot : u ≤ (j : ℝ≥0) * step h n :=
      (div_le_iff₀ hd).mp (Nat.le_ceil (u / step h n))
    have htop : (j : ℝ≥0) * step h n < u + step h n := by
      have he := (mul_lt_mul_of_pos_right
        (Nat.ceil_lt_add_one (zero_le : 0 ≤ u / step h n)) hd)
      simpa only [add_mul, div_mul_cancel₀ _ hd.ne', one_mul] using he
    refine ⟨(j : ℝ≥0) * step h n, Finset.mem_image.mpr ⟨j,
      Finset.mem_Icc.mpr ⟨hj0, hjN⟩, rfl⟩, ?_⟩
    rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hbot))]
    have he := NNReal.coe_lt_coe.mpr htop
    simp only [NNReal.coe_add] at he
    linarith

theorem tendsto_step (h : ℝ≥0) : Tendsto (step h) atTop (𝓝 0) := by
  change Tendsto (fun n ↦ h / (2 : ℝ≥0)^n) atTop (𝓝 0)
  have he := (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ h) atTop (𝓝 h)).mul
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ≥0)) (by norm_num))
  simpa only [step, one_div_pow, mul_zero, mul_one_div] using
    (he : Tendsto (fun n : ℕ ↦ h * ((1/2 : ℝ≥0)^n)) atTop (𝓝 (h * 0)))

/-- The actual nested uniform grids meet every neighborhood of every horizon point. -/
theorem hits_open (h : ℝ≥0) (hh : 0 < h) (u : ℝ≥0) (hu : u ≤ h)
    (U : Set ℝ≥0) (hU : IsOpen U) (huU : u ∈ U) : ∃ n, ∃ v ∈ grid h n, v ∈ U := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hU u huU
  have he : ∀ᶠ n : ℕ in atTop, (step h n : ℝ) < ε :=
    (tendsto_order.mp ((NNReal.continuous_coe.tendsto 0).comp (tendsto_step h))).2 ε hε
  obtain ⟨n, hn⟩ := he.exists
  obtain ⟨v, hv, hdist⟩ := exists_near h hh n u hu
  exact ⟨n, v, hv, hεU (by rw [Metric.mem_ball, dist_comm]; exact hdist.trans_lt hn)⟩

end BCCK.DyadicCollarGrid

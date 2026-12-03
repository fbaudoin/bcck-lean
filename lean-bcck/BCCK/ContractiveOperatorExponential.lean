module
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! # Exponentials of bounded operators obtained from contractions -/

@[expose] public section
noncomputable section

namespace BCCK.ContractiveOperatorExponential

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
local notation "L" => (H →L[ℝ] H)

omit [CompleteSpace H] in
theorem exp_norm_le (A : L) : ‖NormedSpace.exp A‖ ≤ Real.exp ‖A‖ := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · rw [Subsingleton.elim (NormedSpace.exp A) 0,norm_zero]
    exact (Real.exp_pos _).le
  have hs := NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) A
  have hr := NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) ‖A‖
  rw [NormedSpace.exp_eq_tsum ℝ, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  refine (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun n ↦ ?_) ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ((n.factorial:ℝ)⁻¹)),smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le A n) (by positivity)
  · apply hr.congr
    intro n
    rw [Real.norm_eq_abs,smul_eq_mul,abs_of_nonneg (by positivity)]

theorem exp_add {A B : L} (h : Commute A B) :
    NormedSpace.exp (A+B) = NormedSpace.exp A * NormedSpace.exp B := by
  apply NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) h <;>
    rw [NormedSpace.expSeries_radius_eq_top, Metric.eball_top_eq_univ] <;> exact Set.mem_univ _

/-- The literal exponential of a real bounded operator at real time. -/
def evolution (A : L) (t : ℝ) : L := NormedSpace.exp (t • A)

omit [CompleteSpace H] in
theorem evolution_zero (A : L) : evolution A 0 = 1 := by
  simp [evolution]

theorem evolution_add (A : L) (s t : ℝ) :
    evolution A (s+t) = evolution A s * evolution A t := by
  rw [evolution,add_smul,exp_add (((Commute.refl A).smul_left s).smul_right t)]
  rfl

/-- The same exponential is a Poisson weighting of the bounded contraction. -/
theorem shifted_factor (J : L) (q : ℝ) :
    evolution (J-1) q = Real.exp (-q) • NormedSpace.exp (q • J) := by
  unfold evolution
  have he : q • (J-1) = (-q) • (1:L) + q • J := by module
  rw [he,exp_add (((Commute.one_left J).smul_left (-q)).smul_right q)]
  have hexp : NormedSpace.exp ((-q) • (1:L)) = Real.exp (-q) • (1:L) := by
    simpa only [← Real.exp_eq_exp_ℝ,Algebra.algebraMap_eq_smul_one] using
      (NormedSpace.algebraMap_exp_comm (𝕂 := ℝ) (𝔸 := L) (-q)).symm
  rw [hexp,smul_mul_assoc,one_mul]

theorem shifted_norm_le_one (J : L) (hJ : ‖J‖ ≤ 1) (q : ℝ) (hq : 0 ≤ q) :
    ‖evolution (J-1) q‖ ≤ 1 := by
  rw [shifted_factor,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have hnorm : ‖q • J‖ ≤ q := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hq]
    exact mul_le_of_le_one_right hq hJ
  calc
    _ ≤ Real.exp (-q) * Real.exp q :=
      mul_le_mul_of_nonneg_left ((exp_norm_le _).trans (Real.exp_le_exp.mpr hnorm))
        (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]

theorem scaled_shifted_norm_le_one (J : L) (hJ : ‖J‖ ≤ 1) (c : ℝ) (hc : 0 ≤ c)
    (t : ℝ) (ht : 0 ≤ t) : ‖evolution (c • (J-1)) t‖ ≤ 1 := by
  change ‖NormedSpace.exp (t • c • (J-1))‖ ≤ 1
  rw [smul_smul]
  exact shifted_norm_le_one J hJ (t*c) (mul_nonneg ht hc)

end BCCK.ContractiveOperatorExponential

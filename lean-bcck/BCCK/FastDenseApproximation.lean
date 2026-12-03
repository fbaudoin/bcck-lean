module
public import BCCK.FormContinuousApproximation
/-! # Dense normed cores provide genuinely fast approximants

An actual dense set supplies approximants with geometric norm errors. Their
scaled consecutive differences are summable; no completeness is required.
-/

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace BCCK.FastDenseApproximation
variable {V : Type*} [NormedAddCommGroup V]

theorem exists_sequence (D : Set V) (hD : Dense D) (u : V) :
    ∃ v : ℕ → V, (∀ n, v n ∈ D) ∧ Tendsto v atTop (𝓝 u) ∧
      Summable (fun n ↦ ((1/2 : ℝ)^n)⁻¹ * ‖v n-v (n+1)‖) := by
  choose v hv hd using fun n : ℕ ↦ hD.exists_dist_lt u
    (by positivity : 0 < (1/8 : ℝ)^n)
  have hnorm (n : ℕ) : ‖v n-u‖ ≤ (1/8 : ℝ)^n := by
    simpa only [dist_eq_norm, norm_sub_rev] using (hd n).le
  have ht : Tendsto (fun n : ℕ ↦ (1/8 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hvlim : Tendsto v atTop (𝓝 u) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hnorm ht
  refine ⟨v,hv,hvlim,?_⟩
  have hsum : Summable (fun n : ℕ ↦ (9/8 : ℝ)*(1/4 : ℝ)^n) :=
    (summable_geometric_of_abs_lt_one (by norm_num : |(1/4 : ℝ)| < 1)).mul_left _
  apply Summable.of_nonneg_of_le (fun n ↦ by positivity) _ hsum
  intro n
  calc
    ((1/2 : ℝ)^n)⁻¹ * ‖v n-v (n+1)‖ ≤
        ((1/2 : ℝ)^n)⁻¹ * (‖v n-u‖+‖v (n+1)-u‖) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [norm_sub_rev (u : V) (v (n+1))] using
        norm_sub_le_norm_sub_add_norm_sub (v n) u (v (n+1))
    _ ≤ ((1/2 : ℝ)^n)⁻¹ * ((1/8 : ℝ)^n+(1/8 : ℝ)^(n+1)) := by
      gcongr
      · exact hnorm n
      · exact hnorm (n+1)
    _ = (9/8 : ℝ)*(1/4 : ℝ)^n := by
      rw [pow_succ]
      have he : (1/8 : ℝ)^n = (1/2 : ℝ)^n*(1/4 : ℝ)^n := by
        rw [← mul_pow]; norm_num
      rw [he]
      field_simp
      ring
end BCCK.FastDenseApproximation

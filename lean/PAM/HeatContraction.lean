module

public import PAM.HeatOperator

/-!
# Self-adjointness and contraction of the heat operators

For real time the exponential of the existing self-adjoint generator is self-adjoint.
For nonnegative time we factor `exp (t(P-I)) = exp (-t) • exp (tP)` and dominate
the latter operator series by the scalar exponential series, using the proved bound
`‖P‖ ≤ 1`. The argument also covers the zero Hilbert space.
-/

@[expose] public section

namespace PAM.LocallyFiniteGraph.WeightedGraph

noncomputable section

variable {V : Type*} (G : WeightedGraph V)

local instance : NormedAlgebra ℝ (G.Hilbert →L[ℂ] G.Hilbert) :=
  { ContinuousLinearMap.toNormedSpace, ContinuousLinearMap.algebra with }

local instance : NormedAlgebra ℚ (G.Hilbert →L[ℂ] G.Hilbert) :=
  { ContinuousLinearMap.toNormedSpace, ContinuousLinearMap.algebra with }

private theorem real_smul_operator (t : ℝ) (A : G.Hilbert →L[ℂ] G.Hilbert) :
    t • A = (t : ℂ) • A := by
  ext u x
  change t • (A u x) = (t : ℂ) * A u x
  exact Complex.real_smul

/-- The heat operator is self-adjoint at every real time. -/
theorem heatOperator_selfAdjoint (t : ℝ) : IsSelfAdjoint (G.heatOperator t) := by
  unfold heatOperator
  rw [G.real_smul_operator]
  have ht : IsSelfAdjoint (t : ℂ) := by simp [isSelfAdjoint_iff]
  exact (ht.smul G.laplacianOperator_selfAdjoint).exp

/-- Exponential factorization using the original normalization `Δ = P-I`. -/
theorem heatOperator_eq_exp_transition (t : ℝ) :
    G.heatOperator t = Real.exp (-t) • NormedSpace.exp (t • G.transitionOperator) := by
  unfold heatOperator
  simp only [G.real_smul_operator]
  have h : (t : ℂ) • G.laplacianOperator =
      (-(t : ℂ)) • (1 : G.Hilbert →L[ℂ] G.Hilbert) + (t : ℂ) • G.transitionOperator := by
    simp only [laplacianOperator, ContinuousLinearMap.one_def]
    rw [smul_sub (t : ℂ) G.transitionOperator (ContinuousLinearMap.id ℂ G.Hilbert),
      neg_smul (t : ℂ) (ContinuousLinearMap.id ℂ G.Hilbert)]
    simp only [sub_eq_add_neg, add_comm]
  have hc : Commute ((-(t : ℂ)) • (1 : G.Hilbert →L[ℂ] G.Hilbert))
      ((t : ℂ) • G.transitionOperator) := by
    change _ * _ = _ * _
    ext u
    simp only [mul_apply_eq_comp, smul_apply,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, map_smul, smul_smul,
      mul_comm]
  rw [h, NormedSpace.exp_add_of_commute hc]
  have he : NormedSpace.exp ((-(t : ℂ)) • (1 : G.Hilbert →L[ℂ] G.Hilbert)) =
      (Real.exp (-t) : ℂ) • (1 : G.Hilbert →L[ℂ] G.Hilbert) := by
    simpa only [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      Algebra.algebraMap_eq_smul_one] using
      (NormedSpace.algebraMap_exp_comm (𝕂 := ℂ)
        (𝔸 := G.Hilbert →L[ℂ] G.Hilbert) (-(t : ℂ))).symm
  rw [he]
  ext u
  simp only [mul_apply_eq_comp, smul_apply,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]

private theorem norm_exp_transition_le (t : ℝ) (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • G.transitionOperator)‖ ≤ Real.exp t := by
  have hp : ∀ n : ℕ, ‖(t • G.transitionOperator) ^ n‖ ≤ t ^ n := by
    intro n
    induction n with
    | zero =>
      simpa only [pow_zero, ContinuousLinearMap.one_def] using
        (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := G.Hilbert))
    | succ n ih =>
      calc
        ‖(t • G.transitionOperator) ^ (n + 1)‖ ≤
            ‖(t • G.transitionOperator) ^ n‖ * ‖t • G.transitionOperator‖ := by
          rw [pow_succ]
          exact norm_mul_le _ _
        _ ≤ t ^ n * t := by
          apply mul_le_mul ih
          · rw [norm_smul, Real.norm_of_nonneg ht]
            exact mul_le_of_le_one_right ht G.norm_transitionOperator_le
          · exact norm_nonneg _
          · exact pow_nonneg ht _
        _ = t ^ (n + 1) := (pow_succ _ _).symm
  have hs := NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) (t • G.transitionOperator)
  have hr := NormedSpace.expSeries_summable' (𝕂 := ℝ) t
  rw [NormedSpace.exp_eq_tsum ℝ, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  apply (norm_tsum_le_tsum_norm hs).trans
  apply hs.tsum_le_tsum _ hr
  intro n
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (hp n) (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- The heat exponential has operator norm at most one at nonnegative times. -/
theorem norm_heatOperator_le (t : ℝ) (ht : 0 ≤ t) : ‖G.heatOperator t‖ ≤ 1 := by
  rw [G.heatOperator_eq_exp_transition, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    Real.exp (-t) * ‖NormedSpace.exp (t • G.transitionOperator)‖ ≤
        Real.exp (-t) * Real.exp t :=
      mul_le_mul_of_nonneg_left (G.norm_exp_transition_le t ht) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Every weighted Hilbert vector is contracted for nonnegative time. -/
theorem norm_heatOperator_apply_le (t : ℝ) (ht : 0 ≤ t) (u : G.Hilbert) :
    ‖G.heatOperator t u‖ ≤ ‖u‖ := by
  calc
    ‖G.heatOperator t u‖ ≤ ‖G.heatOperator t‖ * ‖u‖ := (G.heatOperator t).le_opNorm u
    _ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right (G.norm_heatOperator_le t ht) (norm_nonneg u)
    _ = ‖u‖ := one_mul _

end

end PAM.LocallyFiniteGraph.WeightedGraph

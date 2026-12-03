module
public import BCCK.IsonormalFiltration
public import PAM.GaussianGridLaw

/-! # Original Gaussian future increments with their exact Hilbert variances -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace BCCK.GivenGaussianSteps
open PAM.GaussianGridLaw
variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data H Ω P)

def variance (a b : ℝ≥0) (v : H) : ℝ≥0 := Real.toNNReal (((b : ℝ) - a) * ‖v‖^2)

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem coe_variance (a b : ℝ≥0) (hab : a ≤ b) (v : H) :
    ((variance a b v : ℝ≥0) : ℝ) = ((b : ℝ) - a) * ‖v‖^2 := by
  exact Real.coe_toNNReal _ (mul_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)) (sq_nonneg _))

omit [P.IsComplete] in
/-- The original increment has its exact one-dimensional Gaussian law, including zero variance. -/
theorem hasLaw (a b : ℝ≥0) (hab : a ≤ b) (v : H) :
    HasLaw (increment D.indexedNoise a b v) (gaussianReal 0 (variance a b v)) P := by
  let N := D.indexedNoise
  have hG := (gaussian_increments N (fun _ : Unit ↦ a) (fun _ ↦ b) (fun _ ↦ v))
    |>.hasGaussianLaw_eval ()
  change HasGaussianLaw (increment N a b v) P at hG
  have hmeans : (∫ ω, increment N a b v ω ∂P) = 0 := integral_increment N a b v
  have hvar : Var[increment N a b v; P] = ((b : ℝ) - a) * ‖v‖^2 := by
    rw [← covariance_self hG.memLp_two.aemeasurable, covariance_increment N a b hab v v]
    change _ * inner ℝ v v = _
    rw [real_inner_self_eq_norm_sq]
  refine ⟨hG.aemeasurable, ?_⟩
  rw [hG.map_eq_gaussianReal, hmeans, hvar]
  rfl

/-- Joint independence from the whole original null-augmented past, for any family of directions. -/
theorem independent {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H)) (a b : ℝ≥0) (hab : a ≤ b) {J A : Type*} [MeasurableSpace A]
    (u : J → H) (X : Ω → A) (hX : Measurable[D.filtration a] X) :
    IndepFun X (fun ω j ↦ increment D.indexedNoise a b (u j) ω) P := by
  let N := D.indexedNoise
  let F (ω : Ω) (q : {q : ℝ≥0 × H // a ≤ q.1}) := N.W q.1.1 q.1.2 ω - N.W a q.1.2 ω
  have hI : Indep (PAM.SpatialNoiseFiltration.completedNatural N.W N.measurable P a)
      (MeasurableSpace.comap F inferInstance) P :=
    PAM.SpatialNoiseFiltration.indep_completedNatural_future N.W N.covariance N.measurable
      N.gaussian N.centered N.moment a
  apply indep_of_indep_of_le hI
  · rw [← IsonormalFiltration.filtration_eq D basis]
    exact hX.comap_le
  · apply Measurable.comap_le
    exact (Measurable.of_eval (fun j ↦
      measurable_pi_apply (⟨(b,u j),hab⟩ : {q : ℝ≥0 × H // a ≤ q.1}))).comp
        (measurable_iff_comap_le.mpr le_rfl :
          Measurable[MeasurableSpace.comap F inferInstance] F)

end BCCK.GivenGaussianSteps

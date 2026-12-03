module

public import PAM.GaussianWickLinear
public import PAM.GaussianWickProduct
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Independence.Integration

/-!
# Exact Gaussian exponential tests on finite orthogonal isonormal families

Independence is derived from joint Gaussianity and the original Hilbert
pairing. Zero vectors are allowed throughout. Linear tests against the
compensated exponential factor into their signed projection pairings.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators

noncomputable section

namespace PAM.IsonormalWickOrthogonal

variable {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (W : H →ₗᵢ[ℝ] Lp ℝ 2 μ)
variable (hLaw : ∀ h : H, HasLaw (W h : Ω → ℝ) (gaussianReal 0 (‖h‖ ^ 2).toNNReal) μ)
include hLaw

/-- Every original deterministic integral is centered. -/
theorem mean (h : H) : (∫ ω, W h ω ∂μ) = 0 := by
  simpa only [Function.comp_apply, id_eq, integral_id_gaussianReal] using
    (hLaw h).integral_comp (f := id) measurable_id.aestronglyMeasurable

/-- The actual scalar covariance is the original signed isonormal inner product. -/
theorem covariance (h k : H) : cov[(W h : Ω → ℝ), (W k : Ω → ℝ); μ] = inner ℝ h k := by
  unfold ProbabilityTheory.covariance
  rw [mean W hLaw, mean W hLaw]
  rw [← W.inner_map_map h k, L2.inner_def]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun _ ↦ by simp [mul_comm])

variable (hJoint : IsGaussianProcess (fun h : H ↦ (W h : Ω → ℝ)) μ)
include hJoint

/-- Orthogonal deterministic vectors give independent actual scalar Gaussian integrals. -/
theorem independent {ι : Type*} (k : ι → H)
    (hk : ∀ i j, i ≠ j → inner ℝ (k i) (k j) = 0) :
    iIndepFun (fun i ↦ (W (k i) : Ω → ℝ)) μ := by
  have hG := hJoint.comp_right (fun p : (i : ι) × Unit ↦ k p.1)
  have hi := hG.iIndepFun_of_covariance_eq_zero
    (fun i _ ↦ (Lp.aestronglyMeasurable (W (k i))).aemeasurable)
    (fun i j hij _ _ ↦ (covariance W hLaw (k i) (k j)).trans (hk i j hij))
  simpa only [Function.comp_def] using
    hi.comp (fun _ f ↦ f ()) (fun _ ↦ measurable_pi_apply ())

omit hLaw hJoint in
/-- Scalar compensation agrees with the actual isonormal exponential after scaling. -/
theorem scaled_ae (a : ℝ) (h : H) :
    GaussianWickExponential.hilbert W (a • h) =ᵐ[μ]
      GaussianWickExponential.scalar (W h : Ω → ℝ) (‖h‖ ^ 2).toNNReal a := by
  unfold GaussianWickExponential.hilbert GaussianWickExponential.scalar
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul a (W h)] with ω hω
  rw [hω, Pi.smul_apply, smul_eq_mul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.coe_toNNReal _ (sq_nonneg _)]

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

omit hLaw hJoint in
/-- Exact factorization at every orthogonal finite decomposition of a deterministic vector. -/
theorem sum_ae (k : ι → H) (a : ι → ℝ)
    (hk : ∀ i j, i ≠ j → inner ℝ (k i) (k j) = 0) :
    GaussianWickExponential.hilbert W (∑ i, a i • k i) =ᵐ[μ]
      (fun ω ↦ ∏ i, GaussianWickExponential.scalar
        (W (k i) : Ω → ℝ) (‖k i‖ ^ 2).toNNReal (a i) ω) := by
  have hi : GaussianWickProduct.interaction (fun i ↦ a i • k i) = 0 := by
    unfold GaussianWickProduct.interaction
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    split_ifs with hij
    · rw [real_inner_smul_left, real_inner_smul_right, hk i j hij.ne, mul_zero, mul_zero]
    · rfl
  have hp := GaussianWickProduct.prod_ae W (fun i ↦ a i • k i)
  rw [hi, Real.exp_zero] at hp
  have hscaled := ae_all_iff.mpr (fun i ↦ scaled_ae W (a i) (k i))
  filter_upwards [hp, hscaled] with ω hp hs
  rw [one_mul] at hp
  rw [← hp]
  exact Finset.prod_congr rfl (fun i _ ↦ hs i)

/-- A selected squarefree linear test has its exact signed expectation under the tilt. -/
theorem integral_test (k : ι → H) (a : ι → ℝ) (b : ι → Bool)
    (hk : ∀ i j, i ≠ j → inner ℝ (k i) (k j) = 0) :
    (∫ ω, GaussianWickExponential.hilbert W (∑ i, a i • k i) ω *
      ∏ i, (if b i then W (k i) ω else 1) ∂μ) =
        ∏ i, (if b i then a i * ‖k i‖ ^ 2 else 1) := by
  let F (i : ι) (x : ℝ) : ℝ := (if b i then x else 1) *
    GaussianWickExponential.scalar id (‖k i‖ ^ 2).toNNReal (a i) x
  have he : (fun ω ↦ GaussianWickExponential.hilbert W (∑ i, a i • k i) ω *
      ∏ i, (if b i then W (k i) ω else 1)) =ᵐ[μ]
        (fun ω ↦ ∏ i, F i (W (k i) ω)) := by
    filter_upwards [sum_ae W k a hk] with ω hω
    rw [hω, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ ↦ mul_comm _ _)
  rw [integral_congr_ae he,
    (independent W hLaw hJoint k hk).integral_fun_prod_comp
      (fun i ↦ (Lp.aestronglyMeasurable (W (k i))).aemeasurable) (fun i ↦ by
        unfold F GaussianWickExponential.scalar
        split_ifs <;> fun_prop)]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hb : b i = true
  · simp only [F, hb, ↓reduceIte]
    simpa only [GaussianWickExponential.scalar, id_eq,
      Real.coe_toNNReal _ (sq_nonneg _)] using
        GaussianWickLinear.integral_mul_scalar (hLaw (k i)) (a i)
  · simp only [F, hb, Bool.false_eq_true, ↓reduceIte, one_mul]
    simpa only [GaussianWickExponential.scalar, id_eq] using
      GaussianWickExponential.integral_scalar (hLaw (k i)) (a i)

end PAM.IsonormalWickOrthogonal

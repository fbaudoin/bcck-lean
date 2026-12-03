module

public import BCCK.StandardBrownianContinuousLaw
public import BCCK.IsonormalData
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-! # Independent continuous Brownian directions of a single temporal realization -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section

namespace BCCK.SharedIsonormalBrownian

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

local notation "Q" => IsonormalConstruction.law ι
/-- The realized noise as exact given-isometry data, on the same completed sample space. -/
def data : IsonormalData.Data H (IsonormalConstruction.Sample ι) Q where
  W f := IsonormalConstruction.realization basis f
  measurable f := (Lp.stronglyMeasurable (IsonormalConstruction.realization basis f)).measurable
  gaussian := IsonormalConstruction.jointly_gaussian_realization basis
  centered := IsonormalConstruction.mean_realization basis
  pairing := IsonormalConstruction.covariance_realization basis
  add_ae := IsonormalConstruction.realization_add_ae basis
  smul_ae := IsonormalConstruction.realization_smul_ae basis

/-- The continuous coordinates use the exact all-test completed filtration of the given data. -/
theorem adapted (v : H) :
    Adapted (data basis).filtration (ContinuousHilbertNoise.version basis v) := by
  intro t
  change Measurable[TemporalNoise.filtration basis (t : ℝ)]
    (ContinuousHilbertNoise.version basis v t)
  exact ContinuousHilbertNoise.measurable_version_past basis v t

theorem covariance_version (v w : H) (s t : ℝ≥0) :
    cov[ContinuousHilbertNoise.version basis v s, ContinuousHilbertNoise.version basis w t; Q] =
      min (s : ℝ) t * inner ℝ v w := by
  have hv := ContinuousHilbertNoise.version_ae basis v s
  have hw := ContinuousHilbertNoise.version_ae basis w t
  rw [covariance_eq_sub (ContinuousHilbertNoise.gaussian_version basis v s).memLp_two
      (ContinuousHilbertNoise.gaussian_version basis w t).memLp_two,
    integral_congr_ae (hv.mul hw), integral_congr_ae hv, integral_congr_ae hw,
    ElementaryTemporalIntegral.mean_increment, ElementaryTemporalIntegral.mean_increment,
    mul_zero, sub_zero]
  change (∫ ω, IsonormalConstruction.realization basis
      (ElementaryTemporalIntegral.interval 0 s v) ω *
      IsonormalConstruction.realization basis
      (ElementaryTemporalIntegral.interval 0 t w) ω ∂Q) = _
  rw [IsonormalConstruction.covariance_realization,
    ContinuousHilbertNoise.inner_initial_intervals]

/-- Unit directions of the same noise are genuine standard Brownian motions. -/
theorem brownian (v : H) (hv : ‖v‖ = 1) :
    IsBrownianReal (ContinuousHilbertNoise.version basis v) Q := by
  have hG : IsGaussianProcess (ContinuousHilbertNoise.version basis v) Q :=
    ((IsonormalConstruction.jointly_gaussian_realization basis).comp_right
      (fun t ↦ ElementaryTemporalIntegral.interval 0 t v)).congr
        (fun t ↦ (ContinuousHilbertNoise.version_ae basis v t).symm)
  refine ⟨hG.isPreBrownianReal_of_covariance ?_ ?_,
    Filter.Eventually.of_forall (ContinuousHilbertNoise.continuous_version basis v)⟩
  · intro t
    rw [integral_congr_ae (ContinuousHilbertNoise.version_ae basis v t)]
    exact ElementaryTemporalIntegral.mean_increment basis 0 t v
  · intro s t hst
    rw [covariance_version, min_eq_left (show (s : ℝ) ≤ t from hst),
      real_inner_self_eq_norm_sq, hv]
    simp

/-- Whole Brownian coordinate functions in orthonormal directions are independent on
the original probability space. -/
theorem independent {J : Type*} (v : J → H) (hv : Orthonormal ℝ v) :
    iIndepFun (fun j ω t ↦ ContinuousHilbertNoise.version basis (v j) t ω) Q := by
  have hG : IsGaussianProcess
      (fun q : (j : J) × ℝ≥0 ↦ ContinuousHilbertNoise.version basis (v q.1) q.2) Q :=
    ((IsonormalConstruction.jointly_gaussian_realization basis).comp_right
      (fun q : (j : J) × ℝ≥0 ↦ ElementaryTemporalIntegral.interval 0 q.2 (v q.1))).congr
        (fun q ↦ (ContinuousHilbertNoise.version_ae basis (v q.1) q.2).symm)
  apply hG.iIndepFun_of_covariance_eq_zero
    (fun j t ↦ (ContinuousHilbertNoise.measurable_version basis (v j) t).aemeasurable)
  intro i j hij s t
  rw [covariance_version, hv.inner_eq_zero hij, mul_zero]

/-- The coordinate increments are the exact original temporal noise increments. -/
theorem increment_ae (v : H) (a b : ℝ≥0) (hab : a ≤ b) :
    (fun ω ↦ ContinuousHilbertNoise.version basis v b ω -
      ContinuousHilbertNoise.version basis v a ω) =ᵐ[Q]
        ElementaryTemporalIntegral.increment basis a b v :=
  ContinuousHilbertNoise.version_sub_ae basis a b hab v

theorem increment_indexed_ae (v : H) (a b : ℝ≥0) :
    (fun ω ↦ ContinuousHilbertNoise.version basis v b ω -
      ContinuousHilbertNoise.version basis v a ω) =ᵐ[Q]
        (fun ω ↦ (data basis).indexedNoise.W b v ω - (data basis).indexedNoise.W a v ω) := by
  exact (ContinuousHilbertNoise.version_ae basis v b).sub
    (ContinuousHilbertNoise.version_ae basis v a)

/-- Actual continuous increments are independent of the same completed past used
by predictable integration on the realized original noise. -/
theorem increment_independent_past (v : H) (a b : ℝ≥0) (hab : a ≤ b) :
    Indep ((data basis).filtration a)
      (MeasurableSpace.comap (fun ω ↦ ContinuousHilbertNoise.version basis v b ω -
        ContinuousHilbertNoise.version basis v a ω) inferInstance) Q := by
  apply indep_of_indep_of_le_right
    (PAM.IndependenceCompletion.indep_augment (TemporalNoise.independent_supportedSigma basis
      measurableSet_Iic measurableSet_Ioi (Iic_disjoint_Ioi le_rfl)))
  intro U hU
  rcases hU with ⟨S, hS, rfl⟩
  apply (PAM.IndependenceCompletion.measurableSet_augment_iff _ _).mpr
  refine ⟨_, ElementaryTemporalIntegral.measurable_increment_future basis a b v hS, ?_⟩
  filter_upwards [increment_ae basis v a b hab] with ω hω
  simpa only [mem_preimage] using congrArg (fun y : ℝ ↦ y ∈ S) hω

end BCCK.SharedIsonormalBrownian

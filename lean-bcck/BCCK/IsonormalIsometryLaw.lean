module
public import BCCK.IsonormalData
public import PAM.GaussianProcessLaw

/-! # Law invariance of the given original isonormal field under a temporal isometry -/
@[expose] public section
open MeasureTheory ProbabilityTheory
noncomputable section
namespace BCCK.IsonormalIsometryLaw
variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Ω] {P : Measure Ω} (D : IsonormalData.Data H Ω P)

/-- The original centered covariance is its literal temporal Hilbert pairing. -/
theorem covariance (f g : TemporalNoise.Space H) :
    cov[D.W f, D.W g; P] = inner ℝ f g := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  rw [covariance_eq_sub (D.memLp f) (D.memLp g), D.centered, D.centered,
    mul_zero, sub_zero]
  exact D.pairing f g

/-- A temporal linear isometry preserves every finite joint law of the ORIGINAL W. -/
theorem finite {I : Type*} (e : TemporalNoise.Space H →ₗᵢ[ℝ] TemporalNoise.Space H)
    (f : I → TemporalNoise.Space H) (S : Finset I) :
    IdentDistrib (fun ω (i : S) ↦ D.W (e (f i)) ω)
      (fun ω (i : S) ↦ D.W (f i) ω) P P := by
  apply PAM.GaussianProcessLaw.finite
    (fun i ↦ D.W (e (f i))) (fun i ↦ D.W (f i))
    (D.gaussian.comp_right (fun i ↦ e (f i))) (D.gaussian.comp_right f)
    (fun i ↦ D.centered (e (f i))) (fun i ↦ D.centered (f i))
  intro i j
  rw [covariance D, covariance D, e.inner_map_map]

/-- Every original product-coordinate law is unchanged, with arbitrary index type.
Neither surjectivity, basis countability, nor a replacement probability space is needed. -/
theorem joint {I : Type*} (e : TemporalNoise.Space H →ₗᵢ[ℝ] TemporalNoise.Space H)
    (f : I → TemporalNoise.Space H) :
    IdentDistrib (fun ω i ↦ D.W (e (f i)) ω) (fun ω i ↦ D.W (f i) ω) P P := by
  apply PAM.GaussianProcessLaw.joint
    (fun i ↦ D.W (e (f i))) (fun i ↦ D.W (f i))
    (D.gaussian.comp_right (fun i ↦ e (f i))) (D.gaussian.comp_right f)
    (fun i ↦ D.centered (e (f i))) (fun i ↦ D.centered (f i))
    (fun i j ↦ by rw [covariance D, covariance D, e.inner_map_map])
    (fun i ↦ D.measurable (e (f i))) (fun i ↦ D.measurable (f i))

/-- The literal coordinate maps of the same original W have equal pushforward laws. -/
theorem map_eq (e : TemporalNoise.Space H →ₗᵢ[ℝ] TemporalNoise.Space H) :
    P.map (fun ω f ↦ D.W (e f) ω) = P.map (fun ω f ↦ D.W f ω) :=
  (joint D e id).map_eq

end BCCK.IsonormalIsometryLaw

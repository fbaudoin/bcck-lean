module

public import BCCK.ContinuousPredictableIntegral
public import BCCK.PredictableIntegralMean
public import PAM.JointlyMeasurableVersion

/-! # Actual continuous integral laws on one common event

The selected continuous versions retain the original integral's linearity,
centering and cross-time Hilbert pairing. Countably many dense time tests and
continuity give common-event linearity; arbitrary original representatives are
not asserted equal at all times on one event.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section

namespace BCCK.ContinuousIntegralLaws
open ContinuousPredictableIntegral PredictableLocalization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

/-- The actual selected continuous integral starts at zero almost surely. -/
theorem initial_zero (f : PredictableSigma.Space basis) :
    process basis f 0 =ᵐ[IsonormalConstruction.law ι] 0 := by
  have he := process_ae basis f 0
  rw [PredictableMartingale.value_zero] at he
  exact he.trans (Lp.coeFn_zero ℝ 2 (IsonormalConstruction.law ι))

/-- Continuous versions respect addition at all times on one full-measure event. -/
theorem add (f g : PredictableSigma.Space basis) :
    ∀ᵐ ω ∂IsonormalConstruction.law ι, ∀ t,
      process basis (f + g) t ω = process basis f t ω + process basis g t ω := by
  apply PAM.JointlyMeasurableVersion.ae_all_eq_of_continuous
    (process basis (f + g)) (fun t ω ↦ process basis f t ω + process basis g t ω)
    (continuous_process basis (f + g))
    (fun ω ↦ (continuous_process basis f ω).add (continuous_process basis g ω))
  intro t
  have he : PredictableMartingale.value basis (f + g) t =
      PredictableMartingale.value basis f t + PredictableMartingale.value basis g t := by
    simp only [PredictableMartingale.value, map_add]
  have hp := process_ae basis (f + g) t
  rw [he] at hp
  exact hp.trans ((Lp.coeFn_add _ _).trans
    (((process_ae basis f t).add (process_ae basis g t)).symm))

/-- Continuous versions respect real scaling at all times on one full-measure event. -/
theorem smul (c : ℝ) (f : PredictableSigma.Space basis) :
    ∀ᵐ ω ∂IsonormalConstruction.law ι, ∀ t,
      process basis (c • f) t ω = c • process basis f t ω := by
  apply PAM.JointlyMeasurableVersion.ae_all_eq_of_continuous
    (process basis (c • f)) (fun t ω ↦ c • process basis f t ω)
    (continuous_process basis (c • f))
    (fun ω ↦ (continuous_process basis f ω).const_smul c)
  intro t
  have he : PredictableMartingale.value basis (c • f) t =
      c • PredictableMartingale.value basis f t := by
    simp only [PredictableMartingale.value, map_smul]
  have hp := process_ae basis (c • f) t
  rw [he] at hp
  exact hp.trans ((Lp.coeFn_smul c _).trans ((process_ae basis f t).const_smul c).symm)

/-- Every actual continuous time section is centered under the original Gaussian law. -/
theorem mean (f : PredictableSigma.Space basis) (t : ℝ≥0) :
    (∫ ω, process basis f t ω ∂IsonormalConstruction.law ι) = 0 :=
  (integral_congr_ae (process_ae basis f t)).trans
    (PredictableIntegralMean.mean_integral basis (before basis t f))

/-- The exact cross-time pairing is the original Hilbert pairing of restricted integrands. -/
theorem product (f g : PredictableSigma.Space basis) (s t : ℝ≥0) :
    (∫ ω, process basis f s ω * process basis g t ω ∂IsonormalConstruction.law ι) =
      inner ℝ (before basis s f) (before basis t g) := by
  calc
    _ = ∫ ω, PredictableMartingale.value basis f s ω *
        PredictableMartingale.value basis g t ω ∂IsonormalConstruction.law ι :=
      integral_congr_ae ((process_ae basis f s).mul (process_ae basis g t))
    _ = inner ℝ (PredictableMartingale.value basis f s)
        (PredictableMartingale.value basis g t) :=
      (PAM.L2Pairing.inner_eq_integral_mul _ _).symm
    _ = _ := (PredictableIntegral.integral basis).inner_map_map _ _

end BCCK.ContinuousIntegralLaws

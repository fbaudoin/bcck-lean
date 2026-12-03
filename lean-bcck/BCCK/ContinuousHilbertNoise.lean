module
public import BCCK.PredictableRowIntegral
public import PAM.ContinuousNoise
public import BCCK.CompletedPastMeasurability
/-! # Actual continuous temporal noise in Hilbert directions

The generic dyadic Gaussian construction is instantiated on the spatial Hilbert
space itself. Every coordinate is the original isonormal noise on `(0,t]v`;
no spatial evaluation or additional Gaussian process is assumed.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace BCCK.ContinuousHilbertNoise
open ElementaryTemporalIntegral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

/-- Exact overlap covariance of two original initial interval tests. -/
theorem inner_initial_intervals (s t : ℝ≥0) (v w : H) :
    inner ℝ (interval 0 s v) (interval 0 t w) = min (s : ℝ) t * inner ℝ v w := by
  rw [interval, interval, L2.inner_indicatorConstLp_indicatorConstLp
    (𝕜 := ℝ) measurableSet_Ioc measurableSet_Ioc
    (timeMeasure_Ioc_ne_top 0 s) (timeMeasure_Ioc_ne_top 0 t)]
  rw [Ioc_inter_Ioc]
  simp only [sup_idem, smul_eq_mul]
  change (TemporalNoise.timeMeasure (Ioc ((0 : ℝ≥0) : ℝ) (min s t : ℝ≥0))).toReal *
    inner ℝ v w = (min s t : ℝ≥0) * inner ℝ v w
  rw [timeMeasure_Ioc]
  simp only [NNReal.coe_zero, sub_zero,
    ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (min s t : ℝ≥0))]

/-- Concrete generic Gaussian coordinates indexed by actual Hilbert test vectors. -/
def indexedNoise : PAM.IntrinsicSimpleIntegral.Noise
    (IsonormalConstruction.Sample ι) H (IsonormalConstruction.law ι) where
  W t v := increment basis 0 t v
  covariance := inner ℝ
  measurable t v := (Lp.stronglyMeasurable (increment basis 0 t v)).measurable
  gaussian := (IsonormalConstruction.jointly_gaussian_realization basis).comp_right
    (fun p : ℝ≥0 × H ↦ interval 0 p.1 p.2)
  centered t v := mean_increment basis 0 t v
  moment s t v w := by
    exact (IsonormalConstruction.covariance_realization basis (interval 0 s v)
      (interval 0 t w)).trans (inner_initial_intervals s t v w)

/-- Continuous direction version, constructed by dyadic limits and null-set repair. -/
def version (v : H) : ℝ≥0 → IsonormalConstruction.Sample ι → ℝ :=
  PAM.ContinuousNoise.version (indexedNoise basis) v

/-- Every repaired sample path is continuous on the whole positive-time axis. -/
theorem continuous_version (v : H) (ω : IsonormalConstruction.Sample ι) :
    Continuous (fun t ↦ version basis v t ω) :=
  PAM.ContinuousNoise.continuous_version_path (indexedNoise basis) v ω

/-- Every actual fixed-time section is measurable in the original sample space. -/
theorem measurable_version (v : H) (t : ℝ≥0) : Measurable (version basis v t) :=
  PAM.ContinuousNoise.measurable_version (indexedNoise basis) v t

/-- Actual fixed-time agreement with the original constructed isonormal increment. -/
theorem version_ae (v : H) (t : ℝ≥0) :
    version basis v t =ᵐ[IsonormalConstruction.law ι] increment basis 0 t v :=
  PAM.ContinuousNoise.version_ae_eq (indexedNoise basis) v t

/-- Joint measurability follows from actual continuous paths and measurable time sections. -/
theorem measurable_uncurry_version (v : H) :
    Measurable (Function.uncurry (version basis v)) :=
  measurable_uncurry_of_continuous_of_measurable
    (continuous_version basis v) (measurable_version basis v)

/-- A continuous increment agrees with the actual original noise on the same interval. -/
theorem version_sub_ae (a b : ℝ≥0) (hab : a ≤ b) (v : H) :
    (fun ω ↦ version basis v b ω - version basis v a ω) =ᵐ[IsonormalConstruction.law ι]
      increment basis a b v := by
  have hsplit := IsonormalConstruction.realization_add_ae basis (interval 0 a v) (interval a b v)
  rw [← PredictableRowIntegral.interval_split 0 a b (by positivity) hab v] at hsplit
  filter_upwards [version_ae basis v b, version_ae basis v a, hsplit] with ω hb ha hs
  change increment basis 0 b v ω = increment basis 0 a v ω + increment basis a b v ω at hs
  rw [hb, ha, hs]
  ring

/-- Null augmentation preserves actual adaptation of the continuous direction version. -/
theorem measurable_version_past (v : H) (t : ℝ≥0) :
    Measurable[TemporalNoise.filtration basis (t : ℝ)] (version basis v t) :=
  CompletedPastMeasurability.measurable_of_ae_eq basis (t : ℝ)
    (TemporalIntegralSums.measurable_increment_past basis 0 t t le_rfl v)
    (version_ae basis v t)

/-- Fixed-time Gaussian laws are retained by the actual continuous modification. -/
theorem gaussian_version (v : H) (t : ℝ≥0) :
    HasGaussianLaw (version basis v t) (IsonormalConstruction.law ι) :=
  (IsonormalConstruction.gaussian_realization basis (interval 0 t v)).congr
    (version_ae basis v t).symm

end BCCK.ContinuousHilbertNoise

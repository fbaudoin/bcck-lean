module

public import PAM.ElementaryTensorDensity
public import PAM.PredictableRectangles
public import PAM.PredictableLpDensity

/-!
# Identification of the elementary completion with predictable spatial L²

The ambient realization retains the existing covariance-null completed domain
and its original physical weights.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal Topology

noncomputable section

namespace PAM.FullPredictableIntegral

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The existing completed spatial realization, included in ambient product L². -/
def ambientCompleted : IntrinsicSimpleIntegral.Completed N →ₗᵢ[ℝ]
    Lp (SpatialCovarianceHilbert.Hilbert (SpatialCovarianceHilbert.ofGraphNoise G N)) 2
      (HilbertStepEnergy.timeMeasure.prod μ) :=
  (lpMeas _ ℝ (SpatialNoiseFiltration.completedNatural N.W N.measurable μ).predictable
    2 (HilbertStepEnergy.timeMeasure.prod μ)).subtypeₗᵢ.comp
      (ElementaryPredictableLp.completed G N)

/-- Its actual linear range in ambient L², before identifying the full target. -/
def image := LinearMap.range (ambientCompleted G N).toLinearMap

/-- Completeness makes the actual ambient range closed. -/
theorem isClosed_image : IsClosed (Set.range (ambientCompleted G N)) :=
  (ambientCompleted G N).isometry.isUniformInducing.isComplete_range.isClosed

/-- Every bounded left-past rectangle indicator is in the actual completed image. -/
theorem rectangle_mem_image (a b : ℝ≥0) (hab : a ≤ b) (A : Set Ω)
    (hA : MeasurableSet[
      SpatialNoiseFiltration.completedNatural N.W N.measurable μ a] A)
    (hs : MeasurableSet (Set.Ioc a b ×ˢ A))
    (hμs : (HilbertStepEnergy.timeMeasure.prod μ) (Set.Ioc a b ×ˢ A) ≠ ∞)
    (v : SpatialCovarianceHilbert.Hilbert (SpatialCovarianceHilbert.ofGraphNoise G N)) :
    indicatorConstLp 2 hs hμs v ∈ image G N := by
  obtain ⟨h, hh⟩ := ElementaryTensorDensity.exists_completed_rectangle G N a b hab A hA v
  refine ⟨h, ?_⟩
  apply Lp.ext
  exact hh.trans indicatorConstLp_coeFn.symm

/-- Initial-slice indicators vanish in actual product L² and hence belong to the image. -/
theorem initial_mem_image (A : Set Ω) (hs : MeasurableSet ({0} ×ˢ A))
    (hμs : (HilbertStepEnergy.timeMeasure.prod μ) ({0} ×ˢ A) ≠ ∞)
    (v : SpatialCovarianceHilbert.Hilbert (SpatialCovarianceHilbert.ofGraphNoise G N)) :
    indicatorConstLp 2 hs hμs v ∈ image G N := by
  have := N.gaussian.isProbabilityMeasure
  have hz : indicatorConstLp 2 hs hμs v = 0 := by
    apply norm_eq_zero.mp
    rw [norm_indicatorConstLp (by norm_num) (by norm_num), Measure.real,
      HilbertStepLp.initial_slice_null]
    simp
  rw [hz]
  exact (image G N).zero_mem

/-- Both generator families, including time zero, are in the actual completed image. -/
theorem generator_mem_image {s : Set (ℝ≥0 × Ω)}
    (hs : s ∈ PredictableRectangles.rectangles
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ))
    (hsm : MeasurableSet s) (hμs : (HilbertStepEnergy.timeMeasure.prod μ) s ≠ ∞)
    (v : SpatialCovarianceHilbert.Hilbert (SpatialCovarianceHilbert.ofGraphNoise G N)) :
    indicatorConstLp 2 hsm hμs v ∈ image G N := by
  rcases hs with ⟨a, b, A, hab, hA, rfl⟩ | ⟨A, _, rfl⟩
  · exact rectangle_mem_image G N a b hab A hA hsm hμs v
  · exact initial_mem_image G N A hsm hμs v

/-- Surjectivity of the existing completed elementary realization onto the full
predictable spatial L² target, proved through actual generator approximation. -/
theorem completed_surjective :
    Function.Surjective (ElementaryPredictableLp.completed G N) := by
  have := N.gaussian.isProbabilityMeasure
  intro f
  have hf := PredictableLpDensity.mem_of_aestronglyMeasurable
    (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) (image G N)
    (isClosed_image G N)
    (fun _ hs hsm hμs v ↦ generator_mem_image G N hs hsm hμs v) f.val
    (lpMeas.aestronglyMeasurable f)
  obtain ⟨h, hh⟩ := hf
  exact ⟨h, Subtype.ext hh⟩

/-- The actual ambient image is exactly the full a.e. strongly predictable subspace. -/
theorem image_eq : image G N =
    lpMeas (SpatialCovarianceHilbert.Hilbert (SpatialCovarianceHilbert.ofGraphNoise G N))
      ℝ (SpatialNoiseFiltration.completedNatural N.W N.measurable μ).predictable
      2 (HilbertStepEnergy.timeMeasure.prod μ) := by
  ext f
  constructor
  · rintro ⟨h, rfl⟩
    exact (ElementaryPredictableLp.completed G N h).property
  · intro hf
    obtain ⟨h, hh⟩ := completed_surjective G N ⟨f, hf⟩
    exact ⟨h, congrArg Subtype.val hh⟩

/-- Actual elementary predictable fields are dense in the full predictable L² target. -/
theorem denseRange_rawMap : DenseRange (ElementaryPredictableLp.rawMap G N) := by
  intro f
  rw [← ElementaryPredictableLp.range_completed]
  exact completed_surjective G N f

/-- Identification of the original covariance-null completion with all predictable
spatial product-L² classes; no replacement domain or extra separability is used. -/
def equiv : IntrinsicSimpleIntegral.Completed N ≃ₗᵢ[ℝ] ElementaryPredictableLp.Target G N :=
  LinearIsometryEquiv.ofSurjective (ElementaryPredictableLp.completed G N)
    (completed_surjective G N)

/-- The equivalence's forward map is precisely the previously constructed realization. -/
theorem equiv_apply (h : IntrinsicSimpleIntegral.Completed N) :
    equiv G N h = ElementaryPredictableLp.completed G N h := rfl

/-- The inverse identification returns every original completed integrand. -/
theorem equiv_symm_completed (h : IntrinsicSimpleIntegral.Completed N) :
    (equiv G N).symm (ElementaryPredictableLp.completed G N h) = h :=
  (equiv G N).symm_apply_apply h

/-- Every full predictable L² class is realized by its inverse completed element. -/
theorem completed_equiv_symm (f : ElementaryPredictableLp.Target G N) :
    ElementaryPredictableLp.completed G N ((equiv G N).symm f) = f :=
  (equiv G N).apply_symm_apply f

/-- The original completed stochastic integral transported to the full predictable
L² space. This is a global L² random variable, not yet a time-indexed integral process. -/
def integral : ElementaryPredictableLp.Target G N →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  (IntrinsicSimpleIntegral.completedIntegral N).comp (equiv G N).symm.toLinearIsometry

/-- Transport agrees with the pre-existing integral on every completed integrand. -/
theorem integral_completed (h : IntrinsicSimpleIntegral.Completed N) :
    integral G N (ElementaryPredictableLp.completed G N h) =
      IntrinsicSimpleIntegral.completedIntegral N h := by
  change IntrinsicSimpleIntegral.completedIntegral N
    ((equiv G N).symm (ElementaryPredictableLp.completed G N h)) = _
  rw [equiv_symm_completed]

/-- Every elementary increment sum retains exactly its original stochastic integral. -/
theorem integral_rawMap (r : IntrinsicSimpleIntegral.Raw N) :
    integral G N (ElementaryPredictableLp.rawMap G N r) =
      IntrinsicSimpleIntegral.integralMap N r := by
  rw [← ElementaryPredictableLp.completed_nullClass, integral_completed,
    IntrinsicSimpleIntegral.completedIntegral_nullClass]

/-- The full predictable stochastic integral is linear isometric. -/
theorem norm_integral (f : ElementaryPredictableLp.Target G N) :
    ‖integral G N f‖ = ‖f‖ := (integral G N).norm_map f

/-- Exact product-form Itô isometry for every predictable spatial L² class. -/
theorem ito_isometry (f : ElementaryPredictableLp.Target G N) :
    ‖integral G N f‖ ^ 2 = ∫ p : ℝ≥0 × Ω, ‖f.val p‖ ^ 2
      ∂(HilbertStepEnergy.timeMeasure.prod μ) := by
  rw [norm_integral]
  change ‖f.val‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

/-- The same full-target isometry as an iterated time/expectation integral,
with product integrability established before Fubini. -/
theorem ito_isometry_time (f : ElementaryPredictableLp.Target G N) :
    ‖integral G N f‖ ^ 2 =
      ∫ t, (∫ ω, ‖f.val (t, ω)‖ ^ 2 ∂μ) ∂HilbertStepEnergy.timeMeasure := by
  have := N.gaussian.isProbabilityMeasure
  rw [ito_isometry]
  exact integral_prod _ ((Lp.memLp f.val).integrable_norm_pow (by norm_num : 2 ≠ 0))

/-- Centering extends to every full predictable L² integrand via the existing integral. -/
theorem integral_mean_zero (f : ElementaryPredictableLp.Target G N) :
    (∫ ω, integral G N f ω ∂μ) = 0 :=
  IntrinsicSimpleIntegral.completedIntegral_mean_zero N ((equiv G N).symm f)

/-- Every full predictable class has constructed finite elementary approximations
converging in spatial L², whose original integrals converge in stochastic L². -/
theorem exists_raw_approximation (f : ElementaryPredictableLp.Target G N) :
    ∃ r : ℕ → IntrinsicSimpleIntegral.Raw N,
      Filter.Tendsto (fun n ↦ ElementaryPredictableLp.rawMap G N (r n)) Filter.atTop (𝓝 f) ∧
      Filter.Tendsto (fun n ↦ IntrinsicSimpleIntegral.integralMap N (r n))
        Filter.atTop (𝓝 (integral G N f)) := by
  obtain ⟨r, hr, hi⟩ := ElementaryPredictableLp.exists_raw_approximation G N
    ((equiv G N).symm f)
  refine ⟨r, ?_, hi⟩
  rwa [completed_equiv_symm] at hr

end PAM.FullPredictableIntegral

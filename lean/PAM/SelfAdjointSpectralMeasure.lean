module

public import PAM.SelfAdjointExponentialBounds
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Actual scalar spectral measures for bounded self-adjoint Hilbert operators

The measure is constructed from the positive continuous-functional-calculus
functional by Riesz representation. Every vector, including zero, is allowed.
No supplied spectral-measure premise, graph evaluation, covariance bound or
inverse-power operator-domain assertion is used.
-/

@[expose] public section
open MeasureTheory Set
open scoped CompactlySupported ENNReal
noncomputable section

namespace PAM.SelfAdjointSpectralMeasure

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local instance : ContinuousFunctionalCalculus ℝ (H →L[ℂ] H) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus (A := H →L[ℂ] H)

local instance : NormedAlgebra ℝ (H →L[ℂ] H) :=
  { ContinuousLinearMap.toNormedSpace, ContinuousLinearMap.algebra with }

local instance : StarModule ℝ (H →L[ℂ] H) where
  star_smul r T := by
    change star ((r : ℂ) • T) = (r : ℂ) • star T
    rw [star_smul, Complex.star_def, Complex.conj_ofReal]

local instance spectrumCompact (A : H →L[ℂ] H) : CompactSpace (spectrum ℝ A) :=
  isCompact_iff_compactSpace.mp (ContinuousFunctionalCalculus.isCompact_spectrum A)

/-- The actual positive real functional whose representing measure is the spectral measure. -/
def functional (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (u : H) :
    C_c(spectrum ℝ A, ℝ) →ₚ[ℝ] ℝ where
  toFun f := (inner ℂ u (cfcHom hA f.toContinuousMap u)).re
  map_add' f g := by
    change (inner ℂ u (cfcHom hA (f.toContinuousMap + g.toContinuousMap) u)).re = _
    rw [map_add, add_apply, inner_add_right, Complex.add_re]
  map_smul' c f := by
    change (inner ℂ u ((cfcHom hA) (c • f.toContinuousMap) u)).re = _
    rw [map_smul, smul_apply]
    change (inner ℂ u ((c : ℂ) • cfcHom hA f.toContinuousMap u)).re = _
    rw [inner_smul_right]
    simp
  monotone' f g hfg :=
    SelfAdjointExponentialBounds.inner_le_of_le
      (cfcHom_mono hA (show f.toContinuousMap ≤ g.toContinuousMap from hfg)) u

/-- The actual scalar spectral measure on the compact real spectrum. -/
def spectrumMeasure (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (u : H) :
    Measure (spectrum ℝ A) := RealRMK.rieszMeasure (functional A hA u)

instance spectrumMeasure_finite (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (u : H) :
    IsFiniteMeasure (spectrumMeasure A hA u) := by
  unfold spectrumMeasure
  infer_instance

instance spectrumMeasure_regular (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (u : H) :
    (spectrumMeasure A hA u).Regular := by
  unfold spectrumMeasure
  infer_instance

/-- Exact continuous moments on the spectrum, for the actual functional calculus. -/
theorem integral_continuous (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (u : H)
    (f : C(spectrum ℝ A, ℝ)) :
    (∫ x, f x ∂spectrumMeasure A hA u) = (inner ℂ u (cfcHom hA f u)).re :=
  RealRMK.integral_rieszMeasure (functional A hA u)
    ⟨f, HasCompactSupport.of_compactSpace f⟩

/-- The spectral measure has precisely the vector's squared Hilbert mass. -/
theorem spectrumMeasure_real_univ (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (u : H) :
    (spectrumMeasure A hA u).real univ = ‖u‖ ^ 2 := by
  have h := integral_continuous A hA u 1
  calc
    _ = (inner ℂ u u).re := by
      simpa only [ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one,
        map_one, one_apply_eq_self] using h
    _ = _ := inner_self_eq_norm_sq (𝕜 := ℂ) u

/-- The total mass equality before any finite-real conversion. -/
theorem spectrumMeasure_univ (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (u : H) :
    spectrumMeasure A hA u univ = ENNReal.ofReal (‖u‖ ^ 2) := by
  rw [← spectrumMeasure_real_univ A hA u]
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

/-- The actual spectral measure viewed as a finite measure on the real line. -/
def measure (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (u : H) : Measure ℝ :=
  Measure.map (fun x : spectrum ℝ A ↦ (x : ℝ)) (spectrumMeasure A hA u)

instance measure_finite (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (u : H) :
    IsFiniteMeasure (measure A hA u) := by
  unfold measure
  infer_instance

/-- The real spectral measure charges no point outside the actual spectrum. -/
theorem measure_compl_spectrum (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (u : H) :
    measure A hA u (spectrum ℝ A)ᶜ = 0 := by
  rw [measure, Measure.map_apply measurable_subtype_coe (spectrum.isClosed A).measurableSet.compl]
  simp

/-- Its literal topological support is contained in the actual compact spectrum. -/
theorem support_subset_spectrum (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (u : H) :
    (measure A hA u).support ⊆ spectrum ℝ A := by
  apply Measure.support_subset_of_isClosed (spectrum.isClosed A)
  rw [mem_ae_iff]
  exact measure_compl_spectrum A hA u

/-- The support itself is compact, including when the vector and measure are zero. -/
theorem isCompact_support (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (u : H) :
    IsCompact (measure A hA u).support :=
  (spectrum.isCompact A).of_isClosed_subset Measure.isClosed_support
    (support_subset_spectrum A hA u)

theorem measure_univ (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (u : H) :
    measure A hA u univ = ENNReal.ofReal (‖u‖ ^ 2) := by
  rw [measure, Measure.map_apply measurable_subtype_coe MeasurableSet.univ]
  exact spectrumMeasure_univ A hA u

theorem measure_real_univ (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (u : H) :
    (measure A hA u).real univ = ‖u‖ ^ 2 := by
  rw [measureReal_def, measure_univ, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- Exact real-line continuous moments, preserving the original operator and vector. -/
theorem integral_continuous_real (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (u : H)
    (f : C(ℝ, ℝ)) :
    (∫ x, f x ∂measure A hA u) = (inner ℂ u (cfc f A u)).re := by
  rw [measure, integral_map measurable_subtype_coe.aemeasurable f.continuous.aestronglyMeasurable]
  rw [cfc_apply f A hA f.continuous.continuousOn]
  exact integral_continuous A hA u (f.restrict (spectrum ℝ A))

/-- Continuous real functions are genuinely integrable against the spectral measure. -/
theorem integrable_continuous_real (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (u : H)
    (f : C(ℝ, ℝ)) : Integrable f (measure A hA u) := by
  rw [measure, integrable_map_measure f.continuous.aestronglyMeasurable
    measurable_subtype_coe.aemeasurable]
  exact (f.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The spectral first moment is the actual real quadratic form. -/
theorem integral_id (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (u : H) :
    (∫ x, x ∂measure A hA u) = (inner ℂ u (A u)).re := by
  have h := integral_continuous_real A hA u (ContinuousMap.id ℝ)
  change (∫ x, x ∂measure A hA u) = (inner ℂ u (cfc (fun x : ℝ ↦ x) A u)).re at h
  rw [cfc_id' ℝ A hA] at h
  exact h

/-- Exact exponential moments at every real time for the actual bounded-operator exponential. -/
theorem integral_exp (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (u : H) (t : ℝ) :
    (∫ x, Real.exp (t * x) ∂measure A hA u) =
      (inner ℂ u (NormedSpace.exp (t • A) u)).re := by
  have htA : IsSelfAdjoint (t • A) := by
    change IsSelfAdjoint ((t : ℂ) • A)
    exact IsSelfAdjoint.smul (R := ℂ) (A := H →L[ℂ] H)
      (show IsSelfAdjoint (t : ℂ) by simp [isSelfAdjoint_iff]) hA
  have h := integral_continuous_real A hA u ⟨fun x ↦ Real.exp (t * x), by fun_prop⟩
  have he : cfc (fun x : ℝ ↦ Real.exp (t * x)) A = NormedSpace.exp (t • A) := by
    rw [cfc_comp_const_mul t Real.exp A Real.continuous_exp.continuousOn hA,
      CFC.real_exp_eq_normedSpace_exp htA]
  simpa only [ContinuousMap.coe_mk, he] using h

/-- The scalar exponential moments are genuinely integrable at every real time. -/
theorem integrable_exp (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (u : H) (t : ℝ) :
    Integrable (fun x ↦ Real.exp (t * x)) (measure A hA u) :=
  integrable_continuous_real A hA u ⟨fun x ↦ Real.exp (t * x), by fun_prop⟩

/-- The full complex operator pairing equals the same actual spectral integral. -/
theorem integral_exp_complex (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (u : H) (t : ℝ) :
    (∫ x, (Real.exp (t * x) : ℂ) ∂measure A hA u) =
      inner ℂ u (NormedSpace.exp (t • A) u) := by
  have htA : IsSelfAdjoint (t • A) := by
    change IsSelfAdjoint ((t : ℂ) • A)
    exact IsSelfAdjoint.smul (R := ℂ) (A := H →L[ℂ] H)
      (show IsSelfAdjoint (t : ℂ) by simp [isSelfAdjoint_iff]) hA
  have hs := htA.exp.isSymmetric
  have hc := hs.conj_inner_sym u u
  rw [hs u u] at hc
  have hi := congrArg Complex.im hc
  simp only [Complex.conj_im] at hi
  change -(inner ℂ u (NormedSpace.exp (t • A) u)).im =
    (inner ℂ u (NormedSpace.exp (t • A) u)).im at hi
  rw [integral_complex_ofReal]
  apply Complex.ext
  · exact integral_exp A hA u t
  · simp only [Complex.ofReal_im]
    linarith

theorem isProbabilityMeasure_of_norm_one (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (u : H) (hu : ‖u‖ = 1) : IsProbabilityMeasure (measure A hA u) := by
  constructor
  rw [measure_univ, hu]
  norm_num

end PAM.SelfAdjointSpectralMeasure

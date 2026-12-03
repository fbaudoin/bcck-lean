module

public import PAM.ElementarySpatialField
public import PAM.PredictableHilbertLp
public import PAM.IsometricCompletionTransport

/-!
# Realization of the elementary integral completion in predictable spatial L²

The same intrinsic covariance-null quotient is embedded in a.e. strongly
predictable product L². Its completed image is closed and exactly the closure
of the actual finite elementary fields. Full predictable density is not asserted.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace PAM.ElementaryPredictableLp

noncomputable section

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The a.e. strongly predictable spatial L² target on the completed natural filtration. -/
abbrev Target := PredictableHilbertLp.Space
  (SpatialCovarianceHilbert.Hilbert (SpatialCovarianceHilbert.ofGraphNoise G N))
  (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) μ

/-- The actual finite spatial field as a product L² class. -/
def rawLp : IntrinsicSimpleIntegral.Raw N →ₗ[ℝ]
    Lp (SpatialCovarianceHilbert.Hilbert (SpatialCovarianceHilbert.ofGraphNoise G N)) 2
      (HilbertStepEnergy.timeMeasure.prod μ) where
  toFun r := (ElementarySpatialField.memLp_fieldMap G N r).toLp
    (fun p ↦ ElementarySpatialField.fieldMap G N r p.1 p.2)
  map_add' r s := by
    rw [← MemLp.toLp_add (ElementarySpatialField.memLp_fieldMap G N r)
      (ElementarySpatialField.memLp_fieldMap G N s)]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall (fun p ↦
      congrFun (congrFun ((ElementarySpatialField.fieldMap G N).map_add r s) p.1) p.2)
  map_smul' c r := by
    simp only [RingHom.id_apply]
    rw [← MemLp.toLp_const_smul c (ElementarySpatialField.memLp_fieldMap G N r)]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall (fun p ↦
      congrFun (congrFun ((ElementarySpatialField.fieldMap G N).map_smul c r) p.1) p.2)

/-- Product-a.e. agreement with the actual finite Hilbert field. -/
theorem rawLp_ae_eq (r : IntrinsicSimpleIntegral.Raw N) :
    rawLp G N r =ᵐ[HilbertStepEnergy.timeMeasure.prod μ]
      (fun p ↦ ElementarySpatialField.fieldMap G N r p.1 p.2) :=
  (ElementarySpatialField.memLp_fieldMap G N r).coeFn_toLp

/-- The elementary L² class admits the proved strongly predictable field itself. -/
def rawMap : IntrinsicSimpleIntegral.Raw N →ₗ[ℝ] Target G N :=
  (rawLp G N).codRestrict _ (fun r ↦
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      ((ElementarySpatialField.stronglyPredictable_fieldMap G N r).aestronglyMeasurable.congr
        (rawLp_ae_eq G N r).symm))

/-- Exact norm identity with the pre-existing elementary stochastic integral. -/
theorem norm_rawMap (r : IntrinsicSimpleIntegral.Raw N) :
    ‖rawMap G N r‖ = ‖IntrinsicSimpleIntegral.integralMap N r‖ := by
  have hs : ‖rawLp G N r‖ ^ 2 = ‖IntrinsicSimpleIntegral.integralMap N r‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp_rw [real_inner_self_eq_norm_sq]
    calc
      _ = ∫ p : ℝ≥0 × Ω, ‖ElementarySpatialField.fieldMap G N r p.1 p.2‖ ^ 2
          ∂(HilbertStepEnergy.timeMeasure.prod μ) :=
        integral_congr_ae ((rawLp_ae_eq G N r).fun_comp (fun v ↦ ‖v‖ ^ 2))
      _ = _ := by rw [ElementarySpatialField.integral_norm_fieldMap_sq,
        ElementarySpatialField.norm_integralMap_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

/-- Exact-field equality is respected before covariance-null separation. -/
theorem ker_processMap_le_ker_rawMap :
    (IntrinsicSimpleIntegral.processMap N).ker ≤ (rawMap G N).ker := by
  intro r hr
  rw [LinearMap.mem_ker]
  apply norm_eq_zero.mp
  rw [norm_rawMap]
  have hz := IntrinsicSimpleIntegral.ker_processMap_le_ker_integralMap N hr
  rw [LinearMap.mem_ker] at hz
  rw [hz, norm_zero]

/-- Linear spatial L² realization on actual elementary fields, before taking
covariance-null classes. It descends through the original field quotient. -/
def fieldMap : IntrinsicSimpleIntegral.FieldSpace N →ₗ[ℝ] Target G N :=
  (IntrinsicSimpleIntegral.processMap N).ker.liftQ (rawMap G N)
    (ker_processMap_le_ker_rawMap G N)

/-- Agreement with the raw finite physical field. -/
theorem fieldMap_fieldClass (r : IntrinsicSimpleIntegral.Raw N) :
    fieldMap G N (IntrinsicSimpleIntegral.fieldClass N r) = rawMap G N r := rfl

/-- The two realizations induce exactly the same seminorm on actual fields. -/
theorem norm_fieldMap (f : IntrinsicSimpleIntegral.FieldSpace N) :
    ‖fieldMap G N f‖ = ‖IntrinsicSimpleIntegral.intrinsicIntegral N f‖ := by
  obtain ⟨r, rfl⟩ := (IntrinsicSimpleIntegral.processMap N).ker.mkQ_surjective f
  exact norm_rawMap G N r

/-- Realization of the existing completed domain in predictable spatial L². -/
def completed : IntrinsicSimpleIntegral.Completed N →ₗᵢ[ℝ] Target G N :=
  IsometricCompletionTransport.completed (IntrinsicSimpleIntegral.intrinsicIntegral N)
    (fieldMap G N) (norm_fieldMap G N)

/-- The completed spatial realization agrees with each actual finite field. -/
theorem completed_nullClass (r : IntrinsicSimpleIntegral.Raw N) :
    completed G N (IntrinsicSimpleIntegral.nullClass N r : IntrinsicSimpleIntegral.Completed N) =
      rawMap G N r :=
  IsometricCompletionTransport.completed_mk _ _ _ _

/-- Two finite presentations are covariance-null equivalent precisely when
their actual Hilbert fields agree product almost everywhere. -/
theorem nullClass_eq_iff (r s : IntrinsicSimpleIntegral.Raw N) :
    IntrinsicSimpleIntegral.nullClass N r = IntrinsicSimpleIntegral.nullClass N s ↔
      rawMap G N r = rawMap G N s :=
  IsometricCompletionTransport.mk_eq_mk_iff _ _ (norm_fieldMap G N) _ _

/-- The null relation is exactly product-a.e. equality of actual HΛ-valued
finite fields, including spatial covariance-null directions. -/
theorem nullClass_eq_iff_ae (r s : IntrinsicSimpleIntegral.Raw N) :
    IntrinsicSimpleIntegral.nullClass N r = IntrinsicSimpleIntegral.nullClass N s ↔
      (fun p : ℝ≥0 × Ω ↦ ElementarySpatialField.fieldMap G N r p.1 p.2)
        =ᵐ[HilbertStepEnergy.timeMeasure.prod μ]
      (fun p : ℝ≥0 × Ω ↦ ElementarySpatialField.fieldMap G N s p.1 p.2) := by
  rw [nullClass_eq_iff]
  constructor
  · intro h
    have heq : rawLp G N r = rawLp G N s := congrArg Subtype.val h
    exact (rawLp_ae_eq G N r).symm.trans (heq ▸ rawLp_ae_eq G N s)
  · intro h
    apply Subtype.ext
    exact Lp.ext ((rawLp_ae_eq G N r).trans (h.trans (rawLp_ae_eq G N s).symm))

/-- Exact norm preservation for every completed elementary integrand. -/
theorem norm_completed (h : IntrinsicSimpleIntegral.Completed N) :
    ‖completed G N h‖ = ‖h‖ := (completed G N).norm_map h

/-- The completed Itô norm is exactly the spatial product-L² energy of its
realized class. The chosen Lp representative is only used under the integral. -/
theorem ito_isometry_completed (h : IntrinsicSimpleIntegral.Completed N) :
    ‖IntrinsicSimpleIntegral.completedIntegral N h‖ ^ 2 =
      ∫ p : ℝ≥0 × Ω, ‖(completed G N h).val p‖ ^ 2
        ∂(HilbertStepEnergy.timeMeasure.prod μ) := by
  calc
    _ = ‖(completed G N h).val‖ ^ 2 := by
      change _ = ‖completed G N h‖ ^ 2
      rw [norm_completed, IntrinsicSimpleIntegral.norm_completedIntegral]
    _ = _ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp_rw [real_inner_self_eq_norm_sq]

/-- Genuine Fubini gives the completed isometry the manuscript's time-integral
form, for the HΛ-valued Lp representative. -/
theorem ito_isometry_completed_time (h : IntrinsicSimpleIntegral.Completed N) :
    ‖IntrinsicSimpleIntegral.completedIntegral N h‖ ^ 2 =
      ∫ t, (∫ ω, ‖(completed G N h).val (t, ω)‖ ^ 2 ∂μ)
        ∂HilbertStepEnergy.timeMeasure := by
  have := N.gaussian.isProbabilityMeasure
  rw [ito_isometry_completed]
  exact integral_prod _ ((Lp.memLp (completed G N h).val).integrable_norm_pow
    (by norm_num : 2 ≠ 0))

/-- The completed realization has closed image in the full predictable L² target. -/
theorem isClosed_range : IsClosed (Set.range (completed G N)) :=
  IsometricCompletionTransport.isClosed_range _ _ _

/-- Its image is exactly the closure of actual elementary predictable fields. -/
theorem range_completed : Set.range (completed G N) = closure (Set.range (rawMap G N)) := by
  rw [completed, IsometricCompletionTransport.range_completed]
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨f, rfl⟩
    obtain ⟨r, rfl⟩ := (IntrinsicSimpleIntegral.processMap N).ker.mkQ_surjective f
    exact ⟨r, rfl⟩
  · rintro _ ⟨r, rfl⟩
    exact ⟨IntrinsicSimpleIntegral.fieldClass N r, rfl⟩

/-- An actual linear isometric equivalence onto the closed elementary image. -/
def equivRange : IntrinsicSimpleIntegral.Completed N ≃ₗᵢ[ℝ]
    LinearMap.range (completed G N).toLinearMap := (completed G N).equivRange

/-- Every abstract completed element now has a strongly predictable HΛ-valued
representative, up to product-a.e. equality. No physical vertex field is chosen. -/
theorem exists_representative (h : IntrinsicSimpleIntegral.Completed N) :
    ∃ u : ℝ≥0 → Ω → SpatialCovarianceHilbert.Hilbert
        (SpatialCovarianceHilbert.ofGraphNoise G N),
      IsStronglyPredictable (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) u ∧
      Function.uncurry u =ᵐ[HilbertStepEnergy.timeMeasure.prod μ]
        (completed G N h).val :=
  PredictableHilbertLp.exists_representative _ μ (completed G N h)

/-- Constructed finite approximations converge both in predictable spatial L²
and in stochastic real L² to their respective completed realizations. -/
theorem exists_raw_approximation (h : IntrinsicSimpleIntegral.Completed N) :
    ∃ r : ℕ → IntrinsicSimpleIntegral.Raw N,
      Filter.Tendsto (fun k ↦ rawMap G N (r k)) Filter.atTop (𝓝 (completed G N h)) ∧
      Filter.Tendsto (fun k ↦ IntrinsicSimpleIntegral.integralMap N (r k))
        Filter.atTop (𝓝 (IntrinsicSimpleIntegral.completedIntegral N h)) := by
  obtain ⟨r, hr, hi⟩ := IntrinsicSimpleIntegral.exists_raw_approximation N h
  refine ⟨r, ?_, hi⟩
  simpa only [Function.comp_def, completed_nullClass] using (completed G N).continuous.continuousAt.tendsto.comp hr

end

end PAM.ElementaryPredictableLp

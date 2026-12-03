module

public import BCCK.MultipleWienerIntegral
public import BCCK.HilbertTensorTransport
public import BCCK.GivenHilbertWienerFirst
public import BCCK.GivenPredictableIntegral
public import BCCK.HilbertLpTransport
public import PAM.OrderedWienerCausalCompatibility

/-! # Original Hilbert chronological kernels and actual Itô creation

The closed span of original chronological interval tensors is realized onto,
with its inherited tensor norm. The actual last-slot predictable integrand
is transported pointwise to H, on the same given noise and probability space.
No Malliavin divergence or physical heat-kernel tensor identification is asserted.
-/

@[expose] public section
open MeasureTheory UniformSpace Set
open scoped Topology NNReal
noncomputable section
namespace BCCK.GivenChronologicalCreation
open PAM.OrderedWienerTensor
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "G" => HilbertNoisePresentation.unitMass (H := H)
local notation "N" => D.indexedNoise
local notation "T" => TemporalNoise.Space H
local notation "SE" => HilbertNoisePresentation.equivalence basis
local notation "TE" => GivenHilbertWienerFirst.temporalEquivalence D basis
local notation "ν" => PAM.HilbertStepEnergy.timeMeasure.prod P

/-- Literal original H-valued chronological interval tensor. -/
def rectangle (n : ℕ) (r : PAM.OrderedWienerCompletion.Rectangle H) : HilbertPower T n :=
  pureHilbert T (fun i ↦ ElementaryTemporalIntegral.interval (r.left i) (r.right i) (r.site i))

/-- Original finite chronological tensors, including every covariance-null cancellation. -/
def raw (n : ℕ) : (PAM.OrderedWienerCompletion.Rectangle H →₀ ℝ) →ₗ[ℝ] HilbertPower T n :=
  Finsupp.linearCombination ℝ (rectangle n)

/-- Actual isometry into the original full temporal tensor space. -/
def tensor (n : ℕ) : PAM.OrderedWienerCompletion.Domain G N n →ₗᵢ[ℝ] HilbertPower T n :=
  (HilbertTensorTransport.completedMap (TE).toLinearIsometry n).comp
    (PAM.OrderedWienerCompletion.tensor G N n)

omit [P.IsComplete] in
/-- Genuine slotwise transport retains each original chronological interval tensor. -/
theorem rectangle_eq (n : ℕ) (r : PAM.OrderedWienerCompletion.Rectangle H) :
    HilbertTensorTransport.completedMap (TE).toLinearIsometry n
      (PAM.OrderedWienerCompletion.rectangleTensor G N n r) = rectangle n r := by
  unfold PAM.OrderedWienerCompletion.rectangleTensor PAM.OrderedWienerFixedGrid.rectangle
  rw [HilbertTensorTransport.completedMap_pure]
  simp only [LinearIsometryEquiv.coe_toLinearIsometry,
    GivenHilbertWienerFirst.temporalEquivalence_cutoff, rectangle]

omit [P.IsComplete] in
/-- Completed transport agrees on every actual finite original tensor sum. -/
theorem tensor_mk (n : ℕ) (c : PAM.OrderedWienerCompletion.Rectangle H →₀ ℝ) :
    tensor D basis n ((SeparationQuotient.mk c : PAM.OrderedWienerCompletion.NullQuotient G N n) :
      PAM.OrderedWienerCompletion.Domain G N n) = raw n c := by
  change HilbertTensorTransport.completedMap (TE).toLinearIsometry n
    (PAM.SimpleIntegralCompletion.integral (PAM.OrderedWienerCompletion.rawTensor G N n) _) = _
  erw [PAM.SimpleIntegralCompletion.integral_mk]
  change HilbertTensorTransport.completedMap (TE).toLinearIsometry n
    (PAM.OrderedWienerCompletion.rawTensor G N n c) = raw n c
  classical
  simp only [PAM.OrderedWienerCompletion.rawTensor, raw, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum, map_smul, rectangle_eq]

omit [P.IsComplete] in
/-- Onto the actual closed span of original chronological interval tensors. -/
theorem range_tensor (n : ℕ) :
    Set.range (tensor D basis n) = closure (Set.range (raw (H := H) n)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨h, rfl⟩
    refine Completion.induction_on h
      (isClosed_closure.preimage (tensor D basis n).continuous) ?_
    intro q
    obtain ⟨c, rfl⟩ := SeparationQuotient.surjective_mk q
    erw [tensor_mk]
    exact subset_closure ⟨c, rfl⟩
  · apply closure_minimal
    · rintro _ ⟨c, rfl⟩
      exact ⟨_, tensor_mk D basis n c⟩
    · exact (tensor D basis n).isometry.isUniformInducing.isComplete_range.isClosed

/-- The original chronological Hilbert subspace, with inherited full tensor norm. -/
abbrev Kernel (n : ℕ) := LinearMap.range (tensor D basis n).toLinearMap

/-- Completeness of the original chronological subspace follows from its genuine onto isometry. -/
instance completeSpace_kernel (n : ℕ) : CompleteSpace (Kernel D basis n) :=
  (tensor D basis n).isometry.isUniformInducing.isComplete_range.completeSpace_coe

/-- The actual original chronological completion, onto the original tensor subspace. -/
def kernelEquivalence (n : ℕ) :
    PAM.OrderedWienerCompletion.Domain G N n ≃ₗᵢ[ℝ] Kernel D basis n :=
  (tensor D basis n).equivRange

/-- Original predictable H-valued classes on the unchanged original product measure. -/
abbrev Target := lpMeas H ℝ D.filtration.predictable 2 ν

/-- Original pointwise coefficient map, preserving the exact all-test predictable sigma algebra. -/
def predictableMap : PAM.ElementaryPredictableLp.Target G N →ₗᵢ[ℝ] Target D where
  toFun u := ⟨HilbertLpTransport.equivalence ν SE u.val, by
    have hm := mem_lpMeas_iff_aestronglyMeasurable.mp
      (HilbertLpTransport.measurableMap _ ν SE u).property
    change AEStronglyMeasurable[
      (PAM.SpatialNoiseFiltration.completedNatural D.indexedNoise.W D.indexedNoise.measurable P).predictable]
        (HilbertLpTransport.equivalence ν SE u.val) ν at hm
    rw [← IsonormalFiltration.filtration_eq D basis] at hm
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr hm⟩
  map_add' u v := Subtype.ext ((HilbertLpTransport.equivalence ν SE).map_add u.val v.val)
  map_smul' c u := Subtype.ext ((HilbertLpTransport.equivalence ν SE).map_smul c u.val)
  norm_map' u := (HilbertLpTransport.equivalence ν SE).norm_map u.val

/-- Genuine onto pointwise transport of all original predictable coefficient classes. -/
def predictableEquivalence : PAM.ElementaryPredictableLp.Target G N ≃ₗᵢ[ℝ] Target D :=
  LinearIsometryEquiv.ofSurjective (predictableMap D basis) (fun u ↦ by
    let v := HilbertLpTransport.measurableMap D.filtration.predictable ν (SE).symm u
    have hm := mem_lpMeas_iff_aestronglyMeasurable.mp v.property
    change AEStronglyMeasurable[D.filtration.predictable]
      (HilbertLpTransport.equivalence ν (SE).symm u.val) ν at hm
    rw [IsonormalFiltration.filtration_eq D basis] at hm
    refine ⟨⟨v.val, mem_lpMeas_iff_aestronglyMeasurable.mpr hm⟩, Subtype.ext ?_⟩
    change PAM.TensorCompletion.mapLp ν (SE).toLinearIsometry
      (PAM.TensorCompletion.mapLp ν (SE).symm.toLinearIsometry u.val) = u.val
    simpa only [LinearIsometryEquiv.symm_symm] using HilbertLpTransport.inverse ν (SE).symm u.val)

/-- Literal original H-valued representative of transported coefficients. -/
theorem predictableEquivalence_ae (u : PAM.ElementaryPredictableLp.Target G N) :
    (predictableEquivalence D basis u).val =ᵐ[ν] (fun q ↦ SE (u.val q)) := by
  exact HilbertLpTransport.equivalence_ae ν SE u.val

/-- The already constructed actual predictable integral expressed on original H classes. -/
def integral : Target D →ₗᵢ[ℝ] Lp ℝ 2 P :=
  (PAM.FullPredictableIntegral.integral G N).comp
    (predictableEquivalence D basis).symm.toLinearIsometry

/-- Actual chronological integral on the inherited original tensor norm. -/
def orderedIntegral (n : ℕ) : Kernel D basis n →ₗᵢ[ℝ] Lp ℝ 2 P :=
  (PAM.OrderedWienerCompletion.integral G N n).comp
    (kernelEquivalence D basis n).symm.toLinearIsometry

/-- Constructed predictable last-slot realization on every original chronological kernel. -/
def lift (n : ℕ) : Kernel D basis (n + 1) →ₗᵢ[ℝ] Target D :=
  (predictableEquivalence D basis).toLinearIsometry.comp
    ((PAM.OrderedWienerCreation.lift G N n).comp
      (kernelEquivalence D basis (n + 1)).symm.toLinearIsometry)

/-- The genuine last-slot integral is exactly the original ordered integral on the full completion. -/
theorem integral_lift (n : ℕ) (h : Kernel D basis (n + 1)) :
    integral D basis (lift D basis n h) = orderedIntegral D basis (n + 1) h := by
  change PAM.FullPredictableIntegral.integral G N
    ((predictableEquivalence D basis).symm ((predictableEquivalence D basis)
      (PAM.OrderedWienerCreation.lift G N n ((kernelEquivalence D basis (n + 1)).symm h)))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact PAM.OrderedWienerCreation.integral_lift G N n _

/-- Exact inherited deterministic tensor energy, without a hidden factorial change. -/
theorem norm_lift (n : ℕ) (h : Kernel D basis (n + 1)) :
    ‖lift D basis n h‖ = ‖h.val‖ := (lift D basis n).norm_map h

/-- The transported last row is literally the original spatial realization of the generic last row. -/
theorem lift_ae (n : ℕ) (h : Kernel D basis (n + 1)) :
    (lift D basis n h).val =ᵐ[ν]
      (fun q ↦ SE ((PAM.OrderedWienerCreation.lift G N n
        ((kernelEquivalence D basis (n + 1)).symm h)).val q)) :=
  predictableEquivalence_ae D basis _

/-- Literal finite chronological rectangles as vectors in the original closed subspace. -/
def kernelRectangle (n : ℕ) (r : PAM.OrderedWienerCompletion.Rectangle H) : Kernel D basis n :=
  kernelEquivalence D basis n (PAM.OrderedWienerRows.prefixKernel G N n r)

omit [P.IsComplete] in
/-- Each embedded finite rectangle is precisely its original temporal interval tensor. -/
theorem kernelRectangle_val (n : ℕ) (r : PAM.OrderedWienerCompletion.Rectangle H) :
    (kernelRectangle D basis n r).val = rectangle n r := by
  change HilbertTensorTransport.completedMap (TE).toLinearIsometry n
    (PAM.OrderedWienerCompletion.tensor G N n (PAM.OrderedWienerRows.prefixKernel G N n r)) = _
  rw [PAM.OrderedWienerRows.tensor_prefix, rectangle_eq]

/-- Exact original predictable row of every finite chronological rectangle. -/
theorem lift_kernelRectangle (n : ℕ) (r : PAM.OrderedWienerCompletion.Rectangle H) :
    lift D basis n (kernelRectangle D basis (n + 1) r) =
      predictableEquivalence D basis (PAM.OrderedWienerCreation.step G N n r) := by
  change predictableEquivalence D basis (PAM.OrderedWienerCreation.lift G N n
    ((kernelEquivalence D basis (n + 1)).symm
      (kernelEquivalence D basis (n + 1) (PAM.OrderedWienerRows.prefixKernel G N (n + 1) r)))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  congr 1
  unfold PAM.OrderedWienerRows.prefixKernel
  erw [PAM.OrderedWienerCreation.lift_mk]
  simp only [PAM.OrderedWienerCreation.raw, Finsupp.linearCombination_single, one_smul]

/-- Its actual representative is the earlier increment word times the original H vector. -/
theorem lift_kernelRectangle_ae (n : ℕ) (r : PAM.OrderedWienerCompletion.Rectangle H) :
    (lift D basis n (kernelRectangle D basis (n + 1) r)).val =ᵐ[ν]
      (fun q ↦ (Ioc (r.left n) (r.right n)).indicator
        (fun _ ↦ PAM.OrderedWienerRectangles.word N r.left r.right r.site n q.2 • r.site n) q.1) := by
  rw [lift_kernelRectangle]
  filter_upwards [predictableEquivalence_ae D basis (PAM.OrderedWienerCreation.step G N n r),
    PAM.OrderedWienerCreation.step_ae_eq G N n r] with q hq hr
  rw [hq, hr]
  by_cases ht : q.1 ∈ Ioc (r.left n) (r.right n)
  · simp only [Set.indicator_of_mem ht]
    erw [(SE).map_smul]
    congr 1
    exact HilbertWienerFirst.realization_vector basis (r.site n)
  · simp only [Set.indicator_of_notMem ht]
    exact (SE).map_zero

/-- The original strongly predictable field determines its actual original L² class. -/
def fieldClass (ψ : ℝ≥0 × Ω → H) (hψ : StronglyMeasurable[D.filtration.predictable] ψ)
    (hLp : MemLp ψ 2 ν) : Target D :=
  ⟨hLp.toLp ψ, mem_lpMeas_iff_aestronglyMeasurable.mpr
    (hψ.aestronglyMeasurable.congr hLp.coeFn_toLp.symm)⟩

/-- Pointwise transport agrees with the previously constructed given-noise predictable integrand. -/
theorem predictableEquivalence_integrand (ψ : ℝ≥0 × Ω → H)
    (hψ : StronglyMeasurable[D.filtration.predictable] ψ) (hLp : MemLp ψ 2 ν) :
    predictableEquivalence D basis (GivenPredictableIntegral.integrand D basis ψ hψ hLp) =
      fieldClass D ψ hψ hLp := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [predictableEquivalence_ae D basis
      (GivenPredictableIntegral.integrand D basis ψ hψ hLp),
    GivenPredictableIntegral.rawClass_ae D basis ψ hLp, hLp.coeFn_toLp] with q hq hr hf
  calc
    _ = SE (GivenPredictableIntegral.rawClass D basis ψ hLp q) := hq
    _ = SE ((SE).symm (ψ q)) := congrArg SE hr
    _ = ψ q := (SE).apply_symm_apply (ψ q)
    _ = hLp.toLp ψ q := hf.symm

/-- Actual last-slot integration uses the same previously constructed original predictable integral. -/
theorem integral_fieldClass (ψ : ℝ≥0 × Ω → H)
    (hψ : StronglyMeasurable[D.filtration.predictable] ψ) (hLp : MemLp ψ 2 ν) :
    integral D basis (fieldClass D ψ hψ hLp) = PAM.FullPredictableIntegral.integral G N
      (GivenPredictableIntegral.integrand D basis ψ hψ hLp) := by
  rw [← predictableEquivalence_integrand D basis ψ hψ hLp]
  exact congrArg (PAM.FullPredictableIntegral.integral G N)
    ((predictableEquivalence D basis).symm_apply_apply _)

omit [P.IsComplete] in
set_option maxHeartbeats 1600000 in
/-- The exact original 1/n! average agrees with independently completed ordered symmetrization. -/
theorem tensor_average (n : ℕ) (h : PAM.OrderedWienerCompletion.Domain G N n) :
    HilbertTensorTransport.completedMap (TE).toLinearIsometry n
      (PAM.OrderedWienerIntegral.tensor G N n h) = average T n (tensor D basis n h) := by
  refine Completion.induction_on h
    (isClosed_eq ((HilbertTensorTransport.completedMap (TE).toLinearIsometry n).continuous.comp
      (PAM.OrderedWienerIntegral.tensor G N n).continuous)
      ((average T n).continuous.comp (tensor D basis n).continuous)) ?_
  intro q
  obtain ⟨c, rfl⟩ := SeparationQuotient.surjective_mk q
  erw [PAM.OrderedWienerIntegral.tensor_mk, tensor_mk]
  classical
  unfold PAM.OrderedWienerIntegral.rawSym raw
  erw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  simp only [Finsupp.sum, map_sum, map_smul, PAM.OrderedWienerIntegral.rectangle,
    HilbertTensorTransport.completedMap_sym, rectangle, average_pureHilbert,
    LinearIsometryEquiv.coe_toLinearIsometry,
    GivenHilbertWienerFirst.temporalEquivalence_cutoff]

/-- The original full multiple integral of a chronological kernel is exactly its ordered integral. -/
theorem multiple_integral (n : ℕ) (hn : 0 < n) (h : Kernel D basis n) :
    MultipleWienerIntegral.integral D basis n h.val = orderedIntegral D basis n h := by
  let k := (kernelEquivalence D basis n).symm h
  have ht : tensor D basis n k = h.val := congrArg Subtype.val
    ((kernelEquivalence D basis n).apply_symm_apply h)
  have he : HilbertWienerTransport.kernelEquivalence D basis n
      (HilbertSymmetrization.projection T n h.val) =
        PAM.OrderedWienerIntegral.symmetricTensor G N n k := by
    apply Subtype.ext
    change HilbertTensorTransport.completedMap (TE).symm.toLinearIsometry n
      (average T n h.val) = PAM.OrderedWienerIntegral.tensor G N n k
    rw [← ht, ← tensor_average D basis n k]
    exact HilbertTensorTransport.completedMap_inverse TE n _
  change PAM.OrderedWienerFull.integral G N n
    (HilbertWienerTransport.kernelEquivalence D basis n
      (HilbertSymmetrization.projection T n h.val)) = _
  rw [he, PAM.OrderedWienerFull.integral_symmetricTensor G N n hn]
  rfl

/-- Every chronological tensor has its unchanged exact original second moment. -/
theorem multiple_energy (n : ℕ) (hn : 0 < n) (h : Kernel D basis n) :
    (∫ ω, MultipleWienerIntegral.integral D basis n h.val ω ^ 2 ∂P) = ‖h.val‖ ^ 2 := by
  rw [MultipleWienerIntegral.variance_eq_norm_sq, multiple_integral D basis n hn,
    (orderedIntegral D basis n).norm_map]
  rfl

/-- Original I_(n+1) is the actual Itô integral of its constructed last-slot row. -/
theorem integral_lift_multiple (n : ℕ) (h : Kernel D basis (n + 1)) :
    integral D basis (lift D basis n h) = MultipleWienerIntegral.integral D basis (n + 1) h.val :=
  (integral_lift D basis n h).trans (multiple_integral D basis (n + 1) (Nat.succ_pos n) h).symm

end BCCK.GivenChronologicalCreation

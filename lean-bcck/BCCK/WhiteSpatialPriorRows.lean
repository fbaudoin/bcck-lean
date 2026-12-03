module
public import BCCK.WhiteHeatChronologicalRows
public import BCCK.HilbertFieldRealization
public import BCCK.HilbertIntegrandFubini
/-! # Genuine spatial sections and randomization of original white row values

Actual tensor commutation and scalar-vector L² surjectivity give spatial
sections in the ORIGINAL prior chronological Hilbert space. Finite pure
factor formulas and completion prove both the physical J-factor diagram and
the earlier-integral randomization diagram for EVERY completed value.
No target naturality, point vector, or separability premise is supplied.
-/

@[expose] public section
open MeasureTheory UniformSpace Set
open scoped ENNReal NNReal TensorProduct
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteSpatialPriorRows
section Generic
variable {X K : Type*} [MeasurableSpace X] (μ : Measure X)
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Original completed spatial/prior tensors are genuinely onto prior-valued spatial L². -/
def sections : Completion (Lp ℝ 2 μ ⊗[ℝ] K) ≃ₗᵢ[ℝ] Lp K 2 μ :=
  (GivenChronologicalRows.completionEquivalence
    (TensorProduct.commIsometry ℝ (Lp ℝ 2 μ) K)).trans (PAM.ScalarTensorLp.equivalence μ)

/-- Both literal factors are retained on each original pure pair. -/
theorem sections_tmul (v : Lp ℝ 2 μ) (k : K) :
    sections μ ((v ⊗ₜ[ℝ] k : Lp ℝ 2 μ ⊗[ℝ] K) : Completion (Lp ℝ 2 μ ⊗[ℝ] K)) =
      PAM.ScalarTensorLp.row μ k v := by
  change PAM.ScalarTensorLp.realize μ (GivenChronologicalRows.completionEquivalence
    (TensorProduct.commIsometry ℝ (Lp ℝ 2 μ) K) _) = _
  rw [GivenChronologicalRows.completionEquivalence_coe]
  exact PAM.ScalarTensorLp.realize_tmul μ k v

variable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (J : K →ₗᵢ[ℝ] Lp ℝ 2 ν)

omit [CompleteSpace K] in
/-- Pointwise lifting retains the actual scalar-times-Hilbert row. -/
theorem nested_row (v : Lp ℝ 2 μ) (k : K) :
    HilbertFieldRealization.nested μ ν J (PAM.ScalarTensorLp.row μ k v) =
      PAM.ScalarTensorLp.row μ (J k) v := by
  apply Lp.ext
  filter_upwards [HilbertFieldRealization.nestedLinear_ae μ ν J (PAM.ScalarTensorLp.row μ k v),
    PAM.ScalarTensorLp.row_ae_eq μ k v, PAM.ScalarTensorLp.row_ae_eq μ (J k) v]
      with y hm hs ht
  exact hm.trans ((congrArg J hs).trans ((J.map_smul (v y) k).trans ht.symm))

variable [SigmaFinite μ] [SigmaFinite ν]

/-- The actual product reader retains every original pure pair. -/
theorem product_tmul (v : Lp ℝ 2 μ) (k : K) :
    HilbertFieldRealization.product μ ν J
      (sections μ ((v ⊗ₜ[ℝ] k : Lp ℝ 2 μ ⊗[ℝ] K) :
        Completion (Lp ℝ 2 μ ⊗[ℝ] K))) =
      PAM.L2Fubini.row μ ν (J k) v := by
  rw [sections_tmul]
  change NestedL2Embedding.embedding μ ν
    (HilbertFieldRealization.nested μ ν J (PAM.ScalarTensorLp.row μ k v)) = _
  rw [nested_row, ← ProductL2Tensor.uncurry_eq_embedding]
  exact PAM.L2Fubini.uncurry_row μ ν (J k) v

/-- Actual full completed J-factor realization commutes with genuine spatial sections. -/
theorem product_diagram (w : Completion (Lp ℝ 2 μ ⊗[ℝ] K)) :
    ProductL2Tensor.equivalence μ ν
      (PAM.CompletedTensorMap.map LinearIsometry.id J w) =
      HilbertFieldRealization.product μ ν J (sections μ w) := by
  refine Completion.induction_on w
    (isClosed_eq ((ProductL2Tensor.equivalence μ ν).continuous.comp
      (PAM.CompletedTensorMap.map LinearIsometry.id J).continuous)
      ((HilbertFieldRealization.product μ ν J).continuous.comp (sections μ).continuous)) ?_
  intro a
  induction a using TensorProduct.inductionOn with
  | tmul v k =>
    rw [PAM.CompletedTensorMap.map_tmul]
    exact (ProductL2Tensor.equivalence_tmul μ ν v (J k)).trans (product_tmul μ ν J v k).symm
  | add a b ha hb =>
    simpa only [Completion.coe_add, map_add] using congrArg₂ (· + ·) ha hb
omit [CompleteSpace K] in
/-- Actual earlier-integral randomization retains each original pure pair. -/
theorem coefficient_tmul (v : Lp ℝ 2 μ) (k : K) :
    HilbertIntegrandFubini.equivalence (H := ℝ) μ ν
      (PAM.ScalarTensorLp.realize ν (PAM.CompletedTensorMap.map LinearIsometry.id J
        ((v ⊗ₜ[ℝ] k : Lp ℝ 2 μ ⊗[ℝ] K) : Completion (Lp ℝ 2 μ ⊗[ℝ] K)))) =
      PAM.L2Fubini.row μ ν (J k) v := by
  rw [PAM.CompletedTensorMap.map_tmul, PAM.ScalarTensorLp.realize_tmul]
  simp only [LinearIsometry.id_apply]
  apply Lp.ext
  filter_upwards [HilbertIntegrandFubini.equivalence_row_ae (H := ℝ) μ ν v (J k),
    PAM.L2Fubini.row_ae_eq μ ν (J k) v] with q hq hr
  rw [hq, hr]
  exact mul_comm _ _

/-- The entire completed randomization commutes with original spatial/prior sections. -/
theorem coefficient_diagram (w : Completion (Lp ℝ 2 μ ⊗[ℝ] K)) :
    HilbertIntegrandFubini.equivalence (H := ℝ) μ ν
      (PAM.ScalarTensorLp.realize ν (PAM.CompletedTensorMap.map LinearIsometry.id J w)) =
      HilbertFieldRealization.product μ ν J (sections μ w) := by
  refine Completion.induction_on w
    (isClosed_eq ((HilbertIntegrandFubini.equivalence (H := ℝ) μ ν).continuous.comp
      ((PAM.ScalarTensorLp.realize ν).continuous.comp
        (PAM.CompletedTensorMap.map LinearIsometry.id J).continuous))
      ((HilbertFieldRealization.product μ ν J).continuous.comp (sections μ).continuous)) ?_
  intro a
  induction a using TensorProduct.inductionOn with
  | tmul v k => exact (coefficient_tmul μ ν J v k).trans (product_tmul μ ν J v k).symm
  | add a b ha hb =>
    simpa only [Completion.coe_add, map_add] using congrArg₂ (· + ·) ha hb
/-- Actual scalar product representatives recover the genuine original prior vector a.e. -/
theorem factor_sections (w : Completion (Lp ℝ 2 μ ⊗[ℝ] K)) :
    ∀ᵐ y ∂μ,
      (fun z ↦ ProductL2Tensor.equivalence μ ν
        (PAM.CompletedTensorMap.map LinearIsometry.id J w) (y, z)) =ᵐ[ν]
        (J (sections μ w y) : Y → ℝ) := by
  have hs := NestedL2Sections.hilbert_sections μ ν J (sections μ w)
  have he := product_diagram μ ν J w
  filter_upwards [hs] with y hs
  exact Filter.EventuallyEq.trans (Filter.Eventually.of_forall (fun z ↦
    congrArg (fun f : Lp ℝ 2 (μ.prod ν) ↦ f (y, z)) he)) hs

/-- Actual randomized spatial sections are the earlier integral of the original prior section. -/
theorem coefficient_sections (w : Completion (Lp ℝ 2 μ ⊗[ℝ] K)) :
    ∀ᵐ y ∂μ,
      (fun z ↦ HilbertIntegrandFubini.equivalence (H := ℝ) μ ν
        (PAM.ScalarTensorLp.realize ν (PAM.CompletedTensorMap.map LinearIsometry.id J w))
          (y, z)) =ᵐ[ν]
        (J (sections μ w y) : Y → ℝ) := by
  have hs := NestedL2Sections.hilbert_sections μ ν J (sections μ w)
  have he := coefficient_diagram μ ν J w
  filter_upwards [hs] with y hs
  exact Filter.EventuallyEq.trans (Filter.Eventually.of_forall (fun z ↦
    congrArg (fun f : Lp ℝ 2 (μ.prod ν) ↦ f (y, z)) he)) hs
end Generic

section White
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [Q.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω Q) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space (Lp ℝ 2 μ)))

/-- Actual spatial/prior sections of the original given-noise chronological value. -/
abbrev spatialSections (n : ℕ) := sections (K := GivenChronologicalCreation.Kernel D basis n) μ

/-- Physical sections retain the genuine original prior chronological scalar realization. -/
abbrev physical_sections (n : ℕ) (w : GivenChronologicalRows.Value D basis n) :=
  factor_sections μ (WhiteHeatChainMeasure.tuple μ n)
    (WhiteChronologicalRows.prior μ D basis n) w

/-- Randomized sections retain the original prior ordered integral on the SAME law. -/
abbrev randomized_sections (n : ℕ) (w : GivenChronologicalRows.Value D basis n) :=
  letI : IsProbabilityMeasure Q := D.gaussian.isProbabilityMeasure
  coefficient_sections μ Q (GivenChronologicalCreation.orderedIntegral D basis n) w

/-- The exact named original coefficient agrees with actual spatial/prior randomization. -/
abbrev actual_coefficient_diagram (n : ℕ) (w : GivenChronologicalRows.Value D basis n) :=
  letI : IsProbabilityMeasure Q := D.gaussian.isProbabilityMeasure
  show HilbertIntegrandFubini.equivalence (H := ℝ) μ Q
      (GivenChronologicalRows.coefficient D basis n w) =
      HilbertFieldRealization.product μ Q (GivenChronologicalCreation.orderedIntegral D basis n)
        (sections μ w) from
    coefficient_diagram μ Q (GivenChronologicalCreation.orderedIntegral D basis n) w

end White
end BCCK.WhiteSpatialPriorRows

module
public import BCCK.IsometricSpatialPriorRows
public import BCCK.WhiteSpatialPriorRows
/-!
# Spatial realization and randomization

For an isometric spatial map into the original L² space and an isometric
random coefficient map, the two full tensor realizations agree. The spatial
map need not be onto. The specialization retains the given noise, Ω and P.
-/
@[expose] public section
open MeasureTheory UniformSpace
open scoped TensorProduct
noncomputable section
namespace BCCK.IsometricRandomization
variable {X Y E K : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  (J : E →ₗᵢ[ℝ] Lp ℝ 2 μ) (L : K →ₗᵢ[ℝ] Lp ℝ 2 ν)

/-- Randomize the second completed tensor factor. -/
def randomize : Completion (E ⊗[ℝ] K) →ₗᵢ[ℝ] Lp E 2 ν :=
  (PAM.ScalarTensorLp.realize ν).comp
    (PAM.CompletedTensorMap.map LinearIsometry.id L)

/-- Realize the spatial and random factors on the original product measure. -/
def product : Completion (E ⊗[ℝ] K) →ₗᵢ[ℝ] Lp ℝ 2 (μ.prod ν) :=
  (HilbertIntegrandFubini.equivalence (H := ℝ) μ ν).toLinearIsometry.comp
    ((HilbertFieldRealization.nested ν μ J).comp (randomize ν L))

theorem product_tmul (v : E) (h : K) :
    product μ ν J L ((v ⊗ₜ[ℝ] h : E ⊗[ℝ] K) : Completion (E ⊗[ℝ] K)) =
      PAM.L2Fubini.row μ ν (L h) (J v) := by
  change HilbertIntegrandFubini.equivalence (H := ℝ) μ ν
    (HilbertFieldRealization.nested ν μ J
      (PAM.ScalarTensorLp.realize ν (PAM.CompletedTensorMap.map LinearIsometry.id L
        ((v ⊗ₜ[ℝ] h : E ⊗[ℝ] K) : Completion (E ⊗[ℝ] K))))) = _
  rw [PAM.CompletedTensorMap.map_tmul, PAM.ScalarTensorLp.realize_tmul]
  simp only [LinearIsometry.id_apply]
  rw [WhiteSpatialPriorRows.nested_row ν μ J]
  apply Lp.ext
  filter_upwards [HilbertIntegrandFubini.equivalence_row_ae (H := ℝ) μ ν (J v) (L h),
    PAM.L2Fubini.row_ae_eq μ ν (L h) (J v)] with q hq hr
  rw [hq, hr]
  exact mul_comm _ _

/-- The two continuous full-tensor realizations agree, by pure-tensor density. -/
theorem product_eq (w : Completion (E ⊗[ℝ] K)) :
    product μ ν J L w = ProductL2Tensor.equivalence μ ν (PAM.CompletedTensorMap.map J L w) := by
  refine Completion.induction_on w
    (isClosed_eq (product μ ν J L).continuous
      ((ProductL2Tensor.equivalence μ ν).continuous.comp
        (PAM.CompletedTensorMap.map J L).continuous)) ?_
  intro a
  induction a using TensorProduct.inductionOn with
  | tmul v h =>
    exact (product_tmul μ ν J L v h).trans
      ((ProductL2Tensor.equivalence_tmul μ ν (J v) (L h)).symm.trans
        (congrArg (ProductL2Tensor.equivalence μ ν) (PAM.CompletedTensorMap.map_tmul J L v h)).symm)
  | add a b ha hb =>
    simpa only [Completion.coe_add, map_add] using congrArg₂ (· + ·) ha hb

variable [CompleteSpace K]

/-- Actual product sections are the randomized spatial sections. -/
theorem sections (w : Completion (E ⊗[ℝ] K)) :
    ∀ᵐ x ∂μ, (fun y ↦ product μ ν J L w (x,y)) =ᵐ[ν]
      (L (IsometricSpatialPriorRows.sections μ J w x) : Y → ℝ) := by
  have h := IsometricSpatialPriorRows.factor_sections μ J ν L w
  have he := product_eq μ ν J L w
  filter_upwards [h] with x hx
  exact Filter.EventuallyEq.trans
    (Filter.Eventually.of_forall (fun y ↦ congrArg (fun g : Lp ℝ 2 (μ.prod ν) ↦ g (x,y)) he)) hx

end BCCK.IsometricRandomization

namespace BCCK.IsometricRandomization.Original
variable {X H Ω : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (J : H →ₗᵢ[ℝ] Lp ℝ 2 μ) [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

/-- Use the original ordered Wiener integral on its actual chronological kernel. -/
def product (n : ℕ) : GivenChronologicalRows.Value D basis n →ₗᵢ[ℝ] Lp ℝ 2 (μ.prod P) :=
  letI : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  IsometricRandomization.product μ P J
    (GivenChronologicalCreation.orderedIntegral D basis n)

theorem coefficient_eq (n : ℕ) (w : GivenChronologicalRows.Value D basis n) :
    letI : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
    product μ J D basis n w = HilbertIntegrandFubini.equivalence (H := ℝ) μ P
      (HilbertFieldRealization.nested P μ J (GivenChronologicalRows.coefficient D basis n w)) := rfl

theorem product_eq (n : ℕ) (w : GivenChronologicalRows.Value D basis n) :
    letI : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
    product μ J D basis n w = ProductL2Tensor.equivalence μ P
      (PAM.CompletedTensorMap.map J (GivenChronologicalCreation.orderedIntegral D basis n) w) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  exact IsometricRandomization.product_eq μ P J
    (GivenChronologicalCreation.orderedIntegral D basis n) w

theorem sections (n : ℕ) (w : GivenChronologicalRows.Value D basis n) :
    ∀ᵐ x ∂μ, (fun ω ↦ product μ J D basis n w (x,ω)) =ᵐ[P]
      (GivenChronologicalCreation.orderedIntegral D basis n
        (IsometricSpatialPriorRows.sections μ J w x) : Ω → ℝ) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  exact IsometricRandomization.sections μ P J
    (GivenChronologicalCreation.orderedIntegral D basis n) w

end BCCK.IsometricRandomization.Original

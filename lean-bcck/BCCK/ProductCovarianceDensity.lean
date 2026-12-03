module
public import BCCK.ProductFactorKernel
public import BCCK.GeneratedCovarianceDensity
public import Mathlib.MeasureTheory.MeasurableSpace.Prod

/-! # Full joint covariance completion equals the actual factor Hilbert tensor

Genuine product-test transforms and generated-set covariance density place
EVERY full joint admissible transform in the actual factor-tensor image.
The original transform-null quotient and completion are then isometrically
onto that tensor. Admissible exhaustive factor cutoffs are explicit generic
input data; the Riesz application derives them separately from original heat
assumptions. No desired density or target-intertwining premise is assumed.
-/

@[expose] public section
open MeasureTheory UniformSpace Set
open scoped ENNReal TensorProduct
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ProductCovarianceDensity
/-- Lift a linear map through an actual isometric image once its range is proved. -/
def inverseRange {E V W : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (I : V →ₗᵢ[ℝ] W) (F : E →ₗ[ℝ] W) (h : ∀ e, F e ∈ I.toLinearMap.range) : E →ₗ[ℝ] V :=
  I.equivRange.symm.toLinearMap.comp (LinearMap.codRestrict I.toLinearMap.range F h)

/-- The actual range lift retains the original map exactly. -/
theorem inverseRange_apply {E V W : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (I : V →ₗᵢ[ℝ] W) (F : E →ₗ[ℝ] W) (h : ∀ e, F e ∈ I.toLinearMap.range) (e : E) :
    I (inverseRange I F h e) = F e := by
  exact congrArg Subtype.val (I.equivRange.apply_symm_apply (⟨F e,h e⟩ : I.toLinearMap.range))

/-- Its norm is the norm of the original physical vector. -/
theorem inverseRange_norm {E V W : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (I : V →ₗᵢ[ℝ] W) (F : E →ₗ[ℝ] W) (h : ∀ e, F e ∈ I.toLinearMap.range) (e : E) :
    ‖inverseRange I F h e‖ = ‖F e‖ := by
  rw [← I.norm_map (inverseRange I F h e), inverseRange_apply]

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
  {K : X → X → ℝ≥0∞} {L : Y → Y → ℝ≥0∞}
  (hK : Measurable (Function.uncurry K)) (hL : Measurable (Function.uncurry L))
local notation "JX" => AdmissiblePotential.transform μ hK
local notation "JY" => AdmissiblePotential.transform ν hL
local notation "HXY" => ProductFactorKernel.measurable_kernel hK hL
local notation "JT" => AdmissiblePotential.transform (μ.prod ν) HXY
local notation "Physical" => ProductCovarianceTensor.physical μ ν JX JY

private theorem indicator_inter_admissible {Z : Type*} [MeasurableSpace Z]
    (ρ : Measure Z) [SFinite ρ] {F : Z → Z → ℝ≥0∞}
    (A B : Set Z) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : AdmissibleTests.Admissible ρ F (B.indicator (fun _ ↦ (1 : ℝ)))) :
    AdmissibleTests.Admissible ρ F ((A ∩ B).indicator (fun _ ↦ (1 : ℝ))) := by
  apply AdmissibleTests.admissible_of_abs_le ρ (measurable_const.indicator (hA.inter hB)) h
  intro x
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [ha,hb]

/-- Genuine rectangle density realizes every original full joint-test transform. -/
theorem exists_tensor (A : ℕ → Set X) (B : ℕ → Set Y)
    (hA : ∀ n, MeasurableSet (A n)) (hB : ∀ n, MeasurableSet (B n))
    (hadmA : ∀ n, AdmissibleTests.Admissible μ K ((A n).indicator (fun _ ↦ (1 : ℝ))))
    (hadmB : ∀ n, AdmissibleTests.Admissible ν L ((B n).indicator (fun _ ↦ (1 : ℝ))))
    (hexhaustA : ∀ x, ∀ᶠ n in Filter.atTop, x ∈ A n)
    (hexhaustB : ∀ y, ∀ᶠ n in Filter.atTop, y ∈ B n)
    (f : AdmissibleTests.space (μ.prod ν) HXY) :
    ∃ u, Physical u = JT f := by
  let M : Submodule ℝ (Lp ℝ 2 (μ.prod ν)) := (Physical).toLinearMap.range
  have hclosed : IsClosed (M : Set (Lp ℝ 2 (μ.prod ν))) :=
    (Physical).isometry.isUniformInducing.isComplete_range.isClosed
  have hrect (C : Set X) (E : Set Y)
      (hc : AdmissibleTests.Admissible μ K (C.indicator (fun _ ↦ (1 : ℝ))))
      (he : AdmissibleTests.Admissible ν L (E.indicator (fun _ ↦ (1 : ℝ))))
      (g : AdmissibleTests.space (μ.prod ν) HXY)
      (hg : (g : X × Y → ℝ) = (C ×ˢ E).indicator (fun _ ↦ (1 : ℝ))) : JT g ∈ M := by
    let a : AdmissibleTests.space μ hK := ⟨_,hc⟩
    let b : AdmissibleTests.space ν hL := ⟨_,he⟩
    have heq : g = ProductFactorKernel.test μ ν hK hL a b := by
      apply Subtype.ext
      rw [hg]
      funext q
      by_cases hx : q.1 ∈ C <;> by_cases hy : q.2 ∈ E <;>
        simp [ProductFactorKernel.test,a,b,hx,hy]
    rw [heq, ProductFactorKernel.transform_test]
    exact ⟨ProductCovarianceTensor.rawTensor μ ν JX JY (a ⊗ₜ[ℝ] b), rfl⟩
  have hmem : JT f ∈ M := by
    apply GeneratedCovarianceDensity.transform_mem_of_generateFrom_cutoffs
      (μ.prod ν) HXY M hclosed _ generateFrom_prod.symm isPiSystem_prod
      (fun n ↦ A n ×ˢ B n) (fun n ↦ (hA n).prod (hB n))
      (fun n ↦ ProductFactorKernel.admissible_indicator_prod μ ν hK hL _ _ (hadmA n) (hadmB n))
      (fun q ↦ (hexhaustA q.1).and (hexhaustB q.2)) _ _ f
    · intro n
      apply hrect (A n) (B n) (hadmA n) (hadmB n)
      funext q
      simp [GeneratedCovarianceDensity.indicatorTest]
    · intro n s hs hsm
      obtain ⟨C,hc,E,he,rfl⟩ := hs
      apply hrect (C ∩ A n) (E ∩ B n)
        (indicator_inter_admissible μ C (A n) hc (hA n) (hadmA n))
        (indicator_inter_admissible ν E (B n) he (hB n) (hadmB n))
      funext q
      simp only [GeneratedCovarianceDensity.indicatorTest]
      congr 1
      ext z
      simp only [mem_inter_iff, mem_prod]
      tauto
  exact hmem
section Completion
variable (A : ℕ → Set X) (B : ℕ → Set Y)
    (hA : ∀ n, MeasurableSet (A n)) (hB : ∀ n, MeasurableSet (B n))
    (hadmA : ∀ n, AdmissibleTests.Admissible μ K ((A n).indicator (fun _ ↦ (1 : ℝ))))
    (hadmB : ∀ n, AdmissibleTests.Admissible ν L ((B n).indicator (fun _ ↦ (1 : ℝ))))
    (hexhaustA : ∀ x, ∀ᶠ n in Filter.atTop, x ∈ A n)
    (hexhaustB : ∀ y, ∀ᶠ n in Filter.atTop, y ∈ B n)
local notation "HX" => SobolevCompletion.Hilbert JX
local notation "HY" => SobolevCompletion.Hilbert JY
local instance tensorBoundedSMul : IsBoundedSMul ℝ (HX ⊗[ℝ] HY) :=
  NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := HX ⊗[ℝ] HY)
local instance completedTensorNormedSpace : NormedSpace ℝ (Completion (HX ⊗[ℝ] HY)) :=
  Completion.instNormedSpace ℝ (HX ⊗[ℝ] HY)

/-- The actual original joint test as a factor Hilbert tensor, after proved range membership. -/
def tensorTest : AdmissibleTests.space (μ.prod ν) HXY →ₗ[ℝ] Completion (HX ⊗[ℝ] HY) :=
  inverseRange (Physical) JT
    (exists_tensor μ ν hK hL A B hA hB hadmA hadmB hexhaustA hexhaustB)

local notation "TT" => tensorTest μ ν hK hL A B hA hB hadmA hadmB hexhaustA hexhaustB

/-- Its actual factor realization is exactly the original full joint transform. -/
theorem physical_tensorTest (f : AdmissibleTests.space (μ.prod ν) HXY) :
    Physical (TT f) = JT f := by
  exact inverseRange_apply (Physical) JT
    (exists_tensor μ ν hK hL A B hA hB hadmA hadmB hexhaustA hexhaustB) f

/-- Isometric transport of the SAME full joint transform-null quotient and completion. -/
def tensor : SobolevCompletion.Hilbert JT →ₗᵢ[ℝ] Completion (HX ⊗[ℝ] HY) :=
  PAM.IsometricCompletionTransport.completed
    (E := AdmissibleTests.space (μ.prod ν) HXY) (F := Lp ℝ 2 (μ.prod ν))
    (H := Completion (HX ⊗[ℝ] HY)) JT TT
    (inverseRange_norm (Physical) JT
      (exists_tensor μ ν hK hL A B hA hB hadmA hadmB hexhaustA hexhaustB))

local notation "T" => tensor μ ν hK hL A B hA hB hadmA hadmB hexhaustA hexhaustB

/-- Original full joint tests retain their genuine original tensor class. -/
theorem tensor_embed (f : AdmissibleTests.space (μ.prod ν) HXY) :
    T (SobolevCompletion.embed JT f) = TT f :=
  PAM.IsometricCompletionTransport.completed_mk
    (E := AdmissibleTests.space (μ.prod ν) HXY) (F := Lp ℝ 2 (μ.prod ν))
    (H := Completion (HX ⊗[ℝ] HY)) JT TT _ f

/-- Every original elementary full test retains its literal factor tensor. -/
theorem tensorTest_product (f : AdmissibleTests.space μ hK) (g : AdmissibleTests.space ν hL) :
    TT (ProductFactorKernel.test μ ν hK hL f g) =
      ProductCovarianceTensor.rawTensor μ ν JX JY (f ⊗ₜ[ℝ] g) := by
  apply (Physical).injective
  rw [physical_tensorTest,ProductFactorKernel.transform_test]
  rfl
/-- Actual full-test density in the two factors proves onto-ness of the constructed map. -/
theorem surjective_tensor : Function.Surjective T := by
  let R := LinearMap.range (T).toLinearMap
  have hR : IsClosed (R : Set (Completion (HX ⊗[ℝ] HY))) :=
    (T).isometry.isUniformInducing.isComplete_range.isClosed
  have hraw (f : AdmissibleTests.space μ hK) (g : AdmissibleTests.space ν hL) :
      ((SobolevCompletion.embed JX f ⊗ₜ[ℝ] SobolevCompletion.embed JY g : HX ⊗[ℝ] HY) :
        Completion (HX ⊗[ℝ] HY)) ∈ R := by
    refine ⟨SobolevCompletion.embed JT (ProductFactorKernel.test μ ν hK hL f g), ?_⟩
    change T (SobolevCompletion.embed JT (ProductFactorKernel.test μ ν hK hL f g)) = _
    rw [tensor_embed,tensorTest_product]
    simp only [ProductCovarianceTensor.rawTensor, LinearMap.comp_apply, TensorProduct.map_tmul]
    rfl
  have hpure (a : HX) (b : HY) :
      ((a ⊗ₜ[ℝ] b : HX ⊗[ℝ] HY) : Completion (HX ⊗[ℝ] HY)) ∈ R := by
    refine (SobolevCompletion.denseRange_embed JX).induction_on a ?_ ?_
    · exact hR.preimage ((Completion.continuous_coe _).comp
        (TensorProduct.continuous_tmul.comp (continuous_id.prodMk continuous_const)))
    · intro f
      refine (SobolevCompletion.denseRange_embed JY).induction_on b ?_ ?_
      · exact hR.preimage ((Completion.continuous_coe _).comp
          (TensorProduct.continuous_tmul.comp (continuous_const.prodMk continuous_id)))
      · intro g
        exact hraw f g
  intro h
  change h ∈ R
  refine Completion.induction_on h hR ?_
  intro h
  induction h using TensorProduct.inductionOn with
  | tmul a b => exact hpure a b
  | add a b ha hb =>
    rw [Completion.coe_add]
    exact R.add_mem ha hb

/-- The genuine onto equivalence from the full joint covariance completion. -/
def equivalence : SobolevCompletion.Hilbert JT ≃ₗᵢ[ℝ] Completion (HX ⊗[ℝ] HY) :=
  LinearIsometryEquiv.ofSurjective T
    (surjective_tensor μ ν hK hL A B hA hB hadmA hadmB hexhaustA hexhaustB)

/-- Actual factor and full joint physical realizations commute on EVERY completed class. -/
theorem physical_tensor (h : SobolevCompletion.Hilbert JT) :
    Physical (T h) = SobolevCompletion.realization JT h := by
  refine (SobolevCompletion.denseRange_embed JT).induction_on h
    (isClosed_eq ((Physical).continuous.comp (T).continuous)
      (SobolevCompletion.realization JT).continuous) ?_
  intro f
  rw [tensor_embed,physical_tensorTest,SobolevCompletion.realization_embed]
end Completion
end BCCK.ProductCovarianceDensity

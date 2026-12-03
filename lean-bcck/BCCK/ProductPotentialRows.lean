module
public import BCCK.ProductPotentialFubini
/-! # Genuine integrability of full joint last-factor potentials

Actual full spatial row integrability derives integrability of the outer
potential integral before any scalar/Bochner identification. Original product
measures and full admissible tests are retained, without elementary factorization.
-/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace BCCK.ProductPotentialRows
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
  {K : X → X → ℝ≥0∞} {L : Y → Y → ℝ≥0∞}
  (hK : Measurable (Function.uncurry K)) (hL : Measurable (Function.uncurry L))

/-- The actual integrable-section predicate is measurable via its finite norm integral. -/
theorem measurableSet_integrable_sections (f : X × Y → ℝ) (hf : Measurable f) :
    MeasurableSet {x | Integrable (fun y ↦ f (x,y)) ν} := by
  have he : {x | Integrable (fun y ↦ f (x,y)) ν} =
      {x | (∫⁻ y, ‖f (x,y)‖ₑ ∂ν) < ∞} := by
    ext x
    have hm : AEStronglyMeasurable (fun y ↦ f (x,y)) ν :=
      (hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    simp only [Set.mem_ofPred_eq, Integrable, hm, true_and, HasFiniteIntegral]
  rw [he]
  exact measurableSet_lt hf.enorm.lintegral_prod_right' measurable_const

include hK hL in
/-- Full joint admissibility derives integrability of the actual outer signed potential. -/
theorem integrable_outer (F : X × Y → ℝ)
    (hF : AdmissibleTests.Admissible (μ.prod ν)
      (ProductFactorKernel.kernel (K := K) (L := L)) F) :
    ∀ᵐ a ∂μ.prod ν, Integrable (fun y ↦ (K a.1 y).toReal *
      AdmissiblePotential.potential ν L (fun z ↦ F (y,z)) a.2) μ := by
  have hr := AdmissiblePotential.integrable_row_ae (μ.prod ν)
    (ProductFactorKernel.measurable_kernel hK hL) hF
  filter_upwards [hr] with a ha
  let f : X × Y → ℝ := fun q ↦ (K a.1 q.1).toReal * ((L a.2 q.2).toReal * F q)
  have he : (fun q ↦ (ProductFactorKernel.kernel (K := K) (L := L) a q).toReal * F q) = f := by
    funext q
    simp only [ProductFactorKernel.kernel, ENNReal.toReal_mul, f]
    ring
  have hi : Integrable f (μ.prod ν) := he ▸ ha
  have hout := hi.integral_prod_left
  have heq : (fun y ↦ ∫ z, f (y,z) ∂ν) = fun y ↦ (K a.1 y).toReal *
      AdmissiblePotential.potential ν L (fun z ↦ F (y,z)) a.2 := by
    funext y
    exact integral_const_mul (K a.1 y).toReal _
  exact heq ▸ hout

end BCCK.ProductPotentialRows

namespace BCCK.ProductPotentialRows
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
local notation "PX" => FiniteProductL2Tensor.tupleMeasure μ

include hK in
/-- The actual finite full joint potential has integrable last-spatial-factor sections. -/
theorem integrable_last (n : ℕ) (F : (Fin (n+1) → X) → ℝ)
    (hF : AdmissibleTests.Admissible (PX (n+1)) (FiniteFactorKernel.kernel (K := K) (n+1)) F) :
    ∀ᵐ a ∂PX (n+1), Integrable (fun y ↦ (K (a (Fin.last n)) y).toReal *
      AdmissiblePotential.potential (PX n) (FiniteFactorKernel.kernel (K := K) n)
        (fun z ↦ F ((ColoredHeatChainMeasure.splitLast (X := X) n).symm (y,z)))
        (fun i ↦ a i.castSucc)) μ := by
  let e := ColoredHeatChainMeasure.splitLast (X := X) n
  have he := ColoredHeatChainMeasure.measurePreserving_splitLast μ n
  have hk : FiniteFactorKernel.kernel (K := K) (n+1) =
      FactorKernelTransport.kernel e (K := ProductFactorKernel.kernel
        (K := K) (L := FiniteFactorKernel.kernel (K := K) n)) :=
    ColoredHeatChainMeasure.kernel_pullLast n
  have hProd := ProductFactorKernel.measurable_kernel hK (FiniteFactorKernel.measurable_kernel hK n)
  have hf : AdmissibleTests.Admissible (PX (n+1))
      (FactorKernelTransport.kernel e (K := ProductFactorKernel.kernel
        (K := K) (L := FiniteFactorKernel.kernel (K := K) n))) F := by
    rw [← hk]
    exact hF
  let f : AdmissibleTests.space (PX (n+1)) (FactorKernelTransport.measurable_kernel e hProd) :=
    ⟨F,hf⟩
  have hft :=
    ((FactorKernelTransport.tests (PX (n+1)) (μ.prod (PX n)) e he hProd).symm f).property
  have hp := he.quasiMeasurePreserving.ae (integrable_outer μ (PX n) hK
    (FiniteFactorKernel.measurable_kernel hK n) (fun z ↦ F (e.symm z)) hft)
  simpa only [e, ColoredHeatChainMeasure.splitLast_apply] using hp

end BCCK.ProductPotentialRows

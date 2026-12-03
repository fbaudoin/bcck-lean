module
public import BCCK.ProductFactorKernel
public import BCCK.ColoredHeatChainMeasure
/-! # Actual last-factor Fubini for full admissible joint signed potentials

Full joint absolute covariance energy supplies genuine row integrability.
Original product Fubini and finite last-slot measure transport then give the
literal iterated signed potential. Tests need not factor into elementary products.
-/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace BCCK.ProductPotentialFubini
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  (μ : Measure X) (ν : Measure Y) [SigmaFinite μ] [SigmaFinite ν]
  {K : X → X → ℝ≥0∞} {L : Y → Y → ℝ≥0∞}
  (hK : Measurable (Function.uncurry K)) (hL : Measurable (Function.uncurry L))

include hK hL in
/-- Full joint admissibility derives the actual signed product-potential Fubini identity. -/
theorem potential_fubini (F : X × Y → ℝ)
    (hF : AdmissibleTests.Admissible (μ.prod ν)
      (ProductFactorKernel.kernel (K := K) (L := L)) F) :
    ∀ᵐ a ∂μ.prod ν,
      AdmissiblePotential.potential (μ.prod ν)
        (ProductFactorKernel.kernel (K := K) (L := L)) F a =
      ∫ y, (K a.1 y).toReal *
        AdmissiblePotential.potential ν L (fun z ↦ F (y,z)) a.2 ∂μ := by
  have hr := AdmissiblePotential.integrable_row_ae (μ.prod ν)
    (ProductFactorKernel.measurable_kernel hK hL) hF
  filter_upwards [hr] with a ha
  let f : X × Y → ℝ := fun q ↦ (K a.1 q.1).toReal * ((L a.2 q.2).toReal * F q)
  have he : (fun q ↦ (ProductFactorKernel.kernel (K := K) (L := L) a q).toReal * F q) = f := by
    funext q
    simp only [ProductFactorKernel.kernel, ENNReal.toReal_mul, f]
    ring
  have hi : Integrable f (μ.prod ν) := he ▸ ha
  change (∫ q, (ProductFactorKernel.kernel (K := K) (L := L) a q).toReal * F q ∂μ.prod ν) = _
  rw [he, integral_prod _ hi]
  apply integral_congr_ae
  exact Eventually.of_forall (fun y ↦ integral_const_mul (K a.1 y).toReal _)

end BCCK.ProductPotentialFubini

namespace BCCK.ProductPotentialFubini
section Finite
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
local notation "PX" => FiniteProductL2Tensor.tupleMeasure μ

include hK in
/-- Every finite full joint test has its actual last-spatial-factor potential a.e. -/
theorem potential_last (n : ℕ) (F : (Fin (n + 1) → X) → ℝ)
    (hF : AdmissibleTests.Admissible (PX (n + 1)) (FiniteFactorKernel.kernel (K := K) (n + 1)) F) :
    ∀ᵐ a ∂PX (n + 1),
      AdmissiblePotential.potential (PX (n + 1)) (FiniteFactorKernel.kernel (K := K) (n + 1)) F a =
      ∫ y, (K (a (Fin.last n)) y).toReal * AdmissiblePotential.potential (PX n)
        (FiniteFactorKernel.kernel (K := K) n)
        (fun z ↦ F ((ColoredHeatChainMeasure.splitLast (X := X) n).symm (y,z)))
        (fun i ↦ a i.castSucc) ∂μ := by
  let e := ColoredHeatChainMeasure.splitLast (X := X) n
  have he := ColoredHeatChainMeasure.measurePreserving_splitLast μ n
  have hk : FiniteFactorKernel.kernel (K := K) (n + 1) =
      FactorKernelTransport.kernel e (K := ProductFactorKernel.kernel
        (K := K) (L := FiniteFactorKernel.kernel (K := K) n)) :=
    ColoredHeatChainMeasure.kernel_pullLast n
  have hProd := ProductFactorKernel.measurable_kernel hK (FiniteFactorKernel.measurable_kernel hK n)
  have hf : AdmissibleTests.Admissible (PX (n + 1))
      (FactorKernelTransport.kernel e (K := ProductFactorKernel.kernel
        (K := K) (L := FiniteFactorKernel.kernel (K := K) n))) F := by
    rw [← hk]
    exact hF
  let f : AdmissibleTests.space (PX (n + 1)) (FactorKernelTransport.measurable_kernel e hProd) :=
    ⟨F,hf⟩
  have hft :=
    ((FactorKernelTransport.tests (PX (n + 1)) (μ.prod (PX n)) e he hProd).symm f).property
  have hp := he.quasiMeasurePreserving.ae (potential_fubini μ (PX n) hK
    (FiniteFactorKernel.measurable_kernel hK n) (fun z ↦ F (e.symm z)) hft)
  filter_upwards [hp] with a ha
  have ht := FactorKernelTransport.potential (PX (n + 1)) (μ.prod (PX n)) e he
    (K := ProductFactorKernel.kernel (K := K) (L := FiniteFactorKernel.kernel (K := K) n))
    (fun z ↦ F (e.symm z)) a
  have ht' : AdmissiblePotential.potential (PX (n + 1))
      (FiniteFactorKernel.kernel (K := K) (n + 1)) F a =
      AdmissiblePotential.potential (μ.prod (PX n))
        (ProductFactorKernel.kernel (K := K) (L := FiniteFactorKernel.kernel (K := K) n))
        (fun z ↦ F (e.symm z)) (e a) := by
    rw [hk]
    simpa only [e.symm_apply_apply] using ht
  have hh := ht'.trans ha
  simpa only [e, ColoredHeatChainMeasure.splitLast_apply] using hh

end Finite
end BCCK.ProductPotentialFubini

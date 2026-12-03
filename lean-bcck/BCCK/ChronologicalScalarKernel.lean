module
public import BCCK.ChronologicalRectangleIntegral
public import BCCK.WhiteChronologicalRange
/-! # Genuine original scalar chronological kernels

The actual empty original rectangle supplies a scalar unit in the original
chronological kernel. Scaling it retains the original given-noise constant
integral and the literal white zeroth-product representative. No positive-order
range theorem is applied at zero.
-/

@[expose] public section
open MeasureTheory UniformSpace Set
open scoped ENNReal NNReal TensorProduct
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace BCCK.ChronologicalScalarKernel
section Generic
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
  (D : IsonormalData.Data H Ω Q) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

/-- An actual separated original rectangle presentation exists using the zero vector. -/
def zeroRectangle (H : Type*) [Zero H] : PAM.OrderedWienerCompletion.Rectangle H where
  left _ := 0
  right _ := 0
  site _ := 0
  ordered _ := le_rfl
  separated _ _ _ := le_rfl

/-- The genuine empty original rectangle, scaled by its actual scalar coefficient. -/
def scalarKernel (a : ℝ) : GivenChronologicalCreation.Kernel D basis 0 :=
  a • GivenChronologicalCreation.kernelRectangle D basis 0 (zeroRectangle H)

variable [Q.IsComplete]

/-- The original ordered integral retains the literal scalar on the SAME original law. -/
theorem ordered_scalar_ae (a : ℝ) :
    GivenChronologicalCreation.orderedIntegral D basis 0 (scalarKernel D basis a) =ᵐ[Q]
      (fun _ ↦ a) := by
  have h := ChronologicalRectangleIntegral.ordered_rectangle_ae D basis 0 (zeroRectangle H)
  change GivenChronologicalCreation.orderedIntegral D basis 0
    (a • GivenChronologicalCreation.kernelRectangle D basis 0 (zeroRectangle H)) =ᵐ[Q] _
  rw [map_smul]
  filter_upwards [h, Lp.coeFn_smul a
    (GivenChronologicalCreation.orderedIntegral D basis 0
      (GivenChronologicalCreation.kernelRectangle D basis 0 (zeroRectangle H)))] with ω hω ha
  rw [ha]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hω]
  simp only [PAM.OrderedWienerRectangles.word, mul_one]

/-- Exact equality with the actual original constant L² class. -/
theorem ordered_scalar (a : ℝ) :
    GivenChronologicalCreation.orderedIntegral D basis 0 (scalarKernel D basis a) =
      PAM.OrderedWienerFull.constant D.indexedNoise a := by
  apply Lp.ext
  exact (ordered_scalar_ae D basis a).trans
    (PAM.OrderedWienerFull.constant_ae_eq D.indexedNoise a).symm
end Generic
section White
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω Q) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space (Lp ℝ 2 μ)))

/-- The genuine original white zeroth-product field is exactly the original scalar. -/
theorem scalarKernel_physical (a : ℝ) :
    WhiteHeatTensor.equivalence μ 0 (scalarKernel D basis a).val =ᵐ[
      WhiteHeatChainMeasure.tuple μ 0]
      (fun _ ↦ a) := by
  have hu := WhiteChronologicalRange.pure_physical μ 0
    (fun i ↦ ElementaryTemporalIntegral.interval ((zeroRectangle (Lp ℝ 2 μ)).left i)
      ((zeroRectangle (Lp ℝ 2 μ)).right i) ((zeroRectangle (Lp ℝ 2 μ)).site i))
  have hp : WhiteHeatTensor.equivalence μ 0
      (GivenChronologicalCreation.rectangle 0 (zeroRectangle (Lp ℝ 2 μ))) =ᵐ[
        WhiteHeatChainMeasure.tuple μ 0] (fun _ ↦ (1 : ℝ)) := by
    simpa only [GivenChronologicalCreation.rectangle, Fin.prod_univ_zero] using hu
  change WhiteHeatTensor.equivalence μ 0
    (a • (GivenChronologicalCreation.kernelRectangle D basis 0
      (zeroRectangle (Lp ℝ 2 μ))).val) =ᵐ[_] _
  rw [map_smul, GivenChronologicalCreation.kernelRectangle_val]
  filter_upwards [hp, Lp.coeFn_smul a (WhiteHeatTensor.equivalence μ 0
    (GivenChronologicalCreation.rectangle 0 (zeroRectangle (Lp ℝ 2 μ))))] with w hp ha
  rw [ha]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hp, mul_one]
end White
end BCCK.ChronologicalScalarKernel

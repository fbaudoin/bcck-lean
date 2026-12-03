module
public import BCCK.WhiteEndpointBlockTensor
public import BCCK.FundamentalWhiteNorm

/-! # Actual white ordered endpoint tensors: measurable coefficients and exact norms -/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped ENNReal TensorProduct
noncomputable section
set_option maxHeartbeats 800000
namespace BCCK.WhiteOrderedMeasNorm
open PAM.OrderedWienerTensor
open FundamentalWhiteJoint

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hc : 0 < c) (hC : 0 < C) (hr : 0 ≤ r) (hr1 : r < 1)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
local notation "T" => WhiteNoiseSpace.Space μ
local notation "ub" => FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu
local notation "O" => FundamentalWhiteTensor.orderedTensor μ p β heat r C hr hr1 hC.le ub
local notation "K" => FundamentalWhiteTensor.kernel μ p β heat r C hr hr1 hC.le ub

/-- The arbitrary original ordered endpoint tensor is strongly measurable in all parameters. -/
theorem stronglyMeasurable_ordered (n : ℕ) :
    StronglyMeasurable (fun a : Parameter X ↦ O n a.val.1 a.property a.val.2.1 a.val.2.2) := by
  let F : Parameter X × (Fin n → ℝ × X) → ℝ := fun w ↦
    FundamentalKernel.ordered p β w.1.val.1 w.1.val.2.1 w.1.val.2.2 w.2
  have hm : Measurable F := (FundamentalWhiteJoint.measurable_ordered p β heat.measurable n).comp
    (measurable_subtype_coe.prodMap measurable_id)
  have hF (a : Parameter X) : MemLp (fun w ↦ F (a,w)) 2 (WhiteHeatChainMeasure.tuple μ n) :=
    FundamentalWhiteTensor.memLp_ordered μ p β heat r C hr hr1 hC.le ub n
      a.val.1 a.property a.val.2.1 a.val.2.2
  exact (WhiteHeatTensor.equivalence μ n).symm.continuous.comp_stronglyMeasurable
    (JointL2Sections.stronglyMeasurable_section (WhiteHeatChainMeasure.tuple μ n) F hm hF)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))

omit [BorelSpace X] [SecondCountableTopology X] in
/-- Ordered endpoint tensor norms exactly match the actual factorial-normalized Wiener term norms. -/
theorem norm_ordered (n : ℕ) (t : ℝ) (ht : 0 < t) (x y : X) :
    ‖O n t ht x y‖ = ‖FundamentalWhiteNorm.term μ p heat β r dw c C hc hC hr hr1 hu
      D basis n t ht x y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [FundamentalWhiteNorm.term,HilbertWienerTransport.norm_integral_sq]
  exact (WhiteChronologicalEnergy.factorial_norm_average_sq μ n _
    (FundamentalWhiteTensor.ordered_supported μ p β heat r C hr hr1 hC.le ub n t ht x y)).symm
end BCCK.WhiteOrderedMeasNorm

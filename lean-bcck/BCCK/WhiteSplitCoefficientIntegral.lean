module
public import BCCK.WhiteSplitSupportedSeries
public import BCCK.WhiteSplitBlockIntegral
public import BCCK.WhiteEndpointBlockProduct

/-! # Integrating the actual products of each pair of split white Wiener coefficients -/

@[expose] public section
open MeasureTheory Set Filter UniformSpace ProbabilityTheory Finset
open scoped ENNReal TensorProduct
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteSplitCoefficientIntegral
open PAM.OrderedWienerTensor

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C) (hr : 0 ≤ r) (hr1 : r < 1)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))
  (a T : ℝ) (ha : 0 < a) (haT : a < T) (x y : X)
local notation "V" => WhiteNoiseSpace.Space μ
local notation "A" => Ioo 0 a
local notation "B" => Ioo a (a+(T-a))
local notation "ub" => FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu
local notation "O" => FundamentalWhiteTensor.orderedTensor μ p β heat r C hr hr1 hC.le ub
local notation "K" => FundamentalWhiteTensor.kernel μ p β heat r C hr hr1 hC.le ub
local notation "Block" => WhiteEndpointBlockTensor.block μ p heat β r C hr hr1 hC.le ub
local notation "Cut" => WhiteSplitCutTensor.cut μ p heat β r C hr hr1 hC.le ub
local notation "E" => WhiteSplitSupportedSeries.early μ p heat β r dw c C hc hC hr hr1 hu D basis a ha y
local notation "L" => WhiteSplitSupportedSeries.late μ p heat β r dw c C hc hC hr hr1 hu D basis a T ha haT x
local notation "I" => HilbertWienerTransport.integral D basis

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [SigmaFinite μ] [P.IsComplete] in
/-- Independence is derived from the literal disjoint original time windows. -/
theorem independent : Indep (D.supportedSigma A) (D.supportedSigma B) P := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  apply OriginalIntervalIndependence.independent_supportedSigma D measurableSet_Ioo measurableSet_Ioo
    (Set.disjoint_left.mpr (fun _ h1 h2 ↦ (not_lt_of_gt h1.2) h2.1))
local notation "prod" => IndependentLpSubspaces.product P (D.supportedSigma A) (D.supportedSigma B)
  (independent μ D a T)

omit [BorelSpace X] [SecondCountableTopology X] in
/-- The original independent product class is the actual integral of the ordered block. -/
theorem coefficient (n m : ℕ) (z : X) :
    prod (E n z) (L m z) = I (n+m) (HilbertSymmetrization.projection V (n+m)
      (Block n m a T ha haT x y z)) := by
  apply Lp.ext
  have h := IndependentLpSubspaces.product_ae P (D.supportedSigma A) (D.supportedSigma B)
    (independent μ D a T) (E n z) (L m z)
  have hi := WhiteEndpointBlockProduct.product_ae μ p heat β r C hr hr1 hC.le ub D basis
    n m a T ha haT x y z
  exact h.trans hi.symm

include hdw hl in
/-- True spatial Bochner integration gives the prescribed strict-cut Wiener coefficient. -/
theorem integral_coefficient (n m : ℕ) :
    (∫ z, prod (E n z) (L m z) ∂μ) = I (n+m) (HilbertSymmetrization.projection V (n+m)
      (Cut a T (ha.trans haT) x y (⟨n,by omega⟩ : Fin (n+m+1)))) := by
  let Lmap := (I (n+m)).comp (HilbertSymmetrization.projection V (n+m))
  have hI := WhiteEndpointBlockIntegrability.integrable_block μ p heat β r dw c C
    hdw hc hC hr hr1 hl hu D basis n m a T ha haT x y
  calc
    _ = ∫ z, Lmap (Block n m a T ha haT x y z) ∂μ :=
      integral_congr_ae (ae_of_all μ (coefficient μ p heat β r dw c C hc hC hr hr1 hu D basis a T ha haT x y n m))
    _ = Lmap (∫ z, Block n m a T ha haT x y z ∂μ) := Lmap.integral_comp_comm hI
    _ = _ := congrArg Lmap (WhiteSplitBlockIntegral.integral_block p β μ heat r dw c C
      hdw hc hC hr hr1 hl hu D basis n m a T ha haT x y)

include hdw hl in
/-- The sum over the actual degree antidiagonal recovers the original full coefficient. -/
theorem antidiagonal (N : ℕ) :
    (∑ k ∈ HasAntidiagonal.antidiagonal N, ∫ z, prod (E k.1 z) (L k.2 z) ∂μ) = I N (K N T (ha.trans haT) x y) := by
  let Lmap := (I N).comp (HilbertSymmetrization.projection V N)
  have h (k : HasAntidiagonal.antidiagonal N) :
      (∫ z, prod (E k.val.1 z) (L k.val.2 z) ∂μ) =
        Lmap (Cut a T (ha.trans haT) x y (Finset.Nat.antidiagonalEquivFin N k)) := by
    obtain ⟨⟨n,m⟩,hmem⟩ := k
    have hx := HasAntidiagonal.mem_antidiagonal.mp hmem
    change n+m = N at hx
    subst N
    exact integral_coefficient μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis a T ha haT x y n m
  rw [← Finset.sum_finset_coe]
  calc
    _ = ∑ k : HasAntidiagonal.antidiagonal N,
        Lmap (Cut a T (ha.trans haT) x y (Finset.Nat.antidiagonalEquivFin N k)) :=
      Finset.sum_congr rfl (fun k _ ↦ h k)
    _ = ∑ k : Fin (N+1), Lmap (Cut a T (ha.trans haT) x y k) :=
      Equiv.sum_comp (Finset.Nat.antidiagonalEquivFin N)
        (fun k : Fin (N+1) ↦ Lmap (Cut a T (ha.trans haT) x y k))
    _ = Lmap (O N T (ha.trans haT) x y) := by
      rw [← map_sum,WhiteSplitCutTensor.sum_cut]
    _ = _ := rfl
end BCCK.WhiteSplitCoefficientIntegral

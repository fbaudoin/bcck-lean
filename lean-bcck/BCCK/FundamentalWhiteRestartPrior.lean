module
public import BCCK.FundamentalWhitePast
public import BCCK.WhiteHeatPriorKernel

/-! Exact prior sections of original white fundamental endpoint tapes. -/

@[expose] public section
open MeasureTheory UniformSpace Set Filter
open scoped ENNReal NNReal TensorProduct
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.FundamentalWhiteRestartPrior
open FundamentalWhiteNorm PAM.OrderedWienerTensor
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hr : 0 ≤ r) (hr1 : r < 1)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))


local notation "J" => FundamentalWhitePast.chronological μ p heat β r dw c C hc hC hr hr1 hu D basis
local notation "I" => FundamentalWhiteNorm.term μ p heat β r dw c C hc hC hr hr1 hu D basis
local notation "ub" => uniform_upper p r dw c C hc hC hu
local notation "O" => FundamentalWhiteTensor.orderedTensor μ p β heat r C hr hr1 hC.le ub
local notation "K" => FundamentalWhiteTensor.kernel μ p β heat r C hr hr1 hC.le ub
local notation "Ptu" => WhiteHeatChainMeasure.tuple μ

/-- The actual original prior includes the deterministic endpoint heat row at order zero. -/
def kernels (s : ℝ) (hs : 0 < s) (z y : X) :
    (k : ℕ) → GivenChronologicalCreation.Kernel D basis k
  | 0 => ChronologicalScalarKernel.scalarKernel D basis (p s z y)
  | n+1 => J n s hs z y

local notation "SK" => kernels μ p heat β r dw c C hc hC hr hr1 hu D basis

omit [P.IsComplete] in
theorem tensor_ae (n : ℕ) (t : ℝ) (ht : 0 < t) (x y : X) :
    WhiteHeatTensor.equivalence μ (n+1) (J n t ht x y).val =ᵐ[Ptu (n+1)]
      (fun w ↦ WhiteHeatChainRecursion.chain p (fun s z ↦ p s z y) β (n+1) w t x) := by
  have he := WhiteHeatTensor.ofMemLp_ae μ (n+1) (FundamentalKernel.ordered p β t x y)
    (FundamentalWhiteTensor.memLp_ordered μ p β heat r C hr hr1 hC.le ub (n+1) t ht x y)
  exact he.trans (Eventually.of_forall (FundamentalKernel.ordered_eq_chain p β y (n+1) t x))

omit [P.IsComplete] in
theorem kernels_physical (s : ℝ) (hs : 0 < s) (z y : X) (k : ℕ) :
    WhiteHeatTensor.equivalence μ k (SK s hs z y k).val =ᵐ[Ptu k]
      (fun w ↦ WhiteHeatChainRecursion.chain p (fun t v ↦ p t v y) β k w s z) := by
  cases k with
  | zero => exact ChronologicalScalarKernel.scalarKernel_physical μ D basis (p s z y)
  | succ n => exact tensor_ae μ p heat β r dw c C hc hC hr hr1 hu D basis n s hs z y

theorem kernels_integral (s : ℝ) (hs : 0 < s) (z y : X) (k : ℕ) :
    GivenChronologicalCreation.orderedIntegral D basis k (SK s hs z y k) = I k s hs z y := by
  cases k with
  | zero =>
    have hz := FundamentalWhiteZero.integral_zero_ae μ p β heat r C hr hr1 hC.le ub D basis s hs z y
    change GivenChronologicalCreation.orderedIntegral D basis 0 (ChronologicalScalarKernel.scalarKernel D basis (p s z y)) = _
    rw [ChronologicalScalarKernel.ordered_scalar, ← HilbertWienerTransport.integral_zero]
    apply Lp.ext
    exact (HilbertWienerTransport.integral_zero_ae D basis (p s z y)).trans hz.symm
  | succ n =>
    rw [← GivenChronologicalCreation.integral_lift,GivenChronologicalCreation.integral_lift_multiple]
    change MultipleWienerIntegral.integral D basis (n+1) (O (n+1) s hs z y) = _
    have h : HilbertSymmetrization.projection (WhiteNoiseSpace.Space μ) (n+1)
        (O (n+1) s hs z y) = K (n+1) s hs z y := by apply Subtype.ext; rfl
    unfold FundamentalWhiteNorm.term
    rw [MultipleWienerIntegral.integral,ContinuousLinearMap.comp_apply,h]


omit [P.IsComplete] in
theorem physical_chain_sections (n : ℕ) (t : ℝ) (ht : 0 < t) (x y : X) :
    ∀ᵐ s ∂TemporalNoise.timeMeasure,
      (fun z : X × (Fin n → ℝ × X) ↦ if 0 < s ∧ s < t then β * p (t - s) x z.1 *
        WhiteHeatChainRecursion.chain p (fun t z ↦ p t z y) β n z.2 s z.1 else 0) =ᵐ[μ.prod (Ptu n)]
      (WhiteChronologicalRows.value μ D basis n (GivenChronologicalRows.row D basis n
        (J n t ht x y) s.toNNReal) : X × (Fin n → ℝ × X) → ℝ) := by
  have hs := WhitePhysicalRowSections.sections_of_tensor_ae μ D basis n
    (J n t ht x y) (tensor_ae μ p heat β r dw c C hc hC hr hr1 hu D basis n t ht x y)
  filter_upwards [hs] with s hs
  filter_upwards [hs] with z hz
  exact (WhiteHeatChronologicalRows.chain_lastSplit_symm p (fun a z ↦ p a z y) β n (s,z) t x).symm.trans hz
omit [P.IsComplete] [MetricSpace X] in
private theorem value_product_eq (n : ℕ) (w : GivenChronologicalRows.Value D basis n) :
    WhiteChronologicalRows.value μ D basis n w =
      ProductL2Tensor.equivalence μ (WhiteHeatChainMeasure.tuple μ n)
        (PAM.CompletedTensorMap.map (E := Lp ℝ 2 μ) (F := Lp ℝ 2 μ)
          (A := GivenChronologicalCreation.Kernel D basis n)
          (B := Lp ℝ 2 (WhiteHeatChainMeasure.tuple μ n))
          LinearIsometry.id (WhiteChronologicalRows.prior μ D basis n) w) := by
  refine Completion.induction_on w
    (isClosed_eq (WhiteChronologicalRows.value μ D basis n).continuous
      ((ProductL2Tensor.equivalence μ (WhiteHeatChainMeasure.tuple μ n)).continuous.comp
        (PAM.CompletedTensorMap.map (E := Lp ℝ 2 μ) (F := Lp ℝ 2 μ)
          (A := GivenChronologicalCreation.Kernel D basis n)
          (B := Lp ℝ 2 (WhiteHeatChainMeasure.tuple μ n))
          LinearIsometry.id (WhiteChronologicalRows.prior μ D basis n)).continuous)) ?_
  intro a
  induction a using TensorProduct.inductionOn with
  | tmul v h =>
    have hm := PAM.CompletedTensorMap.map_tmul
      (LinearIsometry.id : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ)
      (WhiteChronologicalRows.prior μ D basis n) v h
    have hR := congrArg (ProductL2Tensor.equivalence μ (WhiteHeatChainMeasure.tuple μ n)) hm
    have hP := ProductL2Tensor.equivalence_tmul μ (WhiteHeatChainMeasure.tuple μ n)
      v (WhiteChronologicalRows.prior μ D basis n h)
    have hv := WhiteChronologicalRows.value_tmul μ D basis n v h
    exact hv.trans (hR.trans hP).symm
  | add a b ha hb =>
    simpa only [Completion.coe_add, map_add] using congrArg₂ (· + ·) ha hb
omit [P.IsComplete] [MetricSpace X] in
private theorem prior_tensor_eq (n : ℕ) (h : GivenChronologicalCreation.Kernel D basis n) :
    WhiteChronologicalRows.prior μ D basis n h = WhiteHeatTensor.equivalence μ n h.val := by
  unfold WhiteChronologicalRows.prior
  rfl

omit [P.IsComplete] in
/-- The actual inside heat-row prior section is the heat factor times its original prior kernel. -/
theorem spatial_prior_inside (n : ℕ) (t : ℝ) (ht : 0 < t) (x x₀ : X) :
    ∀ᵐ s ∂TemporalNoise.timeMeasure, ∀ hs : 0 < s, ∀ _ : s < t,
      ∀ᵐ y ∂μ,
        WhiteSpatialPriorRows.sections μ
          (GivenChronologicalRows.row D basis n
            (J n t ht x x₀) s.toNNReal) y =
          (β * p (t - s) x y) • SK s hs y x₀ n := by
  have hRaw := physical_chain_sections μ p heat β r dw c C hc hC hr hr1 hu D basis n t ht x x₀
  filter_upwards [hRaw] with s hrow hs hst
  let w := GivenChronologicalRows.row D basis n
    (J n t ht x x₀) s.toNNReal
  have hsp := WhiteSpatialPriorRows.physical_sections μ D basis n w
  have hcs := Measure.ae_ae_eq_curry_of_prod hrow
  filter_upwards [hsp, hcs] with y hsp hrep
  apply (WhiteChronologicalRows.prior μ D basis n).injective
  apply Lp.ext
  have hk := kernels_physical μ p heat β r dw c C hc hC hr hr1 hu D basis s hs y x₀ n
  have hm := (WhiteChronologicalRows.prior μ D basis n).map_smul (β * p (t - s) x y) (SK s hs y x₀ n)
  filter_upwards [hsp, hrep, hk, Lp.coeFn_smul (β * p (t - s) x y)
    (WhiteChronologicalRows.prior μ D basis n (SK s hs y x₀ n))] with z hsp hrep hk hsm
  have hc' : (if 0 < s ∧ s < t then
      β * p (t - s) x y * WhiteHeatChainRecursion.chain p (fun a v ↦ p a v x₀) β n z s y else 0) =
      WhiteChronologicalRows.value μ D basis n w (y, z) := hrep
  have hh : (if 0 < s ∧ s < t then
      β * p (t - s) x y * WhiteHeatChainRecursion.chain p (fun a v ↦ p a v x₀) β n z s y else 0) =
      β * p (t - s) x y * WhiteHeatChainRecursion.chain p (fun a v ↦ p a v x₀) β n z s y := ite_eq_left ⟨hs, hst⟩
  have hraw := hh.symm.trans hc'
  have hv := congrArg (fun f : Lp ℝ 2 (μ.prod (Ptu n)) ↦ f (y, z))
    (value_product_eq μ D basis n w)
  calc
    _ = β * p (t - s) x y * WhiteHeatChainRecursion.chain p (fun a v ↦ p a v x₀) β n z s y := by
      exact hsp.symm.trans (hv.symm.trans hraw.symm)
    _ = (β * p (t - s) x y) * WhiteChronologicalRows.prior μ D basis n (SK s hs y x₀ n) z := by
      have hpv := congrArg (fun f : Lp ℝ 2 (Ptu n) ↦ f z)
        (prior_tensor_eq μ D basis n (SK s hs y x₀ n))
      exact congrArg (fun a : ℝ ↦ (β * p (t - s) x y) * a) (hk.symm.trans hpv.symm)
    _ = _ := by
      exact ((congrArg (fun f : Lp ℝ 2 (Ptu n) ↦ f z) hm).trans hsm).symm

/-- The actual inside coefficient class retains beta, the original heat factor and prior chaos. -/
theorem coefficient_inside (n : ℕ) (t : ℝ) (ht : 0 < t) (x x₀ : X) :
    ∀ᵐ s ∂TemporalNoise.timeMeasure, ∀ hs : 0 < s, ∀ _ : s < t,
      ∀ᵐ y ∂μ,
        GivenChronologicalCreation.orderedIntegral D basis n
          (WhiteSpatialPriorRows.sections μ (GivenChronologicalRows.row D basis n
            (J n t ht x x₀) s.toNNReal) y) =
          (β * p (t - s) x y) • I n s hs y x₀ := by
  filter_upwards [spatial_prior_inside μ p heat β r dw c C hc hC hr hr1 hu D basis n t ht x x₀] with s hσ hs hst
  filter_upwards [hσ hs hst] with y hσ
  exact (congrArg (GivenChronologicalCreation.orderedIntegral D basis n) hσ).trans
    (((GivenChronologicalCreation.orderedIntegral D basis n).map_smul (β * p (t - s) x y)
      (SK s hs y x₀ n)).trans
      (congrArg (fun v : Lp ℝ 2 P ↦ (β * p (t - s) x y) • v)
        (kernels_integral μ p heat β r dw c C hc hC hr hr1 hu D basis s hs y x₀ n)))
end BCCK.FundamentalWhiteRestartPrior

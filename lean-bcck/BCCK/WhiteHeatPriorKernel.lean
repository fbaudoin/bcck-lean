module
public import BCCK.WhiteSpatialPriorRows
public import BCCK.ChronologicalScalarKernel
public import BCCK.WhiteSourceChaosSum
/-! # Actual all-order original heat prior kernels and inside-row coefficients

The actual scalar zero kernel and proved positive ordered heat kernels give
one genuine all-order prior family. Its physical representatives and original
ordered integrals retain the literal chain and exact source chaos terms.
Actual full-value factor diagrams and prior-isometry injectivity identify the
inside-interval heat-row spatial prior section and its randomized coefficient.
No desired row identity, target density, or stochastic recursion is assumed.
-/

@[expose] public section
open MeasureTheory UniformSpace Set
open scoped ENNReal NNReal TensorProduct
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteHeatPriorKernel
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x, p t x x ≤ C * t ^ (-r))
  (hr : r < 1) (hC : 0 ≤ C) (β : ℝ)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ)
local notation "v₀" => HeatInitialProfile.value μ p u₀
local notation "P" => WhiteHeatChainMeasure.tuple μ

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω Q) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space (Lp ℝ 2 μ)))


/-- A genuine original chronological prior kernel at EVERY order, including scalar zero. -/
def kernels (s : ℝ) (hs : 0 < s) (y : X) :
    (k : ℕ) → GivenChronologicalCreation.Kernel D basis k
  | 0 => ChronologicalScalarKernel.scalarKernel D basis (v₀ s y)
  | n + 1 => WhiteHeatChronologicalRows.orderedKernel μ p hp hn hmass hsym hCK
      r C hu hr hC β u₀ h₀ hb D basis n s hs y

local notation "SK" => kernels μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis
local notation "Ksrc" => WhiteSourceChaosSum.kernels μ p hp hn hmass hsym hCK
  r C hu hr hC β u₀ h₀ hb

/-- Every actual prior retains the literal original all-order raw heat chain. -/
theorem kernels_physical (s : ℝ) (hs : 0 < s) (y : X) (k : ℕ) :
    WhiteHeatTensor.equivalence μ k (SK s hs y k).val =ᵐ[P k]
      (fun w ↦ WhiteHeatChainRecursion.chain p v₀ β k w s y) := by
  cases k with
  | zero => exact ChronologicalScalarKernel.scalarKernel_physical μ D basis (v₀ s y)
  | succ n =>
    exact WhiteHeatChronologicalRows.tensor_chain_ae μ p hp hn hmass hsym hCK
      r C hu hr hC β u₀ h₀ hb D basis n s hs y

variable [Q.IsComplete]

/-- Its original ordered integral is exactly the original source chaos term, all orders. -/
theorem kernels_integral (s : ℝ) (hs : 0 < s) (y : X) (k : ℕ) :
    GivenChronologicalCreation.orderedIntegral D basis k (SK s hs y k) =
      HilbertWienerTransport.integral D basis k (Ksrc s hs y k) := by
  cases k with
  | zero =>
    exact (ChronologicalScalarKernel.ordered_scalar D basis (v₀ s y)).trans
      (HilbertWienerTransport.integral_zero D basis (v₀ s y)).symm
  | succ n =>
    exact (GivenChronologicalCreation.integral_lift D basis n (SK s hs y (n + 1))).symm.trans
      (WhiteHeatChronologicalRows.integral_lift_kernel μ p hp hn hmass hsym hCK
        r C hu hr hC β u₀ h₀ hb D basis n s hs y)
omit [Q.IsComplete] in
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
omit [Q.IsComplete] in
private theorem prior_tensor_eq (n : ℕ) (h : GivenChronologicalCreation.Kernel D basis n) :
    WhiteChronologicalRows.prior μ D basis n h = WhiteHeatTensor.equivalence μ n h.val := by
  unfold WhiteChronologicalRows.prior
  rfl

omit [Q.IsComplete] in
/-- The actual inside heat-row prior section is the heat factor times its original prior kernel. -/
theorem spatial_prior_inside (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X) :
    ∀ᵐ s ∂TemporalNoise.timeMeasure, ∀ hs : 0 < s, ∀ _ : s < t,
      ∀ᵐ y ∂μ,
        WhiteSpatialPriorRows.sections μ
          (GivenChronologicalRows.row D basis n
            (WhiteHeatChronologicalRows.orderedKernel μ p hp hn hmass hsym hCK
              r C hu hr hC β u₀ h₀ hb D basis n t ht x) s.toNNReal) y =
          (β * p (t - s) x y) • SK s hs y n := by
  have hc := WhiteHeatChronologicalRows.physical_chain_sections μ p hp hn hmass hsym hCK
    r C hu hr hC β u₀ h₀ hb D basis n t ht x
  filter_upwards [hc] with s hc hs hst
  let w := GivenChronologicalRows.row D basis n
    (WhiteHeatChronologicalRows.orderedKernel μ p hp hn hmass hsym hCK
      r C hu hr hC β u₀ h₀ hb D basis n t ht x) s.toNNReal
  have hsp := WhiteSpatialPriorRows.physical_sections μ D basis n w
  have hcs := Measure.ae_ae_eq_curry_of_prod hc
  filter_upwards [hsp, hcs] with y hsp hc
  apply (WhiteChronologicalRows.prior μ D basis n).injective
  apply Lp.ext
  have hk := kernels_physical μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb
    D basis s hs y n
  have hm := (WhiteChronologicalRows.prior μ D basis n).map_smul (β * p (t - s) x y) (SK s hs y n)
  filter_upwards [hsp, hc, hk, Lp.coeFn_smul (β * p (t - s) x y)
    (WhiteChronologicalRows.prior μ D basis n (SK s hs y n))] with z hsp hc hk hsm
  have hc' : (if 0 < s ∧ s < t then
      β * p (t - s) x y * WhiteHeatChainRecursion.chain p v₀ β n z s y else 0) =
      WhiteChronologicalRows.value μ D basis n w (y, z) := hc
  have hh : (if 0 < s ∧ s < t then
      β * p (t - s) x y * WhiteHeatChainRecursion.chain p v₀ β n z s y else 0) =
      β * p (t - s) x y * WhiteHeatChainRecursion.chain p v₀ β n z s y := ite_eq_left ⟨hs, hst⟩
  have hraw := hh.symm.trans hc'
  have hv := congrArg (fun f : Lp ℝ 2 (μ.prod (P n)) ↦ f (y, z))
    (value_product_eq μ D basis n w)
  calc
    _ = β * p (t - s) x y * WhiteHeatChainRecursion.chain p v₀ β n z s y := by
      exact hsp.symm.trans (hv.symm.trans hraw.symm)
    _ = (β * p (t - s) x y) * WhiteChronologicalRows.prior μ D basis n (SK s hs y n) z := by
      have hpv := congrArg (fun f : Lp ℝ 2 (P n) ↦ f z)
        (prior_tensor_eq μ D basis n (SK s hs y n))
      exact congrArg (fun a : ℝ ↦ (β * p (t - s) x y) * a) (hk.symm.trans hpv.symm)
    _ = _ := by
      exact ((congrArg (fun f : Lp ℝ 2 (P n) ↦ f z) hm).trans hsm).symm

/-- The actual inside coefficient class retains beta, the original heat factor and prior chaos. -/
theorem coefficient_inside (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X) :
    ∀ᵐ s ∂TemporalNoise.timeMeasure, ∀ hs : 0 < s, ∀ _ : s < t,
      ∀ᵐ y ∂μ,
        GivenChronologicalCreation.orderedIntegral D basis n
          (WhiteSpatialPriorRows.sections μ (GivenChronologicalRows.row D basis n
            (WhiteHeatChronologicalRows.orderedKernel μ p hp hn hmass hsym hCK
              r C hu hr hC β u₀ h₀ hb D basis n t ht x) s.toNNReal) y) =
          (β * p (t - s) x y) • HilbertWienerTransport.integral D basis n (Ksrc s hs y n) := by
  filter_upwards [spatial_prior_inside μ p hp hn hmass hsym hCK r C hu hr hC
    β u₀ h₀ hb D basis n t ht x] with s hσ hs hst
  filter_upwards [hσ hs hst] with y hσ
  exact (congrArg (GivenChronologicalCreation.orderedIntegral D basis n) hσ).trans
    (((GivenChronologicalCreation.orderedIntegral D basis n).map_smul (β * p (t - s) x y)
      (SK s hs y n)).trans
      (congrArg (fun v : Lp ℝ 2 Q ↦ (β * p (t - s) x y) • v)
        (kernels_integral μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis s hs y n)))
end BCCK.WhiteHeatPriorKernel

module
public import BCCK.FundamentalColoredTensor
public import BCCK.FundamentalWhiteTensor
public import BCCK.WhiteSeparatedTensor
public import BCCK.TemporalWindowTensor

/-! # Literal strict all-slot support of the original endpoint kernels -/

@[expose] public section
open Set MeasureTheory Filter
open scoped ENNReal TensorProduct
noncomputable section
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.FundamentalWindowSupport
open PAM.OrderedWienerTensor

variable {X : Type*} (p : ℝ → X → X → ℝ) (β : ℝ)

/-- The one-tape chronological cutoff gives zero if any original slot is out of range. -/
theorem ordered_zero (n : ℕ) (T : ℝ) (x y : X) (a : Fin n → ℝ) (b : Fin n → X)
    (h : a ∉ TemporalWindowTensor.window (Ioo 0 T) n) :
    FundamentalKernel.ordered p β T x y (fun i ↦ (a i,b i)) = 0 := by
  classical
  unfold FundamentalKernel.ordered
  exact ite_eq_right (fun hc ↦ h hc.2)

/-- Arbitrary permutation of an actual outside slot leaves some slot outside. -/
theorem permute_outside (n : ℕ) (T : ℝ) (a : Fin n → ℝ)
    (h : a ∉ TemporalWindowTensor.window (Ioo 0 T) n) (q : Equiv.Perm (Fin n)) :
    a ∘ q ∉ TemporalWindowTensor.window (Ioo 0 T) n :=
  fun hq ↦ h (fun i ↦ by simpa only [Function.comp_apply,q.apply_symm_apply] using hq (q.symm i))

/-- The literal white factorial average has full strict time-vector support. -/
theorem whiteAverage_zero (n : ℕ) (T : ℝ) (x y : X) (a : Fin n → ℝ) (b : Fin n → X)
    (h : a ∉ TemporalWindowTensor.window (Ioo 0 T) n) :
    WhiteTensorAveraging.scalarAverage n (FundamentalKernel.ordered p β T x y)
      (fun i ↦ (a i,b i)) = 0 := by
  classical
  unfold WhiteTensorAveraging.scalarAverage
  have hsum : (∑ q : Equiv.Perm (Fin n), FundamentalKernel.ordered p β T x y
      ((fun i ↦ (a i,b i)) ∘ q)) = 0 :=
    Finset.sum_eq_zero (fun q _ ↦ ordered_zero p β n T x y (a ∘ q) (b ∘ q)
      (permute_outside n T a h q))
  rw [hsum,mul_zero]

/-- The literal colored factorial average has the same strict time-vector support. -/
theorem coloredAverage_zero (n : ℕ) (T : ℝ) (x y : X) (a : Fin n → ℝ) (b : Fin n → X)
    (h : a ∉ TemporalWindowTensor.window (Ioo 0 T) n) :
    FiniteJointCovariance.scalarAverage n (FundamentalColoredTensor.raw p β n T x y) (a,b) = 0 := by
  classical
  unfold FiniteJointCovariance.scalarAverage
  simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,FiniteJointCovariance.slotPermute]
  rw [Finset.sum_eq_zero (fun q _ ↦ by
    change WhiteHeatChainRecursion.chain p (fun t z ↦ p t z y) β n
      (fun i ↦ ((a ∘ q) i,(b ∘ q) i)) T x = 0
    rw [← FundamentalKernel.ordered_eq_chain p β y]
    exact ordered_zero p β n T x y (a ∘ q) (b ∘ q) (permute_outside n T a h q)),mul_zero]

variable [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (heat : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hC : 0 ≤ C) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
local notation "TM" => PositiveTimePiL2Equivalence.realMeasure

/-- The original white realized temporal tensor vanishes off the full strict window. -/
theorem white_sections (hr : 0 ≤ r) (hr1 : r < 1) (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :
    ∀ᵐ a ∂TM n, a ∉ TemporalWindowTensor.window (Ioo 0 T) n →
      TemporalTensorRealization.equivalence (Lp ℝ 2 μ) n
        (FundamentalWhiteTensor.kernel μ p β heat r C hr hr1 hC hu n T hT x y).val a = 0 := by
  let f := (FundamentalWhiteTensor.kernel μ p β heat r C hr hr1 hC hu n T hT x y).val
  have h := ((WhiteTupleMeasureSplit.measurePreserving_split μ n).symm
    (WhiteTupleMeasureSplit.split (X := X) n)).quasiMeasurePreserving.ae_eq_comp
    (FundamentalWhiteTensor.kernel_ae μ p β heat r C hr hr1 hC hu n T hT x y)
  have hF := (WhiteSeparatedTensor.fromTuple_ae μ n (WhiteHeatTensor.equivalence μ n f)).trans h
  rw [← WhiteSeparatedTensor.separated_eq_fromTuple] at hF
  have hs := Measure.ae_ae_of_ae_prod hF
  filter_upwards [hs,WhiteSeparatedTensor.separated_sections μ n f] with a ha hR hOut
  apply (FiniteProductL2Tensor.equivalence μ n).injective
  rw [map_zero]
  apply Lp.ext
  filter_upwards [ha,hR,Lp.coeFn_zero ℝ 2 (FiniteProductL2Tensor.tupleMeasure μ n)] with b hb hRb h0
  exact hRb.symm.trans (hb.trans ((whiteAverage_zero p β n T x y a b hOut).trans h0.symm))

variable (γ : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hD : 0 < 1+2*γ-r)
local notation "K" => RieszKernel.kernel γ p
local notation "hK" => RieszKernel.measurable γ p heat.measurable
local notation "Cut" => RieszProductCutoffs.admissible_cutoff μ p heat.measurable heat.nonneg
  heat.mass r C hu heat.symmetric heat.chapman γ hγ h2γr
local notation "E" => FiniteCovarianceTensor.ofTest μ hK (spanningSets μ)
  (measurableSet_spanningSets μ) Cut (RieszProductCutoffs.eventually_mem_cutoff μ)
local notation "G" => FundamentalColoredTensor.kernel μ p β heat.measurable heat.nonneg heat.mass
  heat.symmetric heat.chapman γ r C hγ h2γr hC hD hu
local notation "O" => FundamentalColoredTensor.orderedTest μ p β heat.measurable heat.nonneg heat.mass
  heat.symmetric heat.chapman γ r C hγ h2γr hC hD hu

/-- The original colored realized temporal tensor vanishes without a point-delta assumption. -/
theorem colored_sections (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :
    ∀ᵐ a ∂TM n, a ∉ TemporalWindowTensor.window (Ioo 0 T) n →
      TemporalTensorRealization.equivalence (RieszSobolev.Sobolev μ γ p heat.measurable) n
        (G n T hT x y).val a = 0 := by
  let f := CovarianceTemporalTests.averageTest μ hK n (O n T hT x y)
  rw [FundamentalColoredTensor.kernel_val]
  have h := CovarianceTemporalTests.temporal_sections μ hK (spanningSets μ)
    (measurableSet_spanningSets μ) Cut (RieszProductCutoffs.eventually_mem_cutoff μ) n f
  filter_upwards [h] with a ha hOut
  obtain ⟨ha,hval⟩ := ha
  let u : AdmissibleTests.space (FiniteProductL2Tensor.tupleMeasure μ n)
      (FiniteFactorKernel.measurable_kernel hK n) := ⟨fun b ↦ (f : (Fin n → ℝ) × (Fin n → X) → ℝ) (a,b),ha⟩
  have hu0 : u = 0 := by
    apply Subtype.ext
    funext b
    exact (CovarianceTemporalTests.averageTest_apply μ hK n (O n T hT x y) a b).trans
      (coloredAverage_zero p β n T x y a b hOut)
  have hu' : E n u = 0 :=
    (congrArg (E n) hu0).trans (by simp only [FiniteCovarianceTensor.ofTest,map_zero])
  have he := hval.trans hu'
  simp only [RieszSobolev.Sobolev,RieszSobolev.transform] at ⊢
  dsimp only [f] at he
  convert he using 1
end BCCK.FundamentalWindowSupport

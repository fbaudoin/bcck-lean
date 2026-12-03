module

public import BCCK.RieszSmoothedPath
public import BCCK.ColoredHeatKernel
public import BCCK.WickObservationComparison

/-! # The original finite colored path averages are literal shifted heat chains -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace BCCK.RieszWickChainComparison

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (u₀ : X → ℝ) (h₀n : 0 ≤ᵐ[μ] u₀) (β : ℝ) (hβ : 0 ≤ β)
local notation "I" => HeatInitialProfile.value μ p u₀

include k h₀n hβ in
omit [SigmaFinite μ] in
theorem chain_nonneg (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X) (w : Fin n → ℝ × X) :
    0 ≤ WhiteHeatChainRecursion.chain p I β n w t x := by
  induction n generalizing t x with
  | zero =>
    rw [WhiteHeatChainRecursion.chain, HeatInitialProfile.value, ite_eq_left ht, HeatSpatialSmoothing.average]
    exact integral_nonneg_of_ae (h₀n.mono (fun y hy ↦ mul_nonneg (k.nonneg t ht x y) hy))
  | succ n ih =>
    rw [WhiteHeatChainRecursion.chain]
    split_ifs with hc
    · exact mul_nonneg (mul_nonneg hβ (k.nonneg _ (sub_pos.mpr hc.2) _ _))
        (ih _ hc.1 _ _)
    · exact le_rfl

include k h₀n hβ in
omit [SigmaFinite μ] in
theorem raw_nonneg (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X)
    (s : Fin (n+1) → ℝ) (y : Fin (n+1) → X) :
    0 ≤ ColoredHeatKernel.rawKernel μ p u₀ β n t x (s,y) := by
  change 0 ≤ HeatChaosKernel.kernel p I β n s y t x
  rw [HeatChaosKernel.kernel_sorted, ← WhiteHeatChainRecursion.chain_eq_ordered p I β n
    (fun i ↦ ((s ∘ Tuple.sort s) i, (y ∘ Tuple.sort s) i)) t x]
  exact mul_nonneg (by positivity) (chain_nonneg μ p k u₀ h₀n β hβ (n+1) t ht x _)

variable {A : Type*} [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]
  [mA : MeasurableSpace A]
  (hp : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1})
  (r C : ℝ) (hC : 0 ≤ C) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : γ < r)
  (P : X → Measure A) [∀ x, IsProbabilityMeasure (P x)]
  (B : ℝ≥0 → A → X) (hB : ∀ t, Measurable (B t))
  (hlaw : ∀ t : ℝ≥0, 0 < t → ∀ x, ∀ E : Set X, MeasurableSet E →
    (P x).real (B t ⁻¹' E) = ∫ y in E, p t x y ∂μ)
  (ℱ : Filtration ℝ≥0 mA) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
  (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ)
  (T : ℝ≥0) (hT : 0 < T) (ε : ℝ) (hε : 0 < ε) (x : X)
  (hstart : ∀ᵐ a ∂P x, B 0 a = x)

local notation "G" => fun x y ↦ ENNReal.toReal (RieszHeatConvolution.shifted γ p ε x y)
local notation "SK" => FiniteFactorKernel.kernel (K := RieszHeatConvolution.shifted γ p ε)
local notation "M" => FiniteProductL2Tensor.tupleMeasure μ
local notation "F" => ColoredHeatKernel.rawKernel μ p u₀ β

include hp in
omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [SigmaFinite μ] in
theorem continuous_positive :
    Continuous (fun q : {t : ℝ // 0 < t} × (X × X) ↦ p q.1 q.2.1 q.2.2) := by
  apply hp.comp_continuous (continuous_subtype_val.prodMap continuous_id)
  exact fun q ↦ q.1.property

include k hp hC hu hγ hγr hB hlaw hadapt hsmp h₀ h₀n hb hT hε hstart in
theorem coefficient_eq (n : ℕ) (s : Fin (n+1) → ℝ) (y : Fin (n+1) → X)
    (hs : Function.Injective s) :
    (∫ a, (u₀ (B T a) * ((n+1).factorial : ℝ)⁻¹) *
      ∏ i, β * RieszSmoothedPath.shiftedRaw p γ B T ε (a,(s i,y i)) ∂P x) =
      ∫ z, (SK (n+1) y z).toReal * F n T x (s,z) ∂M (n+1) := by
  have hG (y : X) : Continuous (G y) := by
    have hcov := RieszHeatRowsJointContinuity.continuous_covariance p k.measurable k.nonneg
      (continuous_positive p hp) r C hC hu γ hγ hγr
    have h := hcov.comp (show Continuous (fun z : X ↦
      ((⟨ε,hε⟩ : {t : ℝ // 0 < t}), (y,z))) by fun_prop)
    simpa only [Function.comp_def, RieszHeatRowsJointContinuity.covariance,
      RieszHeatRows.shifted_toReal p k.measurable k.nonneg r C hu γ hγ hγr hC ε hε] using h
  let c := (Real.Gamma γ)⁻¹ * ((C * ε ^ (-r)) / γ + C / (r - γ))
  have hbound (y z : X) : G y z ≤ c := by
    have h := (RieszHeatConvolution.shifted_bound p k.measurable k.nonneg γ r C hγ hγr hC
      hu ε hε y z).2
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h
  have he := WickObservationComparison.eq_of_injective μ p k P B hB hp hlaw ℱ hadapt hsmp
    u₀ h₀ hb h₀n β T hT G hG (fun _ _ ↦ ENNReal.toReal_nonneg) c hbound x hstart n s y hs
  simpa only [WickObservationComparison.path, RieszSmoothedPath.shiftedRaw,
    FiniteFactorKernel.kernel_product, ENNReal.toReal_prod, FiniteSpatialHeatProduct.kernel,
    ColoredHeatKernel.rawKernel] using he

end BCCK.RieszWickChainComparison

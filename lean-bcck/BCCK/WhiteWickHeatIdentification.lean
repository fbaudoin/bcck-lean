module

public import BCCK.WhiteWickChainComparison
public import BCCK.WhiteRegularizedTuple
public import BCCK.WhitePhysicalHeatSmoothing
public import BCCK.WhiteHeatChaosSmoothing

/-! # The actual original white Wick path average is the heat-smoothed chaos sum -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
namespace BCCK.WhiteWickHeatIdentification

variable {X A Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mA : MeasurableSpace A] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] [IsSeparable (TemporalNoise.timeMeasure.prod μ)]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  (P : X → Measure A) [∀ x, IsProbabilityMeasure (P x)]
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hlaw : ∀ t : ℝ≥0, 0 < t → ∀ x, ∀ E : Set X, MeasurableSet E →
    (P x).real (B t ⁻¹' E) = ∫ y in E, p t x y ∂μ)
  (ℱ : Filtration ℝ≥0 mA) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (hr : r < 1) (hC : 0 ≤ C) (β : ℝ)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (h₀n : 0 ≤ᵐ[μ] u₀)
  (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X)
  (hstart : ∀ᵐ ω ∂P x, B 0 ω = x)
  (ε : ℝ≥0) (hε : 0 < ε)
local notation "εpos" => NNReal.coe_pos.mpr hε
local notation "Tpos" => NNReal.coe_pos.mp hT
local notation "uinit" => HeatInitialProfile.value μ p u₀
local notation "d" => fun t ht x ↦ hu t ht x x
local notation "K" => WhiteSourceChaosSum.kernels μ p k.measurable k.nonneg k.mass
  k.symmetric k.chapman r C d hr hC β u₀ h₀ hb (T : ℝ) hT x
local notation "G" => WhiteRegularizedWick.kernel μ p k (P x) B hB r C hC d T hT ε εpos u₀ β
local notation "S" => WhiteHeatSmoothing.symmetric μ p s ε
local notation "BT" => hB.comp (measurable_const.prodMk measurable_id)
local notation "LT" => hlaw T Tpos x
local notation "PX" => FiniteProductL2Tensor.tupleMeasure μ
local notation "TM" => PositiveTimePiL2Equivalence.realMeasure
local notation "R" => WhiteSeparatedTensor.separated μ

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]
  [IsSeparable (TemporalNoise.timeMeasure.prod μ)] in
theorem original_spatial :
    s.operator ε = HeatL2Operator.atTime μ p k.measurable k.nonneg k.mass k.symmetric r C hu
      ε εpos := by
  apply ContinuousLinearMap.ext
  intro u
  exact Lp.ext ((s.kernel ε hε u).trans
    (HeatL2Operator.atTime_ae μ p k.measurable k.nonneg k.mass k.symmetric r C hu ε εpos u).symm)

include hp hlaw hadapt hsmp h₀n hstart in
theorem positive_order (n : ℕ) : G (n+1) = S (n+1) (K (n+1)) := by
  let m := n + 1
  let W := WhiteHeatTensor.equivalence μ m
  let J := WhiteTupleMeasureSplit.split (X := X) m
  have hmp := ((WhiteTupleMeasureSplit.measurePreserving_split μ m).symm J).quasiMeasurePreserving
  let raw : (Fin m → ℝ) × (Fin m → X) → ℝ := fun q ↦
    HeatChaosKernel.kernel p uinit β n q.1 q.2 T x
  have hK := hmp.ae_eq_comp (WhiteHeatKernelSource.kernelTensor_ae μ p k.measurable k.nonneg
    k.mass k.symmetric k.chapman r C d hr hC β u₀ h₀ hb n T hT x)
  have hRaw : R m (K m).val =ᵐ[(TM m).prod (PX m)] raw := by
    rw [WhiteSeparatedTensor.separated_eq_fromTuple]
    exact (WhiteSeparatedTensor.fromTuple_ae μ m (W (K m).val)).trans hK
  have hG := hmp.ae_eq_comp
    (WhiteRegularizedTuple.kernel_ae μ p k (P x) B hB r C hC d T hT ε εpos x LT u₀ h₀ hb β m)
  have hPath : R m (G m).val =ᵐ[(TM m).prod (PX m)]
      fun q ↦ ∫ a, (u₀ (B T a) * (m.factorial : ℝ)⁻¹) *
        ∏ i, β * WhiteSmoothedPath.raw p B T ε (a,(q.1 i,q.2 i)) ∂P x := by
    rw [WhiteSeparatedTensor.separated_eq_fromTuple]
    exact (WhiteSeparatedTensor.fromTuple_ae μ m (W (G m).val)).trans hG
  have hphys := WhitePhysicalHeatSmoothing.physical_raw_ae μ (p ε)
    (k.measurable.comp (measurable_const.prodMk measurable_id))
    (k.nonneg ε εpos) (k.mass ε εpos) (k.symmetric ε) (C * (ε : ℝ) ^ (-r))
    (hu ε εpos) m (K m).val raw hRaw
  have hs : (S m (K m)).val =
      WhitePhysicalHeatSmoothing.operator μ (p ε)
        (k.measurable.comp (measurable_const.prodMk measurable_id))
        (k.nonneg ε εpos) (k.mass ε εpos) (k.symmetric ε) (C * (ε : ℝ) ^ (-r))
        (hu ε εpos) m (K m).val := by
    change TensorContractionPower.operator (TemporalContractionLift.operator (s.operator ε))
      m (K m).val = _
    rw [original_spatial μ p k s r C hu ε hε]
    rfl
  rw [← hs] at hphys
  apply Subtype.ext
  apply (R m).injective
  apply Lp.ext
  apply (Measure.ae_prod_iff_ae_ae (p := fun q ↦ R m (G m).val q = R m (S m (K m)).val q)
    (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable (Lp.stronglyMeasurable _).measurable)).mpr
  filter_upwards [Measure.ae_ae_eq_curry_of_prod hPath, hphys,
    WhiteTupleMeasureSplit.ae_distinct_separated_times m] with a hpath hsm ha
  filter_upwards [hpath, hsm] with y hy hz
  exact hy.trans ((WhiteWickChainComparison.eq_of_injective μ p k P B (fun t ↦ BT) hp hlaw
    ℱ hadapt hsmp u₀ h₀ hb h₀n β T Tpos ε hε _ (hu ε εpos) x hstart n a y ha).trans hz.symm)

set_option maxHeartbeats 650000 in
include hlaw in
omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]
  [IsSeparable (TemporalNoise.timeMeasure.prod μ)] in
theorem zero_order : G 0 = S 0 (K 0) := by
  let V := PAM.OrderedWienerFull.scalarKernel (WhiteNoiseSpace.Space μ) 1
  let L : ℝ →L[ℝ] HilbertWienerTransport.Kernel (Lp ℝ 2 μ) 0 :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight V
  have hi : Integrable (u₀ ∘ B T) (P x) :=
    (WhiteRegularizedWick.memLp_initial μ p k (P x) B hB T hT x LT u₀ h₀ hb).integrable
      (by simp)
  have hmean : (∫ a, (u₀ ∘ B T) a ∂P x) = uinit T x := by
    rw [HeatInitialProfile.value, ite_eq_left hT, HeatSpatialSmoothing.average]
    exact HeatTransitionExpectation.expectation μ (P x) (B T) BT (p T)
      (k.measurable.comp (measurable_const.prodMk measurable_id)) (k.nonneg T hT) x LT u₀ h₀
  have hfix : S 0 (K 0) =
      PAM.OrderedWienerFull.scalarKernel (WhiteNoiseSpace.Space μ) (uinit T x) := by
    apply Subtype.ext
    change TensorContractionPower.operator (ContinuousLinearMap.id ℝ (WhiteNoiseSpace.Space μ))
      0 (K 0).val = (K 0).val
    rw [TensorContractionPower.operator_id, ContinuousLinearMap.id_apply]
  rw [hfix, HilbertWienerTransport.scalarKernel_smul, ← hmean]
  change G 0 = L (∫ a, (u₀ ∘ B T) a ∂P x)
  rw [← L.integral_comp_comm hi]
  unfold WhiteRegularizedWick.kernel GivenWickKernelAverage.kernel
  apply integral_congr_ae
  apply Eventually.of_forall
  intro a
  simp only [GivenWickKernelAverage.weighted, Nat.factorial_zero, Nat.cast_one, inv_one, mul_one,
    PAM.WienerDiagonalTensor.diagonal_zero]
  rfl

end BCCK.WhiteWickHeatIdentification

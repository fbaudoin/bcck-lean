module

public import BCCK.RieszRegularizedWick
public import BCCK.GivenWickScalarKernel
public import BCCK.RieszPhysicalHeatSmoothing
public import BCCK.RieszWickChainComparison
public import BCCK.FiniteRieszHeatPotential
public import BCCK.ColoredHeatKernelSymmetry

/-! # Literal positive-order colored Wick kernels equal the smoothed source tensors -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace BCCK.RieszWickHeatIdentification

variable {X A : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mA : MeasurableSpace A]
  (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (hp : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1})
  (r C : ℝ) (hC : 0 ≤ C) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2 * γ < r) (hD : 0 < 1 + 2 * γ - r)
  (P : X → Measure A) [∀ x, IsProbabilityMeasure (P x)]
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (hlaw : ∀ t : ℝ≥0, 0 < t → ∀ x, ∀ E : Set X, MeasurableSet E →
    (P x).real (B t ⁻¹' E) = ∫ y in E, p t x y ∂μ)
  (ℱ : Filtration ℝ≥0 mA) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (h₀n : 0 ≤ᵐ[μ] u₀)
  (β : ℝ) (hβ : 0 ≤ β) (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X)
  (ε : ℝ≥0) (hε : 0 < ε) (hstart : ∀ᵐ a ∂P x, B 0 a = x)

local notation "dt" => TemporalNoise.timeMeasure
local notation "επ" => NNReal.coe_pos.mpr hε
local notation "Tπ" => NNReal.coe_pos.mp hT
local notation "hcont" => RieszWickChainComparison.continuous_positive p hp
local notation "H" => RieszSobolev.Sobolev μ γ p k.measurable
local notation "J" => RieszSobolev.realization μ γ p k.measurable
local notation "W" => IsometricChronologicalRows.physical μ J
local notation "R" => IsometricTemporalSeparation.separated μ J
local notation "TM" => PositiveTimePiL2Equivalence.realMeasure
local notation "PX" => FiniteProductL2Tensor.tupleMeasure μ
local notation "O" => RieszHeatSmoothing.symmetric μ γ p k r C hu ε
local notation "HR" => RieszPhysicalHeatSmoothing.operator μ γ p k r C hu ε
local notation "RK" => RieszKernel.kernel γ p
local notation "hRK" => RieszKernel.measurable γ p k.measurable
local notation "FK" => FiniteFactorKernel.kernel (K := RK)
local notation "hFK" => FiniteFactorKernel.measurable_kernel hRK
local notation "G" => RieszRegularizedWick.kernel μ p k hcont (P x) B hB r C hC hu
  γ hγ hγr T ε επ u₀ β
local notation "S" => ColoredHeatKernelSymmetry.symmetricKernel μ p k.measurable k.nonneg
  k.mass k.symmetric k.chapman r C hu γ hγ hγr hC hD u₀ h₀ hb β
local notation "U" => ColoredHeatKernel.rawKernel μ p u₀ β
local notation "Cut" => RieszProductCutoffs.admissible_cutoff μ p k.measurable k.nonneg k.mass
  r C hu k.symmetric k.chapman γ hγ hγr

set_option maxHeartbeats 800000 in
include hlaw hadapt hsmp h₀n hβ hstart in
theorem positive_order (n : ℕ) : G (n+1) = O (n+1) (S n T hT x) := by
  let : IsSeparable ((dt).prod μ) := inferInstance
  let m := n+1
  let Q := (S n T hT x).val
  let Φ := U n T x
  have hm := ColoredHeatKernel.kernel_mem μ p k.measurable k.nonneg k.mass k.symmetric
    k.chapman r C hu γ hγ hγr hC hD u₀ h₀ hb β n T hT x
  have ha : ∀ᵐ a ∂TM m, AdmissibleTests.Admissible (PX m) (FK m) (fun y ↦ Φ (a,y)) := by
    filter_upwards [CovarianceTemporalTensor.ofEnergy_sections μ hRK (spanningSets μ)
      (measurableSet_spanningSets μ) Cut (RieszProductCutoffs.eventually_mem_cutoff μ)
        m Φ hm.1 hm.2] with a ha
    exact ha.choose
  have hv := AdmissibleJointFields.memLp_physical (TM m) (PX m) (hFK m) hm.1 hm.2
  have hQ : Q = RieszPhysicalHeatSmoothing.ofPotential μ γ p k r C hu hγ hγr m Φ hv := rfl
  have hs := RieszPhysicalHeatSmoothing.physical_ofPotential_ae μ γ p k r C hu hγ hγr ε hε
    m Φ hv ha
  have hi := RieszPhysicalHeatSmoothing.potential_heat_integrable μ γ p k r C hu hγ hγr ε hε
    m Φ hv ha
  rw [← hQ] at hs
  have hg := RieszRegularizedWick.kernel_ae μ p k hcont (P x) B hB r C hC hu γ hγ hγr
    T hT ε επ x (hlaw T Tπ x) u₀ h₀ hb β m
  let L := WhiteTupleMeasureSplit.split (X := X) m
  have hmp := ((WhiteTupleMeasureSplit.measurePreserving_split μ m).symm L).quasiMeasurePreserving
  have hG : R m (G m).val =ᵐ[(TM m).prod (PX m)]
      fun q ↦ ∫ a, (u₀ (B T a) * (m.factorial : ℝ)⁻¹) *
        ∏ i, β * RieszSmoothedPath.shiftedRaw p γ B T ε (a,(q.1 i,q.2 i)) ∂P x := by
    rw [IsometricTemporalSeparation.separated_eq_fromTuple]
    exact (IsometricTemporalSeparation.fromTuple_ae μ m (W m (G m).val)).trans (hmp.ae_eq_comp hg)
  apply Subtype.ext
  apply (R m).injective
  apply Lp.ext
  change R m (G m).val =ᵐ[(TM m).prod (PX m)] R m (HR m Q)
  apply (Measure.ae_prod_iff_ae_ae (p := fun q ↦ R m (G m).val q = R m (HR m Q) q)
    (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable (Lp.stronglyMeasurable _).measurable)).mpr
  filter_upwards [Measure.ae_ae_eq_curry_of_prod hG, hs, ha, hi,
    WhiteTupleMeasureSplit.ae_distinct_separated_times m] with a hG hs ha hi hinj
  filter_upwards [hG, hs] with y hy he
  have hn (z : Fin m → X) : 0 ≤ Φ (a,z) :=
    RieszWickChainComparison.raw_nonneg μ p k u₀ h₀n β hβ n T hT x a z
  have hf := FiniteRieszHeatPotential.eq_shifted μ p γ k ε επ m (fun z ↦ Φ (a,z)) ha hn y (hi y)
  have hpath := RieszWickChainComparison.coefficient_eq μ p k u₀ h₀n β hp r C hC hu γ hγ
    (by linarith) P B (fun t ↦ hB.comp (measurable_const.prodMk measurable_id)) hlaw ℱ
    hadapt hsmp h₀ hb T Tπ ε επ x hstart n a y hinj
  exact hy.trans (hpath.trans (hf.2.symm.trans he.symm))

set_option maxHeartbeats 1000000 in
include hlaw hT h₀ hb in
theorem zero_order :
    G 0 = O 0 (PAM.OrderedWienerFull.scalarKernel (TemporalNoise.Space H)
      (HeatInitialProfile.value μ p u₀ T x)) := by
  have hmeas : Measurable (B T) := hB.comp (measurable_const.prodMk measurable_id)
  have hmem := WhiteRegularizedWick.memLp_initial μ p k (P x) B hB T hT x
    (hlaw T Tπ x) u₀ h₀ hb
  have hi : Integrable (u₀ ∘ B T) (P x) := hmem.integrable (by simp)
  have hmean : (∫ a, (u₀ ∘ B T) a ∂P x) = HeatInitialProfile.value μ p u₀ T x := by
    rw [HeatInitialProfile.value, ite_eq_left hT, HeatSpatialSmoothing.average]
    exact HeatTransitionExpectation.expectation μ (P x) (B T) hmeas (p T)
      (k.measurable.comp (measurable_const.prodMk measurable_id)) (k.nonneg T hT) x (hlaw T Tπ x) u₀ h₀
  have hfix (z : ℝ) : O 0 (PAM.OrderedWienerFull.scalarKernel (TemporalNoise.Space H) z) =
      PAM.OrderedWienerFull.scalarKernel (TemporalNoise.Space H) z := by
    apply Subtype.ext
    change TensorContractionPower.operator (ContinuousLinearMap.id ℝ (TemporalNoise.Space H))
      0 (PAM.OrderedWienerFull.scalarKernel (TemporalNoise.Space H) z).val = _
    rw [TensorContractionPower.operator_id, ContinuousLinearMap.id_apply]
  rw [hfix, ← hmean]
  unfold RieszRegularizedWick.kernel
  exact GivenWickScalarKernel.kernel_zero (P x) _ _ hi

end BCCK.RieszWickHeatIdentification

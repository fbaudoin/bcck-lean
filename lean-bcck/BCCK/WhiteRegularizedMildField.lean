module

public import BCCK.WhiteRegularizedMildCreation
public import BCCK.RegularizedMildReader

/-! # The original white regularized stochastic field with its literal heat integrand -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
set_option quotPrecheck false

namespace BCCK.WhiteRegularizedMildField

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Ω] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (hr : r < 1) (hC : 0 ≤ C) (β : ℝ)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ)
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ)) (ε : ℝ≥0)

local notation "hdiag" => fun t ht x ↦ hu t ht x x
local notation "Time" => PAM.HilbertStepEnergy.timeMeasure
local notation "ν" => Measure.prod Time P
local notation "Par" => WhiteChaosJointField.Parameter X
local notation "J" => (LinearIsometry.id : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ)
local notation "V" => WhiteHeatChaosSmoothing.value μ p k s r C hu hr hC β u₀ h₀ hb D basis
local notation "B" => WhiteRegularizedMildCreation.coefficient μ p k s r C hu hr hC β u₀ h₀ hb D basis ε
local notation "K" => WhiteSourceChaosSum.kernels μ p k.measurable k.nonneg k.mass k.symmetric
  k.chapman r C hdiag hr hC β u₀ h₀ hb
local notation "Q" => WhiteHeatSmoothing.symmetric μ p s ε
local notation "I" => HilbertWienerTransport.integral D basis
local notation "Vpar" => fun a : Par ↦ V a.val.1 a.property a.val.2 ε

theorem stronglyMeasurable_value : StronglyMeasurable Vpar := by
  refine RegularizedMildReader.stronglyMeasurable_value
    (fun n (a : Par) ↦ I n (Q n (K a.val.1 a.property a.val.2 n))) Vpar
    (WhiteRegularizedMildCreation.stronglyMeasurable_smoothed_term μ p k s r C hu hr hC
      β u₀ h₀ hb D basis ε) ?_
  intro a
  exact WienerSmoothingLimit.hasSum_value D basis (WhiteHeatSmoothing.symmetric μ p s)
    (K a.val.1 a.property a.val.2) (WhiteHeatSmoothing.norm_symmetric_le μ p k s r C hu)
    (WhiteHeatChaosSmoothing.summable_norm_source μ p k r C hu hr hC β u₀ h₀ hb
      D basis a.val.1 a.property a.val.2) ε

/-- Joint original sample field of the regularized solution. -/
def field : (ℝ × X) × Ω → ℝ := RegularizedMildReader.field Vpar
  (stronglyMeasurable_value μ p k s r C hu hr hC β u₀ h₀ hb D basis ε) u₀

local notation "F" => field μ p k s r C hu hr hC β u₀ h₀ hb D basis ε

theorem measurable_field : Measurable F :=
  RegularizedMildReader.measurable_field Vpar _ u₀ h₀

theorem field_ae (t : ℝ) (ht : 0 < t) (x : X) :
    (fun ω ↦ F ((t,x),ω)) =ᵐ[P] V t ht x ε :=
  RegularizedMildReader.field_ae Vpar _ u₀ t ht x

/-- The canonical predictable input is represented by the original heat convolution
integrand before spatial smoothing, including its exact strict time cutoff. -/
theorem coefficient_physical (t : ℝ) (ht : 0 < t) (x : X) :
    letI : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
    HilbertFieldRealization.product ν μ J (B t ht x).val =ᵐ[Measure.prod ν μ]
      fun q ↦ if 0 < (q.1.1:ℝ) ∧ (q.1.1:ℝ) < t then
        (β * p (t-(q.1.1:ℝ)) x q.2) * F (((q.1.1:ℝ),q.2),q.1.2)
      else 0 := by
  let _ : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  apply RegularizedMildReader.physical_of_sections μ J D
  · apply Measurable.ite
    · exact (measurableSet_lt measurable_const (measurable_coe_nnreal_real.comp measurable_fst.fst)).inter
        (measurableSet_lt (measurable_coe_nnreal_real.comp measurable_fst.fst) measurable_const)
    · have hp := k.measurable.comp
        (show Measurable (fun q : (ℝ≥0 × Ω) × X ↦ (t-(q.1.1:ℝ), x, q.2)) by fun_prop)
      exact (measurable_const.mul hp).mul
        ((measurable_field μ p k s r C hu hr hC β u₀ h₀ hb D basis ε).comp (by fun_prop))
    · exact measurable_const
  filter_upwards [WhiteRegularizedMildCreation.coefficient_sections μ p k s r C hu hr hC β
    u₀ h₀ hb D basis ε t ht x] with q hq
  by_cases hs : 0 < (q.1:ℝ) ∧ (q.1:ℝ) < t
  · rw [hq, dite_eq_left hs]
    filter_upwards [Lp.coeFn_smul (β * p (t-(q.1:ℝ)) x q.2) (V (q.1:ℝ) hs.1 q.2 ε),
      field_ae μ p k s r C hu hr hC β u₀ h₀ hb D basis ε (q.1:ℝ) hs.1 q.2]
      with ω hw hf
    simp only [ite_eq_left hs, hw, Pi.smul_apply, smul_eq_mul, hf]
  · rw [hq, dite_eq_right hs]
    filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hz
    simpa only [ite_eq_right hs, Pi.zero_apply] using hz

theorem mild_ae (t : ℝ) (ht : 0 < t) (x : X) :
    (fun ω ↦ F ((t,x),ω)) =ᵐ[P] fun ω ↦ HeatInitialProfile.value μ p u₀ t x +
      ChronologicalRegularizedCreation.atTime D basis (s.operator ε) t.toNNReal (B t ht x) ω := by
  have hv := WhiteRegularizedMildCreation.mild_terminal μ p k s r C hu hr hC β
    u₀ h₀ hb D basis ε t ht x
  filter_upwards [field_ae μ p k s r C hu hr hC β u₀ h₀ hb D basis ε t ht x,
    PAM.OrderedWienerFull.constant_ae_eq D.indexedNoise (HeatInitialProfile.value μ p u₀ t x),
    Lp.coeFn_add (PAM.OrderedWienerFull.constant D.indexedNoise (HeatInitialProfile.value μ p u₀ t x))
      (ChronologicalRegularizedCreation.atTime D basis (s.operator ε) t.toNNReal (B t ht x))]
    with ω hf hm ha
  rw [hf,hv,ha,Pi.add_apply,hm]

theorem adapted_field (x : X) : Adapted D.filtration (fun t : ℝ≥0 ↦ fun ω ↦ F (((t:ℝ),x),ω)) := by
  intro t
  by_cases ht : 0 < (t : ℝ)
  · apply PredictableIntegralSupport.measurable_of_aestronglyMeasurable D t
    have hp := ChronologicalRegularizedCreation.atTime_past D basis (s.operator ε) t (B (t:ℝ) ht x)
    have he := mild_ae μ p k s r C hu hr hC β u₀ h₀ hb D basis ε (t:ℝ) ht x
    rw [Real.toNNReal_coe] at he
    exact (aestronglyMeasurable_const.add hp).congr he.symm
  · have ht' : ¬0 < (t : ℝ) := ht
    simpa only [field, RegularizedMildReader.field, dite_eq_right ht'] using
      (measurable_const (a := u₀ x) : Measurable[D.filtration t] (fun _ : Ω ↦ u₀ x))

end BCCK.WhiteRegularizedMildField

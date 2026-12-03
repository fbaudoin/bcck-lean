module

public import BCCK.RieszRegularizedMildCreation
public import BCCK.RegularizedMildReader

/-! # The original colored regularized stochastic field with its literal heat integrand -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 650000

namespace BCCK.RieszRegularizedMildField

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Ω] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2 * γ < r) (hC : 0 ≤ C) (hD : 0 < 1 + 2 * γ - r)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (β : ℝ)
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p k.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ
    (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p k.measurable))) (ε : ℝ≥0)

local notation "Time" => PAM.HilbertStepEnergy.timeMeasure
local notation "ν" => Measure.prod Time P
local notation "Par" => ColoredChaosJointField.Parameter X
local notation "J" => RieszSobolev.realization μ γ p k.measurable
local notation "S" => RieszSobolevHeat.operator μ γ p k.measurable k.nonneg k.mass
  k.symmetric k.chapman r C hu (ε : ℝ)
local notation "K" => ColoredSourceChaosSum.kernels μ p k r C hu γ hγ hγr hC hD
  u₀ h₀ hb β
local notation "Q" => RieszHeatSmoothing.symmetric μ γ p k r C hu ε
local notation "I" => HilbertWienerTransport.integral D basis
local notation "V" => fun t ht x ↦
  WienerSmoothingLimit.value D basis (RieszHeatSmoothing.symmetric μ γ p k r C hu) (K t ht x) ε
local notation "B" => RieszRegularizedMildCreation.coefficient μ p k r C hu γ hγ hγr hC hD
  u₀ h₀ hb β D basis ε
local notation "Vpar" => fun a : Par ↦ V a.val.1 a.property a.val.2
local notation "W" => ColoredHeatPriorPotential.spatialWeight p γ β

theorem stronglyMeasurable_value : StronglyMeasurable Vpar := by
  refine RegularizedMildReader.stronglyMeasurable_value
    (fun n (a : Par) ↦ I n (Q n (K a.val.1 a.property a.val.2 n))) Vpar
    (RieszRegularizedMildCreation.stronglyMeasurable_smoothed_term μ p k r C hu γ hγ hγr hC hD
      u₀ h₀ hb β D basis S) ?_
  intro a
  exact WienerSmoothingLimit.hasSum_value D basis (RieszHeatSmoothing.symmetric μ γ p k r C hu)
    (K a.val.1 a.property a.val.2) (RieszHeatSmoothing.norm_symmetric_le μ γ p k r C hu)
    (ColoredSourceChaosSum.summable_norm μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β
      D basis a.val.1 a.property a.val.2) ε

/-- Joint original sample field of the regularized solution. -/
def field : (ℝ × X) × Ω → ℝ := RegularizedMildReader.field Vpar
  (stronglyMeasurable_value μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis ε) u₀

local notation "F" => field μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis ε

theorem measurable_field : Measurable F :=
  RegularizedMildReader.measurable_field Vpar _ u₀ h₀

theorem field_ae (t : ℝ) (ht : 0 < t) (x : X) :
    (fun ω ↦ F ((t,x),ω)) =ᵐ[P] V t ht x :=
  RegularizedMildReader.field_ae Vpar _ u₀ t ht x

/-- Weighted Bochner sampling of the actual regularized field gives the same original sample classes. -/
theorem weighted_value_ae (t : ℝ) (ht : 0 < t) (w : X → ℝ) (hmw : Measurable w)
    (hw : Integrable w μ) :
    (∫ y, w y • V t ht y ∂μ : Lp ℝ 2 P) =ᵐ[P] fun ω ↦ ∫ y, w y * F ((t,y),ω) ∂μ := by
  let _ : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  obtain ⟨a,ha,hbnd⟩ := ColoredCoefficientSeries.exists_majorant μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis t ht
  have hm₀ := stronglyMeasurable_value μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis ε
  have hm := hm₀.comp_measurable (show Measurable (fun y : X ↦ (⟨(t,y),ht⟩ : Par)) by fun_prop)
  have hi : Integrable (fun y ↦ w y • V t ht y) μ := by
    apply hw.smul_bdd (∑' n, a n) hm.aestronglyMeasurable
    apply ae_of_all
    intro y
    have hs := WienerSmoothingLimit.hasSum_value D basis (RieszHeatSmoothing.symmetric μ γ p k r C hu)
      (K t ht y) (RieszHeatSmoothing.norm_symmetric_le μ γ p k r C hu)
      (ColoredSourceChaosSum.summable_norm μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis t ht y) ε
    exact hs.norm_le_of_bounded ha.hasSum (fun n ↦
      (WienerSmoothingLimit.norm_integral_le D basis (RieszHeatSmoothing.symmetric μ γ p k r C hu)
        (K t ht y) (RieszHeatSmoothing.norm_symmetric_le μ γ p k r C hu) ε n).trans (hbnd n y))
  apply FiniteL2IntegralRepresentative.integral_ae μ P _
    (fun q : X × Ω ↦ w q.1 * F ((t,q.1),q.2)) hi
  · exact (hmw.comp measurable_fst).mul
      ((measurable_field μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis ε).comp (by fun_prop))
  · apply ae_of_all
    intro y
    filter_upwards [field_ae μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis ε t ht y,
      Lp.coeFn_smul (w y) (V t ht y)] with ω hf hs
    simpa only [Pi.smul_apply, smul_eq_mul, hf] using hs

/-- The canonical original coefficient has the literal signed Riesz potential of the
unsmoothed spatial heat coefficient of the regularized field. -/
theorem coefficient_physical (t : ℝ) (ht : 0 < t) (x : X) :
    letI : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
    HilbertFieldRealization.product ν μ J (B t ht x).val =ᵐ[Measure.prod ν μ]
      fun q ↦ if 0 < (q.1.1:ℝ) ∧ (q.1.1:ℝ) < t then
        ∫ y, W (t-(q.1.1:ℝ)) x q.2 y * F (((q.1.1:ℝ),y),q.1.2) ∂μ
      else 0 := by
  let _ : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  apply RegularizedMildReader.physical_of_sections μ J D
  · apply Measurable.ite
    · exact (measurableSet_lt measurable_const (measurable_coe_nnreal_real.comp measurable_fst.fst)).inter
        (measurableSet_lt (measurable_coe_nnreal_real.comp measurable_fst.fst) measurable_const)
    · have hm : Measurable (fun q : ((ℝ≥0 × Ω) × X) × X ↦
          W (t-(q.1.1.1:ℝ)) x q.1.2 q.2) := by
        unfold ColoredHeatPriorPotential.spatialWeight
        exact ((RieszKernel.measurable γ p k.measurable).ennreal_toReal.comp
          (show Measurable (fun q : ((ℝ≥0 × Ω) × X) × X ↦ (q.1.2,q.2)) by fun_prop)).mul
          (measurable_const.mul (k.measurable.comp
            (show Measurable (fun q : ((ℝ≥0 × Ω) × X) × X ↦ (t-(q.1.1.1:ℝ),x,q.2)) by fun_prop)))
      have hf := measurable_field μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis ε
      have hread : Measurable (fun q : ((ℝ≥0 × Ω) × X) × X ↦
          (((q.1.1.1:ℝ),q.2),q.1.1.2)) := by fun_prop
      exact (hm.mul (hf.comp hread)).stronglyMeasurable.integral_prod_right'.measurable
    · exact measurable_const
  filter_upwards [RieszRegularizedMildCreation.coefficient_sections μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis S
    (RieszSobolevHeat.norm_operator_le μ γ p k.measurable k.nonneg k.mass k.symmetric
      k.chapman r C hu ε) t ht x] with q hq
  unfold RieszRegularizedMildCreation.originalKernel at hq
  unfold RieszRegularizedMildCreation.coefficient
  by_cases hs : 0 < (q.1:ℝ) ∧ (q.1:ℝ) < t
  · rw [hq, dite_eq_left hs]
    have hw := ColoredHeatPriorPotential.integrable_spatialWeight μ p k r C hu γ hγ hγr hC
      β (t-(q.1:ℝ)) (sub_pos.mpr hs.2) x q.2
    have hm : Measurable (W (t-(q.1:ℝ)) x q.2) :=
      ((RieszKernel.measurable γ p k.measurable).ennreal_toReal.comp
        (measurable_const.prodMk measurable_id)).mul
        (measurable_const.mul (k.measurable.comp (measurable_const.prodMk
          (measurable_const.prodMk measurable_id))))
    simpa only [ite_eq_left hs, WienerSmoothingLimit.value, RieszHeatSmoothing.symmetric,
      RieszHeatSmoothing.temporal] using
      weighted_value_ae μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis ε (q.1:ℝ) hs.1 _ hm hw
  · rw [hq, dite_eq_right hs]
    filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hz
    simpa only [ite_eq_right hs, Pi.zero_apply] using hz

theorem mild_ae (t : ℝ) (ht : 0 < t) (x : X) :
    (fun ω ↦ F ((t,x),ω)) =ᵐ[P] fun ω ↦ HeatInitialProfile.value μ p u₀ t x +
      ChronologicalRegularizedCreation.atTime D basis S t.toNNReal (B t ht x) ω := by
  have hv := RieszRegularizedMildCreation.mild_terminal μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis ε t ht x
  filter_upwards [field_ae μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis ε t ht x,
    PAM.OrderedWienerFull.constant_ae_eq D.indexedNoise (HeatInitialProfile.value μ p u₀ t x),
    Lp.coeFn_add (PAM.OrderedWienerFull.constant D.indexedNoise (HeatInitialProfile.value μ p u₀ t x))
      (ChronologicalRegularizedCreation.atTime D basis S t.toNNReal (B t ht x))]
    with ω hf hm ha
  exact hf.trans ((congrArg (fun f : Lp ℝ 2 P ↦ f ω) hv).trans
    (ha.trans (by rw [Pi.add_apply,hm])))

theorem adapted_field (x : X) : Adapted D.filtration (fun t : ℝ≥0 ↦ fun ω ↦ F (((t:ℝ),x),ω)) := by
  intro t
  by_cases ht : 0 < (t : ℝ)
  · apply PredictableIntegralSupport.measurable_of_aestronglyMeasurable D t
    have hp := ChronologicalRegularizedCreation.atTime_past D basis S t (B (t:ℝ) ht x)
    have he := mild_ae μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis ε (t:ℝ) ht x
    rw [Real.toNNReal_coe] at he
    exact (aestronglyMeasurable_const.add hp).congr he.symm
  · have ht' : ¬0 < (t : ℝ) := ht
    simpa only [field, RegularizedMildReader.field, dite_eq_right ht'] using
      (measurable_const (a := u₀ x) : Measurable[D.filtration t] (fun _ : Ω ↦ u₀ x))

end BCCK.RieszRegularizedMildField

module

public import BCCK.RieszRegularizedMildTerminal
public import BCCK.RegularizedMildSeriesReader
public import BCCK.RegularizedWeightedTargetSections
public import BCCK.RegularizedWeightedSummation
public import BCCK.ChronologicalPrefixSections
public import BCCK.ColoredSourceSectionSeries
public import BCCK.RieszWickNonneg

/-! # The canonical original colored heat-regularized mild equation -/

@[expose] public section
open MeasureTheory Set UniformSpace
open scoped ENNReal NNReal TensorProduct
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 4000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.RieszRegularizedMildCreation

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Ω] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2 * γ < r) (hC : 0 ≤ C) (hD : 0 < 1 + 2 * γ - r)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (β : ℝ)
  {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p k.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ
    (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p k.measurable)))
  (S : RieszSobolev.Sobolev μ γ p k.measurable →L[ℝ] RieszSobolev.Sobolev μ γ p k.measurable)

local notation "Sob" => RieszSobolev.Sobolev μ γ p k.measurable
local notation "T" => PAM.HilbertStepEnergy.timeMeasure
local notation "J" => RieszSobolev.realization μ γ p k.measurable
local notation "K" => ColoredSourceChaosSum.kernels μ p k r C hu γ hγ hγr hC hD
  u₀ h₀ hb β
local notation "Q" => TensorContractionPower.symmetric (TemporalContractionLift.operator S)
local notation "F" => ChronologicalSpatialContraction.kernel S D basis
local notation "G" => ChronologicalPrefixSmoothing.kernel (H := Sob) S D basis
local notation "OK" => ColoredHeatSignedRows.actualKernel μ p k.measurable k.nonneg k.mass
  k.symmetric k.chapman r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis
local notation "Pr" => ColoredHeatPriorFamily.kernels μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis
local notation "I" => HilbertWienerTransport.integral D basis
local notation "O" => GivenChronologicalCreation.orderedIntegral D basis
local notation "wgt" => ColoredHeatPriorPotential.spatialWeight p γ β
local notation "Read" => GivenSpatialTimeSections.read μ J D
local notation "L" => GivenSpatialTimeSections.lift (H := Sob) μ J D basis
local notation "Par" => ColoredChaosJointField.Parameter X
local notation "V" => fun t ht x ↦
  WienerSmoothingLimit.value D basis (fun _ : Unit ↦ Q) (K t ht x) ()

/-- The exact Hilbert structure used by the supplied original noise. -/
abbrev sourceInner {H : Type*} {g : NormedAddCommGroup H}
    {i : @InnerProductSpace ℝ H Real.instRCLike g.toSeminormedAddCommGroup}
    {A : Type*} {m : MeasurableSpace A} {R : @Measure A m}
    (_ : @IsonormalData.Data H g i A m R) : @InnerProductSpace ℝ H Real.instRCLike g.toSeminormedAddCommGroup :=
  i

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- The original chronological kernel, presented in the exact given noise tensor space. -/
def originalKernel (t : ℝ) (ht : 0 < t) (x : X) :
    (n : ℕ) → GivenChronologicalCreation.Kernel D basis (n+1) :=
  fun n ↦ OK n t ht x

local notation "AK" => originalKernel μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis
local notation "B" => fun t ht x ↦
  ChronologicalRegularizedCreation.coefficient D basis S (AK t ht x)

theorem stronglyMeasurable_smoothed_term (n : ℕ) :
    StronglyMeasurable (fun a : Par ↦ I n (Q n (K a.val.1 a.property a.val.2 n))) := by
  exact RegularizedWeightedPrior.stronglyMeasurable_kernel D basis S n
    (fun a : Par ↦ Pr a.val.1 a.property a.val.2 n)
    (fun a : Par ↦ K a.val.1 a.property a.val.2 n)
    (ColoredHeatPriorFamily.stronglyMeasurable_kernels μ p k r C hu γ hγ hγr hC hD
      u₀ h₀ hb β D basis n)
    (fun a ↦ ColoredHeatPriorFamily.kernels_integral μ p k r C hu γ hγ hγr hC hD
      u₀ h₀ hb β D basis a.val.1 a.property a.val.2 n)

/-- Actual signed Riesz spatial potential of the heat-weighted regularized chaos term. -/
def curve (n : ℕ) (t : ℝ) (x : X) (q : ℝ≥0 × X) : Lp ℝ 2 P :=
  if hs : 0 < (q.1 : ℝ) ∧ (q.1 : ℝ) < t then
    ∫ y, wgt (t-(q.1:ℝ)) x q.2 y • I n (Q n (K (q.1:ℝ) hs.1 y n)) ∂μ
  else 0

local notation "CV" => curve μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis S

theorem stronglyMeasurable_curve (n : ℕ) (t : ℝ) (x : X) :
    StronglyMeasurable (CV n t x) := by
  classical
  let A : Set (ℝ≥0 × X) := {q | 0 < (q.1 : ℝ) ∧ (q.1 : ℝ) < t}
  have hA : MeasurableSet A := by
    exact (measurableSet_lt measurable_const (measurable_coe_nnreal_real.comp measurable_fst)).inter
      (measurableSet_lt (measurable_coe_nnreal_real.comp measurable_fst) measurable_const)
  have hf := stronglyMeasurable_smoothed_term μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis S n
  have hm : Measurable (fun q : A × X ↦
      (⟨((q.1.val.1 : ℝ),q.2),q.1.property.1⟩ : Par)) := by fun_prop
  have hc : Measurable (fun q : A × X ↦ wgt (t-(q.1.val.1:ℝ)) x q.1.val.2 q.2) := by
    unfold ColoredHeatPriorPotential.spatialWeight
    have hK := (RieszKernel.measurable γ p k.measurable).ennreal_toReal.comp
      (show Measurable (fun q : A × X ↦ (q.1.val.2, q.2)) by fun_prop)
    have hP := k.measurable.comp
      (show Measurable (fun q : A × X ↦ (t-(q.1.val.1:ℝ), x, q.2)) by fun_prop)
    exact hK.mul (measurable_const.mul hP)
  exact StronglyMeasurable.dite
    ((hc.stronglyMeasurable.smul (hf.comp_measurable hm)).integral_prod_right')
    stronglyMeasurable_const hA

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- Prior-smoothed lift in the original noise and spatial realization. -/
def liftedKernel (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X) : Lp (Lp ℝ 2 P) 2 (Measure.prod T μ) := by
  letI : InnerProductSpace ℝ Sob := sourceInner D
  exact RegularizedWeightedLift.readTarget D basis S (AK t ht x) n μ J

local notation "LK" => liftedKernel μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis S

/-- Exact stochastic reader of each colored degree, with the original time cutoff. -/
theorem lift_eq_curve (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X) :
    ∀ᵐ q : ℝ≥0 × X ∂Measure.prod T μ, LK n t ht x q = CV n t x q := by
  let _ : InnerProductSpace ℝ Sob := sourceInner D
  let h := AK t ht x
  let g := fun (s : ℝ≥0) (hs : 0 < (s:ℝ)) y ↦ Pr (s:ℝ) hs y n
  let f := fun (s : ℝ≥0) (hs : 0 < (s:ℝ)) y ↦ K (s:ℝ) hs y n
  let w := fun (s : ℝ≥0) y ↦ wgt (t-(s:ℝ)) x y
  let raw := ColoredSourceTimeSections.source_field μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis n t ht x
  have hLift := ColoredSourceSectionSeries.read_lift_eq μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis n t ht x
  have hOld := ColoredSourceSectionSeries.source_integral_inside μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis n t ht x
  have hSupport := ColoredChaosAdapted.lift_supported μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis n t ht x
  have hO := fun (s : ℝ≥0) (hs : 0 < (s:ℝ)) y ↦
    ColoredHeatPriorFamily.kernels_integral μ p k r C hu γ hγ hγr hC hD
      u₀ h₀ hb β D basis (s:ℝ) hs y n
  have hI := fun (s : ℝ≥0) (hs : 0 < (s:ℝ)) y (hst : (s:ℝ) < t) ↦
    ColoredHeatPriorFamily.integrable_weighted μ p k r C hu γ hγ hγr hC hD
      u₀ h₀ hb β D basis (s:ℝ) hs n (w s y)
      (ColoredHeatPriorPotential.integrable_spatialWeight μ p k r C hu γ hγ hγr hC β
        (t-(s:ℝ)) (sub_pos.mpr hst) x y)
  have hMeas := stronglyMeasurable_curve μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis S n t x
  have reader := RegularizedWeightedTargetSections.target_sections D basis S
  exact reader h n μ J t g f w hO hI ht raw hLift hOld hSupport hMeas

abbrev hasSum_weighted (hS : ‖S‖ ≤ 1) (a : ℝ) (ha : 0 < a) (w : X → ℝ) (hw : Integrable w μ) :=
  let hbound := ColoredCoefficientSeries.exists_majorant μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis a ha
  let f := hbound.choose
  let hf := hbound.choose_spec
  let hm := fun n ↦
    let hm₀ := stronglyMeasurable_smoothed_term μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis S n
    hm₀.comp_measurable (show Measurable (fun y : X ↦ (⟨(a,y),ha⟩ : Par)) by fun_prop)
  RegularizedWeightedSummation.hasSum_weighted D basis Q μ
    (fun y ↦ K a ha y) w hw f hf.1
    (fun n ↦ TensorContractionPower.norm_symmetric_le _
      ((TemporalContractionLift.norm_operator_le S).trans hS) n) hf.2 hm

/-- The true canonical predictable input has the original signed Riesz potential
of the heat-weighted regularized value, with the strict terminal cutoff. -/
theorem coefficient_sections (hS : ‖S‖ ≤ 1) (t : ℝ) (ht : 0 < t) (x : X) :
    ∀ᵐ q : ℝ≥0 × X ∂Measure.prod T μ, Read (B t ht x).val q =
      if hs : 0 < (q.1 : ℝ) ∧ (q.1 : ℝ) < t then
        ∫ y, wgt (t-(q.1:ℝ)) x q.2 y • V (q.1:ℝ) hs.1 y ∂μ
      else 0 := by
  let _ : InnerProductSpace ℝ Sob := sourceInner D
  have helper := RegularizedWeightedTargetSections.coefficient_sections D basis S
  let h := AK t ht x
  have hh := ColoredHeatCreationSum.summable_kernel_energy μ p k r C hu
      γ hγ hγr hC hD u₀ h₀ hb β D basis t ht x
  refine helper h hS hh μ J _ ?_
  filter_upwards [ae_all_iff.mpr (fun n ↦ lift_eq_curve μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis S n t ht x)] with q hq
  by_cases hs : 0 < (q.1:ℝ) ∧ (q.1:ℝ) < t
  · simp only [dite_eq_left hs]
    refine (hasSum_weighted μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis S hS
      (q.1:ℝ) hs.1 (wgt (t-(q.1:ℝ)) x q.2)
      (ColoredHeatPriorPotential.integrable_spatialWeight μ p k r C hu γ hγ hγr hC β
        (t-(q.1:ℝ)) (sub_pos.mpr hs.2) x q.2)).congr_fun ?_
    intro n
    simpa only [curve, liftedKernel, originalKernel, h, dite_eq_left hs] using hq n
  · simp only [dite_eq_right hs]
    refine (hasSum_zero : HasSum (fun _ : ℕ ↦ (0 : Lp ℝ 2 P)) 0).congr_fun ?_
    intro n
    simpa only [curve, liftedKernel, originalKernel, h, dite_eq_right hs] using hq n

end BCCK.RieszRegularizedMildCreation

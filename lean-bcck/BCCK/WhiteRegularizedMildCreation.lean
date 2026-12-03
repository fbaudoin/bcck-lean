module

public import BCCK.WhiteRegularizedMildTerminal
public import BCCK.RegularizedMildSeriesReader
public import BCCK.ChronologicalPrefixSections
public import BCCK.WhiteWickNonneg
public import BCCK.WhiteHeatPriorKernel
public import BCCK.WhiteHeatRowSupport

/-! # The canonical original white heat-regularized mild equation -/

@[expose] public section
open MeasureTheory Set UniformSpace
open scoped ENNReal NNReal TensorProduct
noncomputable section
set_option maxHeartbeats 450000

namespace BCCK.WhiteRegularizedMildCreation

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
local notation "S" => s.operator ε
local notation "J" => (LinearIsometry.id : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ)
local notation "T" => PAM.HilbertStepEnergy.timeMeasure
local notation "K" => WhiteSourceChaosSum.kernels μ p k.measurable k.nonneg k.mass k.symmetric
  k.chapman r C hdiag hr hC β u₀ h₀ hb
local notation "Q" => WhiteHeatSmoothing.symmetric μ p s ε
local notation "OK" => WhiteHeatChronologicalRows.orderedKernel μ p k.measurable k.nonneg k.mass
  k.symmetric k.chapman r C hdiag hr hC β u₀ h₀ hb D basis
local notation "G" => ChronologicalPrefixSmoothing.kernel S D basis
local notation "F" => ChronologicalSpatialContraction.kernel S D basis
local notation "Pr" => WhiteHeatPriorKernel.kernels μ p k.measurable k.nonneg k.mass
  k.symmetric k.chapman r C hdiag hr hC β u₀ h₀ hb D basis
local notation "V" => WhiteHeatChaosSmoothing.value μ p k s r C hu hr hC β u₀ h₀ hb D basis
local notation "O" => GivenChronologicalCreation.orderedIntegral D basis
local notation "I" => HilbertWienerTransport.integral D basis
local notation "Row" => GivenChronologicalRows.row D basis
local notation "L" => GivenSpatialTimeSections.lift μ J D basis
local notation "Read" => GivenSpatialTimeSections.read μ J D

local notation "B" => coefficient μ p k s r C hu hr hC β u₀ h₀ hb D basis ε

/-- The actual heat-weighted smoothed chaos term with the original strict time cutoff. -/
def curve (n : ℕ) (t : ℝ) (x : X) (q : ℝ≥0 × X) : Lp ℝ 2 P :=
  if hs : 0 < (q.1 : ℝ) ∧ (q.1 : ℝ) < t then
    (β * p (t-(q.1:ℝ)) x q.2) • I n (Q n (K (q.1:ℝ) hs.1 q.2 n))
  else 0

local notation "CV" => curve μ p k s r C hu hr hC β u₀ h₀ hb D basis ε

theorem stronglyMeasurable_smoothed_term (n : ℕ) :
    StronglyMeasurable (fun a : WhiteChaosJointField.Parameter X ↦
      I n (Q n (K a.val.1 a.property a.val.2 n))) := by
  cases n with
  | zero =>
    simp only [WhiteHeatSmoothing.symmetric, WhiteHeatSmoothing.temporal,
      ChronologicalRegularizedCreation.symmetric_zero]
    exact WhiteChaosJointField.stronglyMeasurable_term μ p k.measurable k.nonneg k.mass
      k.symmetric k.chapman r C hdiag hr hC β u₀ h₀ hb D basis 0
  | succ n =>
    have hs := WhiteChaosJointField.stronglyMeasurable_kernel μ p k.measurable k.nonneg k.mass
      k.symmetric k.chapman r C hdiag hr hC β u₀ h₀ hb n
    have hc := (I (n+1)).continuous.comp ((Q (n+1)).continuous.comp
      (HilbertSymmetrization.projection (WhiteNoiseSpace.Space μ) (n+1)).continuous)
    have he := hc.comp_stronglyMeasurable hs
    simpa only [Function.comp_def, HilbertSymmetrization.projection_symmetric,
      WhiteSourceChaosSum.kernels] using he

theorem stronglyMeasurable_curve (n : ℕ) (t : ℝ) (x : X) :
    StronglyMeasurable (CV n t x) := by
  classical
  let A : Set (ℝ≥0 × X) := {q | 0 < (q.1 : ℝ) ∧ (q.1 : ℝ) < t}
  have hA : MeasurableSet A := by
    exact (measurableSet_lt measurable_const (measurable_coe_nnreal_real.comp measurable_fst)).inter
      (measurableSet_lt (measurable_coe_nnreal_real.comp measurable_fst) measurable_const)
  have hf := stronglyMeasurable_smoothed_term μ p k s r C hu hr hC β u₀ h₀ hb D basis ε n
  have hm : Measurable (fun q : A ↦
      (⟨((q.val.1 : ℝ),q.val.2),q.property.1⟩ : WhiteChaosJointField.Parameter X)) := by fun_prop
  have hc : Measurable (fun q : A ↦ β * p (t-(q.val.1:ℝ)) x q.val.2) := by
    exact measurable_const.mul (k.measurable.comp
      ((measurable_const.sub (measurable_coe_nnreal_real.comp
        (measurable_fst.comp measurable_subtype_coe))).prodMk
        (measurable_const.prodMk (measurable_snd.comp measurable_subtype_coe))))
  exact StronglyMeasurable.dite (hc.stronglyMeasurable.smul (hf.comp_measurable hm))
    stronglyMeasurable_const hA

/-- Actual reader of every original predictable coefficient equals its smoothed heat factor term. -/
theorem lift_eq_curve (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X) :
    L n (G n (OK n t ht x)) =ᵐ[(T).prod μ] CV n t x := by
  apply (Measure.ae_prod_iff_ae_ae ((Lp.stronglyMeasurable _).measurableSet_eq_fun
    (stronglyMeasurable_curve μ p k s r C hu hr hC β u₀ h₀ hb D basis ε n t x))).2
  have hs := ChronologicalPrefixSections.lift_sections μ J D basis S n (OK n t ht x)
  have hi := PositiveTimeL2Equivalence.measurePreserving_coe.quasiMeasurePreserving.ae
    (WhiteHeatPriorKernel.spatial_prior_inside μ p k.measurable k.nonneg k.mass k.symmetric
      k.chapman r C hdiag hr hC β u₀ h₀ hb D basis n t ht x)
  have ho := WhiteHeatRowSupport.row_zero_outside_nn μ p k.measurable k.nonneg k.mass
    k.symmetric k.chapman r C hdiag hr hC β u₀ h₀ hb D basis n t ht x
  filter_upwards [hs,hi,ho] with a ha hi ho
  by_cases h : 0 < (a : ℝ) ∧ (a : ℝ) < t
  · filter_upwards [ha, hi h.1 h.2] with y hy hi
    have hi' : WhiteSpatialPriorRows.sections μ (Row n (OK n t ht x) a) y =
        (β * p (t-(a:ℝ)) x y) • Pr (a:ℝ) h.1 y n := by
      simpa only [Real.toNNReal_coe] using hi
    have hj := congrArg (fun z : Lp (GivenChronologicalCreation.Kernel D basis n) 2 μ ↦ z y)
      (RegularizedMildSeriesReader.white_sections_identity μ (Row n (OK n t ht x) a))
    let M := (O n).toContinuousLinearMap.comp (F n)
    have he := WhiteHeatPriorKernel.kernels_integral μ p k.measurable k.nonneg k.mass k.symmetric
      k.chapman r C hdiag hr hC β u₀ h₀ hb D basis (a : ℝ) h.1 y n
    have hc := ChronologicalRegularizedCreation.orderedIntegral_smoothed D basis S n _ _ he
    refine hy.trans ((congrArg M (hj.trans hi')).trans
      ((M.map_smul _ _).trans ((congrArg ((β * p (t-(a:ℝ)) x y) • ·) hc).trans ?_)))
    simp only [curve, dite_eq_left h]
    rfl
  · have hz := ho (by simpa only [NNReal.coe_pos] using h)
    let E : GivenChronologicalRows.Value D basis n →ₗᵢ[ℝ]
        Lp (GivenChronologicalCreation.Kernel D basis n) 2 μ :=
      IsometricSpatialPriorRows.sections μ J
    have he : E (Row n (OK n t ht x) a) = 0 := (congrArg E hz).trans (E.map_zero)
    filter_upwards [ha, Lp.coeFn_zero (GivenChronologicalCreation.Kernel D basis n) 2 μ] with y hy hy0
    let M := (O n).toContinuousLinearMap.comp (F n)
    have hv := (congrArg (fun z : Lp (GivenChronologicalCreation.Kernel D basis n) 2 μ ↦ z y) he).trans hy0
    refine hy.trans ((congrArg M hv).trans ((M.map_zero).trans ?_))
    simp only [curve, dite_eq_right h]

/-- The actual predictable input has the physical cutoff times the
regularized field on the original sample L² classes. -/
theorem coefficient_sections (t : ℝ) (ht : 0 < t) (x : X) :
    ∀ᵐ q ∂(T).prod μ, Read (B t ht x).val q =
      if hs : 0 < (q.1 : ℝ) ∧ (q.1 : ℝ) < t then
        (β * p (t-(q.1:ℝ)) x q.2) • V (q.1:ℝ) hs.1 q.2 ε
      else 0 := by
  refine RegularizedMildSeriesReader.read_ae_of_hasSum μ J D basis S
    (WhiteHeatSmoothing.norm_original_le μ p k s r C hu ε) (fun n ↦ OK n t ht x)
    (WhiteHeatCreationSum.summable_kernel_energy μ p k.measurable k.nonneg k.mass
      k.symmetric k.chapman r C hdiag hr hC β u₀ h₀ hb D basis t ht x) _ ?_
  filter_upwards [ae_all_iff.mpr (fun n ↦ lift_eq_curve μ p k s r C hu hr hC β
    u₀ h₀ hb D basis ε n t ht x)] with q hq
  by_cases hs : 0 < (q.1:ℝ) ∧ (q.1:ℝ) < t
  · simp only [dite_eq_left hs]
    refine ((WienerSmoothingLimit.hasSum_value D basis (WhiteHeatSmoothing.symmetric μ p s)
      (K (q.1:ℝ) hs.1 q.2) (WhiteHeatSmoothing.norm_symmetric_le μ p k s r C hu)
      (WhiteHeatChaosSmoothing.summable_norm_source μ p k r C hu hr hC β u₀ h₀ hb
        D basis (q.1:ℝ) hs.1 q.2) ε).const_smul (β * p (t-(q.1:ℝ)) x q.2)).congr_fun ?_
    intro n
    simpa only [curve, dite_eq_left hs] using hq n
  · simp only [dite_eq_right hs]
    refine (hasSum_zero : HasSum (fun _ : ℕ ↦ (0 : Lp ℝ 2 P)) 0).congr_fun ?_
    intro n
    simpa only [curve, dite_eq_right hs] using hq n

end BCCK.WhiteRegularizedMildCreation

module
public import BCCK.ColoredHeatPriorFamily
public import BCCK.ColoredHeatSignedRows
public import BCCK.WhitePredictableSupport

/-! # The actual original colored heat-chaos field in its terminal past -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredChaosAdapted


variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2 * γ < r) (hC : 0 ≤ C) (hD : 0 < 1 + 2 * γ - r)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (β : ℝ)
local notation "H" => RieszSobolev.Sobolev μ γ p k.measurable
local notation "v₀" => HeatInitialProfile.value μ p u₀
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p k.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ
    (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p k.measurable)))
local notation "OK" => ColoredHeatSignedRows.actualKernel μ p k.measurable k.nonneg k.mass
  k.symmetric k.chapman r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis
local notation "Ks" => ColoredSourceChaosSum.kernels μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β
local notation "I" => HilbertWienerTransport.integral D basis
local notation "V" => ColoredSourceChaosSum.value μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis
local notation "F" => ColoredChaosJointField.field μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis

private theorem horizon_support {A : Type*} [Zero A] {v : ℝ≥0 → A}
    (t : ℝ) (ht : 0 < t)
    (h : ∀ᵐ s : ℝ≥0 ∂PAM.HilbertStepEnergy.timeMeasure, ¬(0 < s ∧ (s : ℝ) < t) → v s = 0) :
    ∀ᵐ s : ℝ≥0 ∂PAM.HilbertStepEnergy.timeMeasure, s ∉ Ioc (0 : ℝ≥0) t.toNNReal → v s = 0 := by
  filter_upwards [h] with s hs hn
  apply hs
  intro hc
  apply hn
  have he : (s : ℝ) ≤ (t.toNNReal : ℝ) := by
    rw [Real.coe_toNNReal t ht.le]
    exact hc.2.le
  exact ⟨hc.1, by exact_mod_cast he⟩

theorem lift_supported_of_row {E₀ Ω₀ : Type*} [NormedAddCommGroup E₀]
    [InnerProductSpace ℝ E₀] [CompleteSpace E₀] [MeasurableSpace Ω₀] {Q : Measure Ω₀}
    [Q.IsComplete] (D : IsonormalData.Data E₀ Ω₀ Q) {ι : Type*}
    (basis : HilbertBasis ι ℝ (TemporalNoise.Space E₀)) (n : ℕ) (t : ℝ) (ht : 0 < t)
    {K : GivenChronologicalCreation.Kernel D basis (n+1)}
    (hr : ∀ᵐ s : ℝ≥0 ∂PAM.HilbertStepEnergy.timeMeasure,
      ¬(0 < s ∧ (s : ℝ) < t) → GivenChronologicalRows.row D basis n K s = 0) :
    (Ioc (0 : ℝ≥0) t.toNNReal ×ˢ (univ : Set Ω₀)).indicator
      (GivenChronologicalCreation.lift D basis n K).val =ᵐ[
        PAM.HilbertStepEnergy.timeMeasure.prod Q]
      (GivenChronologicalCreation.lift D basis n K).val := by
  let : IsProbabilityMeasure Q := D.gaussian.isProbabilityMeasure
  exact WhitePredictableSupport.supported_of_sections Q
    (GivenChronologicalRows.coefficient D basis n).toContinuousLinearMap
    (fun s ↦ GivenChronologicalRows.row D basis n K s) _ t.toNNReal
    ((GivenRandomizeSections.lift_sections D basis n K).mono (fun _ h ↦ h.symm))
    (horizon_support t ht hr)

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem realInner_eq :
    (RCLike.innerProductSpace : InnerProductSpace ℝ ℝ) = RCLike.toInnerProductSpaceReal := rfl

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4000 in
omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- The actual original colored lift is supported up to its chronological terminal time. -/
theorem lift_supported (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X) :
    (Ioc (0 : ℝ≥0) t.toNNReal ×ˢ (univ : Set Ω)).indicator
      (GivenChronologicalCreation.lift D basis n (OK n t ht x)).val =ᵐ[
        PAM.HilbertStepEnergy.timeMeasure.prod P]
      (GivenChronologicalCreation.lift D basis n (OK n t ht x)).val := by
  have helper := lift_supported_of_row D basis n t ht (K := OK n t ht x)
  have hz := ColoredHeatSignedRows.row_zero_outside_nn μ p k.measurable k.nonneg k.mass k.symmetric
    k.chapman r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n t ht x
  simp (config := {instances := true}) only [realInner_eq] at helper hz ⊢
  set_option backward.isDefEq.respectTransparency true in
    set_option backward.isDefEq.respectTransparency.types true in
      with_reducible exact helper hz

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- Each actual original colored coefficient lies in the original terminal past. -/
theorem term_past (t : ℝ) (ht : 0 < t) (x : X) (n : ℕ) :
    AEStronglyMeasurable[D.filtration t.toNNReal] (I n (Ks t ht x n)) P := by
  cases n with
  | zero =>
    change AEStronglyMeasurable[D.filtration t.toNNReal]
      (I 0 (PAM.OrderedWienerFull.scalarKernel (TemporalNoise.Space H) (v₀ t x))) P
    exact (aestronglyMeasurable_const (b := v₀ t x)).congr
      (HilbertWienerTransport.integral_zero_ae D basis (v₀ t x)).symm
  | succ n =>
    have h := PredictableIntegralSupport.aestronglyMeasurable_integral D basis t.toNNReal
      (GivenChronologicalCreation.lift D basis n (OK n t ht x))
      (lift_supported μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n t ht x)
    rw [GivenChronologicalCreation.integral_lift] at h
    exact (ColoredHeatPriorFamily.kernels_integral μ p k r C hu γ hγ hγr hC hD
      u₀ h₀ hb β D basis t ht x (n+1)) ▸ h

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- Closedness of the genuine original past preserves the actual convergent colored sum. -/
theorem value_past (t : ℝ) (ht : 0 < t) (x : X) :
    AEStronglyMeasurable[D.filtration t.toNNReal] (V t ht x) P := by
  let M := lpMeas ℝ ℝ (D.filtration t.toNNReal) 2 P
  change V t ht x ∈ M
  apply (isClosed_aestronglyMeasurable (D.filtration.le t.toNNReal)).mem_of_tendsto
    (ColoredSourceChaosSum.hasSum_value μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis t ht x)
  apply Filter.Eventually.of_forall
  intro S
  apply M.sum_mem
  intro n hn
  exact term_past μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis t ht x n

/-- Every fixed positive-time and point section of the actual joint original field is adapted. -/
theorem field_measurable_at (t : ℝ) (ht : 0 < t) (x : X) :
    Measurable[D.filtration t.toNNReal] (fun ω ↦ F ((t,x),ω)) :=
  PredictableIntegralSupport.measurable_of_aestronglyMeasurable D t.toNNReal _
    ((value_past μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis t ht x).congr
      (ColoredChaosJointField.field_ae μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis t ht x).symm)

/-- The original colored joint field is strongly adapted, including its true time-zero value. -/
theorem stronglyAdapted_field (x : X) :
    StronglyAdapted D.filtration (fun t : ℝ≥0 ↦ fun ω ↦ F (((t : ℝ),x),ω)) := by
  intro t
  by_cases ht : 0 < t
  · have hm := (field_measurable_at μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis
        (t : ℝ) (by exact_mod_cast ht) x).stronglyMeasurable
    rw [Real.toNNReal_coe] at hm
    exact hm
  · have he : t = 0 := le_antisymm (le_of_not_gt ht) (show (0 : ℝ≥0) ≤ t from bot_le)
    subst t
    simpa only [NNReal.coe_zero, ColoredChaosJointField.field_zero] using
      (stronglyMeasurable_const : StronglyMeasurable[D.filtration 0] (fun _ : Ω ↦ u₀ x))

/-- The actual original joint field is adapted without changing the representatives. -/
theorem adapted_field (x : X) :
    Adapted D.filtration (fun t : ℝ≥0 ↦ fun ω ↦ F (((t : ℝ),x),ω)) :=
  (stronglyAdapted_field μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis x).adapted

end BCCK.ColoredChaosAdapted

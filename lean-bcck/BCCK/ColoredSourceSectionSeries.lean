module
public import BCCK.ColoredCoefficientSeries
public import BCCK.ColoredSourceTimeSupport
public import BCCK.ColoredHeatCreationSum
public import BCCK.L2SectionLimit
/-! # Actual global original colored creation sum and its weighted field sections

Canonical original sample-L² reading preserves the true chronological lift
series. The actual source coefficient section identities and dominated spatial
Bochner series identify its genuine a.e. section limit with the weighted full
source chaos field, including order zero and arbitrary original coupling.
-/
@[expose] public section
open MeasureTheory UniformSpace
open scoped ENNReal NNReal TensorProduct Topology
noncomputable section
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.GivenSpatialReaderSeries
variable {X H Ω : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (J : H →ₗᵢ[ℝ] Lp ℝ 2 μ) [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "ν" => PAM.HilbertStepEnergy.timeMeasure

/-- The actual original predictable target as canonical original sample-L² sections. -/
def targetReader : GivenChronologicalCreation.Target D →ₗᵢ[ℝ]
    Lp (Lp ℝ 2 P) 2 ((ν).prod μ) :=
  (GivenSpatialTimeSections.read μ J D).comp
    (Submodule.subtypeₗᵢ (GivenChronologicalCreation.Target D))

/-- The genuine target reader preserves each original completed chronological lift. -/
theorem lift_eq (n : ℕ) (K : GivenChronologicalCreation.Kernel D basis (n+1)) :
    targetReader μ J D (GivenChronologicalCreation.lift D basis n K) =
      GivenSpatialTimeSections.lift μ J D basis n K := rfl

/-- Continuous original target reading preserves a true chronological lift sum. -/
theorem hasSum_lifts (K : (n : ℕ) → GivenChronologicalCreation.Kernel D basis (n+1))
    (u : GivenChronologicalCreation.Target D)
    (hu : HasSum (fun n ↦ GivenChronologicalCreation.lift D basis n (K n)) u) :
    HasSum (fun n ↦ GivenSpatialTimeSections.lift μ J D basis n (K n))
      (targetReader μ J D u) := by
  exact (targetReader μ J D).toContinuousLinearMap.hasSum hu
end BCCK.GivenSpatialReaderSeries

namespace BCCK.ColoredSourceSectionSeries
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2 * γ < r) (hC : 0 ≤ C)
  (hD : 0 < 1 + 2 * γ - r)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (β : ℝ)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p k.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ
    (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p k.measurable)))

local notation "J" => RieszSobolev.realization μ γ p k.measurable

local notation "ν" => PAM.HilbertStepEnergy.timeMeasure

local notation "Kers" => ColoredSourceChaosSum.kernels μ p k r C hu γ hγ hγr hC hD
  u₀ h₀ hb β
local notation "I" => HilbertWienerTransport.integral D basis
local notation "V" => ColoredSourceChaosSum.value μ p k r C hu γ hγ hγr hC hD
  u₀ h₀ hb β D basis
local notation "F" => ColoredSourceTimeSections.source_field μ p k r C hu γ hγ hγr hC hD
  u₀ h₀ hb β D basis

/-- Inside the source interval each actual reader class is its source-coefficient Bochner
integral. -/
theorem source_integral_inside (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    ∀ᵐ q ∂(ν).prod μ, ∀ hs : 0 < (q.1 : ℝ), (q.1 : ℝ) < T →
      F n T hT x q = ∫ y,
        ColoredHeatPriorPotential.spatialWeight p γ β (T-(q.1:ℝ)) x q.2 y •
          I n (Kers (q.1:ℝ) hs y n) ∂μ := by
  have h := ColoredSourceTimeSections.physical_sections_product_inside
    μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n T hT x
  filter_upwards [h] with q hq
  intro hs ht
  have hw := ColoredHeatPriorPotential.integrable_spatialWeight μ p k r C hu γ hγ hγr hC
    β (T-(q.1:ℝ)) (sub_pos.mpr ht) x q.2
  have hm : Measurable (ColoredHeatPriorPotential.spatialWeight p γ β (T-(q.1:ℝ)) x q.2) :=
    ((RieszKernel.measurable γ p k.measurable).ennreal_toReal.comp
      (measurable_const.prodMk measurable_id)).mul
      (measurable_const.mul (k.measurable.comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))))
  apply Lp.ext
  have hq' := hq hs ht
  simp only [ColoredSourceTimeSections.potential,ColoredSourceTimeSections.coefficient,
    dite_eq_left hs] at hq'
  exact hq'.trans
    (ColoredWeightedCoefficient.weighted_coefficient_integral_ae
      μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis (q.1:ℝ) hs n
      (ColoredHeatPriorPotential.spatialWeight p γ β (T-(q.1:ℝ)) x q.2) hm hw).symm

/-- The true spatially weighted full original chaos-value class, with strict source cutoff. -/
def sectionSum (T : ℝ) (x : X) (q : NNReal × X) : Lp ℝ 2 P :=
  if hs : 0 < (q.1:ℝ) ∧ (q.1:ℝ) < T then
    ∫ y, ColoredHeatPriorPotential.spatialWeight p γ β (T-(q.1:ℝ)) x q.2 y •
      V (q.1:ℝ) hs.1 y ∂μ
  else 0

/-- Actual reader coefficients have their genuine parameterwise weighted full-field sum. -/
theorem hasSum_sections (T : ℝ) (hT : 0 < T) (x : X) :
    ∀ᵐ q ∂(ν).prod μ, HasSum (fun n ↦ F n T hT x q)
      (sectionSum μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis T x q) := by
  have hi : ∀ᵐ q ∂(ν).prod μ, ∀ n : ℕ, ∀ hs : 0 < (q.1:ℝ), (q.1:ℝ) < T →
      F n T hT x q = ∫ y,
        ColoredHeatPriorPotential.spatialWeight p γ β (T-(q.1:ℝ)) x q.2 y •
          I n (Kers (q.1:ℝ) hs y n) ∂μ :=
    ae_all_iff.mpr (fun n ↦ source_integral_inside μ p k r C hu γ hγ hγr hC hD
      u₀ h₀ hb β D basis n T hT x)
  have ho := ae_all_iff.mpr (fun n ↦
    ColoredSourceTimeSections.source_zero_product_outside μ p k r C hu γ hγ hγr hC hD
      u₀ h₀ hb β D basis n T hT x)
  filter_upwards [hi,ho] with q hi ho
  by_cases hs : 0 < (q.1:ℝ) ∧ (q.1:ℝ) < T
  · have hw := ColoredHeatPriorPotential.integrable_spatialWeight μ p k r C hu γ hγ hγr hC
      β (T-(q.1:ℝ)) (sub_pos.mpr hs.2) x q.2
    have hsum := ColoredCoefficientSeries.hasSum_weighted_integral μ p k r C hu
      γ hγ hγr hC hD u₀ h₀ hb β D basis (q.1:ℝ) hs.1
      (ColoredHeatPriorPotential.spatialWeight p γ β (T-(q.1:ℝ)) x q.2) hw
    simpa only [sectionSum,dite_eq_left hs] using
      hsum.congr_fun (fun n ↦ hi n hs.1 hs.2)
  · have hn : ¬(0 < q.1 ∧ (q.1:ℝ) < T) := by
      intro h
      apply hs
      exact ⟨by exact_mod_cast h.1,h.2⟩
    have hz : (fun n ↦ F n T hT x q) = fun _ ↦ (0 : Lp ℝ 2 P) := by
      funext n
      exact Lp.ext ((ho n hn).trans (Lp.coeFn_zero ℝ 2 P).symm)
    simp only [sectionSum,dite_eq_right hs,hz]
    exact hasSum_zero

local notation "OK" => ColoredHeatSignedRows.actualKernel μ p k.measurable k.nonneg k.mass
  k.symmetric k.chapman r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis
local notation "Sum" => ColoredHeatCreationSum.value μ p k r C hu γ hγ hγr hC hD
  u₀ h₀ hb β D basis

/-- The canonical original reader of the true full predictable source creation sum. -/
def read_value (T : ℝ) (hT : 0 < T) (x : X) : Lp (Lp ℝ 2 P) 2 ((ν).prod μ) :=
  GivenSpatialReaderSeries.targetReader μ J D (Sum T hT x)

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- The actual original source field is its genuine chronological lift reader. -/
theorem read_lift_eq (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    GivenSpatialReaderSeries.targetReader μ J D
      (GivenChronologicalCreation.lift D basis n (OK n T hT x)) = F n T hT x := by
  let K := OK n T hT x
  let helper := GivenSpatialReaderSeries.lift_eq μ J D basis n
  simp (config := {instances := true}) only [ColoredRandomizedPrior.realInner_eq] at K helper ⊢
  have h := helper K
  simp (config := {instances := true}) only [ColoredSourceTimeSections.source_field,
    K,ColoredRandomizedPrior.realInner_eq] at h ⊢
  set_option backward.isDefEq.respectTransparency true in
    set_option backward.isDefEq.respectTransparency.types true in
      with_reducible exact h

/-- The original canonical global reader retains the true full creation series. -/
abbrev hasSum_read_value (T : ℝ) (hT : 0 < T) (x : X) :=
  ((GivenSpatialReaderSeries.targetReader μ J D).toContinuousLinearMap.hasSum
    (ColoredHeatCreationSum.hasSum_value μ p k r C hu γ hγ hγr hC hD
      u₀ h₀ hb β D basis T hT x)).congr_fun
    (g := fun n ↦ F n T hT x)
    (fun n ↦ (read_lift_eq μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n T hT x).symm)

/-- The actual global original creation sum has its weighted full-field sections a.e. -/
abbrev read_value_ae_sections (T : ℝ) (hT : 0 < T) (x : X) :=
  L2SectionLimit.ae_eq_of_hasSum ((ν).prod μ)
    (fun n ↦ F n T hT x) _
    (sectionSum μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis T x)
    (hasSum_read_value μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis T hT x)
    (hasSum_sections μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis T hT x)
end BCCK.ColoredSourceSectionSeries

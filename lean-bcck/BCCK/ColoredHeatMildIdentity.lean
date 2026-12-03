module
public import BCCK.ColoredHeatPhysicalTarget
public import BCCK.WhiteHeatMildIdentity
/-! # The actual original colored heat field satisfies its positive-time mild equation

The true original chronological creation sum is identified with β times the
actual physical heat target by the proved weighted coefficient sections and
canonical reader injectivity. The SAME original Itô integral therefore gives
the literal heat mean plus original scalar stochastic convolution, without a
target-identity premise or any change of noise, measure or kernel.
-/
@[expose] public section
open MeasureTheory UniformSpace
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredHeatMildIdentity
/-- Actual a.e. section identities identify a scaled input under an original isometry; onto is
not needed. -/
theorem scaled_of_ae_sections {A E V : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (ν : Measure A)
    (L : E →ₗᵢ[ℝ] Lp V 2 ν) (u v : E) (g : A → V) (c : ℝ)
    (hu : L u =ᵐ[ν] g) (hv : ∀ᵐ q ∂ν, g q = c • L v q) : u = c • v := by
  apply L.injective
  rw [map_smul]
  apply Lp.ext
  filter_upwards [hu,hv,Lp.coeFn_smul c (L v)] with q hu hv hc
  change (c • L v) q = c • L v q at hc
  exact hu.trans (hv.trans hc.symm)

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


local notation "RK" => RieszKernel.kernel γ p
local notation "hRK" => RieszKernel.measurable γ p k.measurable
local notation "E" => ColoredChaosConvolution.term μ p k r C hu γ hγ hγr hC hD
  u₀ h₀ hb β D basis
local notation "U" => ColoredChaosConvolution.coefficient μ p k r C hu γ hγ hγr hC hD
  u₀ h₀ hb β D basis


local notation "BS" => ColoredHeatPhysicalTarget.sample μ p k r C hu γ hγ hγr hC hD
  u₀ h₀ hb β D basis
local notation "CS" => ColoredSourceSectionSeries.sectionSum μ p k r C hu γ hγ hγr hC hD
  u₀ h₀ hb β D basis

/-- The derived weighted full-field sections equal β times the actual original physical sample
class. -/
theorem sectionSum_eq_scaled_sample (T : NNReal) (x : X) :
    ∀ᵐ q ∂(ν).prod μ, CS T x q = β • BS T x q := by
  have h := ColoredHeatPhysicalTarget.target_sections μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis T x
  filter_upwards [h] with q hq
  by_cases hs : 0 < (q.1:ℝ) ∧ (q.1:ℝ) < T
  · simp only [ColoredSourceSectionSeries.sectionSum,dite_eq_left hs]
    have hw := ColoredHeatPriorPotential.integrable_spatialWeight μ p k r C hu γ hγ hγr hC
      β (T-(q.1:ℝ)) (sub_pos.mpr hs.2) x q.2
    have hm : Measurable (ColoredHeatPriorPotential.spatialWeight p γ β (T-(q.1:ℝ)) x q.2) :=
      ((RieszKernel.measurable γ p k.measurable).ennreal_toReal.comp
        (measurable_const.prodMk measurable_id)).mul
        (measurable_const.mul (k.measurable.comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id))))
    have hr := ColoredCoefficientSeries.weighted_value_integral_ae
      μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis (q.1:ℝ) hs.1
      (ColoredHeatPriorPotential.spatialWeight p γ β (T-(q.1:ℝ)) x q.2) hm hw
    apply Lp.ext
    filter_upwards [hr,hq,Lp.coeFn_smul β (BS T x q)] with ω hr hq hsm
    change (β • BS T x q) ω = β * BS T x q ω at hsm
    have he := ColoredHeatPhysicalTarget.physical_scaled_eq
      μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis T x ((q.1,ω),q.2)
    simp only [ColoredHeatPhysicalTarget.fullPotentialCut,ite_eq_left hs,
      ColoredChaosConvolution.coefficient] at he
    exact hr.trans (he.symm.trans (hsm.trans (congrArg (β * ·) hq)).symm)
  · simp only [ColoredSourceSectionSeries.sectionSum,dite_eq_right hs]
    apply Lp.ext
    filter_upwards [Lp.coeFn_zero ℝ 2 P,hq,Lp.coeFn_smul β (BS T x q)] with ω h0 hq hsm
    change (β • BS T x q) ω = β * BS T x q ω at hsm
    have he := ColoredHeatPhysicalTarget.physical_scaled_eq
      μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis T x ((q.1,ω),q.2)
    simp only [ColoredHeatPhysicalTarget.fullPotentialCut,ite_eq_right hs] at he
    exact h0.trans (he.symm.trans (hsm.trans (congrArg (β * ·) hq)).symm)
local notation "B" => ColoredHeatPhysicalTarget.target μ p k r C hu γ hγ hγr hC hD
  u₀ h₀ hb β D basis
local notation "Mean" => HeatInitialProfile.value μ p u₀

/-- The true original predictable creation sum equals β times the SAME physical heat target. -/
abbrev predictable_eq (T : NNReal) (hT : 0 < (T:ℝ)) (x : X) :=
  scaled_of_ae_sections ((ν).prod μ) (GivenSpatialReaderSeries.targetReader μ J D)
    _ (B T x) (CS T x) β
    (ColoredSourceSectionSeries.read_value_ae_sections μ p k r C hu γ hγ hγr hC hD
      u₀ h₀ hb β D basis T hT x)
    (sectionSum_eq_scaled_sample μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis T x)

/-- The actual source chaos value equals its heat mean plus the original target Itô integral. -/
abbrev value_eq (T : NNReal) (hT : 0 < (T:ℝ)) (x : X) :=
  WhiteHeatMildIdentity.linear_mild_identity
    (GivenChronologicalCreation.integral D basis).toLinearMap
    _ (B T x) _ _ β
    (ColoredHeatCreationSum.integral_value μ p k r C hu γ hγ hγr hC hD
      u₀ h₀ hb β D basis T hT x)
    (predictable_eq μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis T hT x)

/-- Every positive original terminal point satisfies the genuine original scalar mild equation. -/
abbrev mild_ae (T : NNReal) (hT : 0 < (T:ℝ)) (x : X) :=
  WhiteHeatMildIdentity.mild_ae_of_classes P _ _ _ _ _ (Mean (T:ℝ) x) β
    (value_eq μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis T hT x)
    (ColoredChaosJointField.field_ae μ p k r C hu γ hγ hγr hC hD
      u₀ h₀ hb β D basis T hT x)
    (PAM.OrderedWienerFull.constant_ae_eq D.indexedNoise (Mean (T:ℝ) x))
    (ColoredHeatPhysicalTarget.integral_target_ae μ p k r C hu γ hγ hγr hC hD
      u₀ h₀ hb β D basis T x)
end BCCK.ColoredHeatMildIdentity

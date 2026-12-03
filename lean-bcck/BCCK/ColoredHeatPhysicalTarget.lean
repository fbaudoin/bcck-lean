module
public import BCCK.ColoredChaosConvolution
public import BCCK.ColoredScalarTerms
public import BCCK.ColoredSourceSectionSeries
/-! # Actual original colored physical target and its canonical sample sections

The genuine finite original scalar term produces its actual predictable target
and the same original scalar Itô value. Its canonical original reader retains
the literal signed potential. The strict heat cutoff handles every endpoint,
including time zero, without evaluating or bounding the heat kernel at zero.
-/
@[expose] public section
open MeasureTheory UniformSpace
open scoped ENNReal NNReal TensorProduct Topology
noncomputable section
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredScalarTermSections
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] {K : X → X → ℝ≥0∞}
  (hK : Measurable (Function.uncurry K)) {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (AdmissibleJointFields.Hilbert μ hK) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ
    (TemporalNoise.Space (AdmissibleJointFields.Hilbert μ hK)))
local notation "ν" => PAM.HilbertStepEnergy.timeMeasure
local notation "J" => AdmissibleJointFields.spatial μ hK

/-- The original finite scalar term retains its literal physical sample sections. -/
theorem target_sections (e : ColoredScalarTerms.Term μ hK D) :
    ∀ᵐ q ∂(ν).prod μ,
      (GivenSpatialTimeSections.read μ J D (ColoredScalarTerms.target basis e).val q
        : Ω → ℝ) =ᵐ[P]
      (fun ω ↦ ColoredScalarTerms.physical e ((q.1,ω),q.2)) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hr := GivenSpatialTimeSections.read_sections μ J D (ColoredScalarTerms.target basis e).val
  have hp := (SampleL2Sections.measurePreserving_shuffle ν P μ).quasiMeasurePreserving.ae
    (ColoredScalarTerms.target_ae basis e)
  have hp' := Measure.ae_ae_of_ae_prod hp
  filter_upwards [hr,hp'] with q hr hp
  exact hr.trans hp
end BCCK.ColoredScalarTermSections

namespace BCCK.ColoredHeatPhysicalTarget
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

/-- The actual predictable target of the genuine original colored heat scalar term. -/
def target (T : NNReal) (x : X) : GivenChronologicalCreation.Target D := by
  have e := E T x
  have u := ColoredScalarTerms.target basis e
  exact u

/-- Canonical original sample-L² sections of the actual colored physical target. -/
def sample (T : NNReal) (x : X) : Lp (Lp ℝ 2 P) 2 ((ν).prod μ) :=
  GivenSpatialReaderSeries.targetReader μ J D (target μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis T x)

/-- The actual selected colored heat target retains its original physical field. -/
theorem target_sections (T : NNReal) (x : X) :
    ∀ᵐ q ∂(ν).prod μ,
      (sample μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis T x q : Ω → ℝ) =ᵐ[P]
      (fun ω ↦ ColoredScalarTerms.physical (E T x) ((q.1,ω),q.2)) := by
  let e := E T x
  let helper := ColoredScalarTermSections.target_sections μ hRK D basis
  simp (config := {instances := true}) only [ColoredRandomizedPrior.realInner_eq] at e helper ⊢
  have h := helper e
  simp (config := {instances := true}) only [sample,target,e,
    GivenSpatialReaderSeries.targetReader,ColoredRandomizedPrior.realInner_eq] at h ⊢
  exact h

/-- The SAME original target Itô integral equals the actual original scalar terminal process. -/
theorem integral_target_ae (T : NNReal) (x : X) :
    GivenChronologicalCreation.integral D basis
      (target μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis T x) =ᵐ[P]
      ColoredScalarTerms.value basis (E T x) := by
  exact ColoredScalarTerms.value_ae basis (E T x)

/-- The actual selected scalar term has its literal original heat-weighted potential. -/
theorem physical_eq_literal (T : NNReal) (x : X) (q : (NNReal × Ω) × X) :
    ColoredScalarTerms.physical (E T x) q =
      if 0 < q.1.1 ∧ q.1.1 ≤ T then
        ∫ y, (RK q.2 y).toReal *
          (AdditiveHeatConvolution.kernel p T x ((q.1.1:ℝ),y) * U (((q.1.1:ℝ),q.1.2),y)) ∂μ
      else 0 := rfl

/-- The literal strict-cutoff signed potential with the original source coupling. -/
def fullPotentialCut (T : NNReal) (x : X) (q : (NNReal × Ω) × X) : ℝ :=
  if 0 < (q.1.1:ℝ) ∧ (q.1.1:ℝ) < T then
    ∫ y, ColoredHeatPriorPotential.spatialWeight p γ β (T-(q.1.1:ℝ)) x q.2 y *
      U (((q.1.1:ℝ),q.1.2),y) ∂μ
  else 0

/-- The source-coupled potential is exactly β times the actual finite physical field. -/
theorem physical_scaled_eq (T : NNReal) (x : X) (q : (NNReal × Ω) × X) :
    β * ColoredScalarTerms.physical (E T x) q =
      fullPotentialCut μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis T x q := by
  rw [physical_eq_literal]
  by_cases hs : 0 < (q.1.1:ℝ) ∧ (q.1.1:ℝ) < T
  · have hn : 0 < q.1.1 ∧ q.1.1 ≤ T :=
      ⟨by exact_mod_cast hs.1,by exact_mod_cast hs.2.le⟩
    simp only [fullPotentialCut,ite_eq_left hn,
      AdditiveHeatConvolution.kernel,Set.mem_Ioo,ite_eq_left hs]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun y ↦ by
      dsimp only [ColoredHeatPriorPotential.spatialWeight]
      ring)
  · simp only [fullPotentialCut,ite_eq_right hs]
    by_cases hn : 0 < q.1.1 ∧ q.1.1 ≤ T
    · simp only [ite_eq_left hn,AdditiveHeatConvolution.kernel,Set.mem_Ioo,ite_eq_right hs,
        zero_mul,integral_zero,mul_zero]
    · simp only [ite_eq_right hn,mul_zero]
end BCCK.ColoredHeatPhysicalTarget

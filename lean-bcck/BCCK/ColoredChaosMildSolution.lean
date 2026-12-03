module
public import BCCK.ColoredHeatMildIdentity
public import BCCK.ColoredScalarTermProcess
/-! # Complete original colored mild construction with a verified initial extension

The actual original colored chaos field, its literal heat-weighted scalar
integrands and its SAME original finite Itô processes satisfy all positive-time
source mild clauses. The NN-time extension also retains the prescribed raw
initial datum and the genuine empty-horizon integral. No uniqueness or Hölder
claim is added; source R_+ means strictly positive time.
-/
@[expose] public section
open MeasureTheory UniformSpace
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 900000
namespace BCCK.ColoredChaosMildSolution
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



local notation "F" => ColoredChaosJointField.field μ p k r C hu γ hγ hγr hC hD
  u₀ h₀ hb β D basis

/-- The actual original colored heat scalar integral at terminal zero is zero a.e. -/
theorem term_zero_ae (x : X) :
    ColoredScalarTerms.value basis (E (0 : NNReal) x) =ᵐ[P] (fun _ ↦ 0) := by
  exact ColoredScalarTermZero.value_zero μ hRK D basis (E (0 : NNReal) x) rfl

/-- The chosen raw initial value satisfies the genuine empty-horizon mild identity. -/
theorem mild_zero_ae (x : X) :
    (fun ω ↦ F ((0,x),ω)) =ᵐ[P]
      (fun ω ↦ u₀ x + β * ColoredScalarTerms.value basis (E (0 : NNReal) x) ω) := by
  filter_upwards [term_zero_ae μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis x]
    with ω hz
  simp only [ColoredChaosJointField.field_zero,hz,mul_zero,add_zero]

/-- The actual original colored mild identity extends to every NN terminal, including zero. -/
theorem mild_ae_all (T : NNReal) (x : X) :
    (fun ω ↦ F (((T:ℝ),x),ω)) =ᵐ[P]
      (fun ω ↦ HeatInitialProfile.value μ p u₀ T x +
        β * ColoredScalarTerms.value basis (E T x) ω) := by
  by_cases hT : 0 < (T:ℝ)
  · exact ColoredHeatMildIdentity.mild_ae μ p k r C hu γ hγ hγr hC hD
      u₀ h₀ hb β D basis T hT x
  · have hz : T = 0 := by
      exact_mod_cast le_antisymm (le_of_not_gt hT) T.coe_nonneg
    subst T
    simpa only [NNReal.coe_zero,HeatInitialProfile.value_zero] using
      mild_zero_ae μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis x
local notation "Φ" => (fun (T : NNReal) (x : X) ↦
  RandomCovarianceEnergy.temporalWeighted (AdditiveHeatConvolution.kernel p T x) U)

/-- The SAME original fixed-terminal scalar process of the literal colored heat coefficient. -/
def process (T : NNReal) (x : X) : NNReal → Ω → ℝ :=
  ColoredScalarTermProcess.process μ hRK D basis (E T x)
local notation "I" => process μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis

/-- The original fixed-terminal scalar value is this same finite process at its horizon. -/
theorem terminal_eq (T : NNReal) (x : X) :
    I T x T = ColoredScalarTerms.value basis (E T x) := rfl

/-- The literal colored heat coefficient has its actual local signed-potential L² class. -/
theorem local_membership (T : NNReal) (x : X) :
    MemLp (AdmissibleJointFields.physical μ (K := RK) (Φ T x)) 2
      (((GivenScalarIntegral.timeMeasure T).prod P).prod μ) :=
  (E T x).membership

/-- The literal original scalar heat coefficient is fully admissible on its actual window. -/
theorem admissible_field (T : NNReal) (x : X) :
    ∀ᵐ q ∂(GivenScalarIntegral.timeMeasure T).prod P,
      AdmissibleTests.Admissible μ RK (fun y ↦ Φ T x (q,y)) :=
  (E T x).admissible_field

/-- Every actual original terminal scalar integral genuinely belongs to L²(P). -/
theorem memLp_terminal (T : NNReal) (x : X) : MemLp (I T x T) 2 P :=
  ColoredScalarTermProcess.memLp_terminal μ hRK D basis (E T x)

/-- The actual original terminal integral has finite second moment. -/
theorem integrable_sq_terminal (T : NNReal) (x : X) :
    Integrable (fun ω ↦ I T x T ω ^ 2) P :=
  (memLp_terminal μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis T x).integrable_sq

/-- Every selected sample path is continuous in integration time for this fixed terminal. -/
theorem continuous_process (T : NNReal) (x : X) (ω : Ω) :
    Continuous (fun s ↦ I T x s ω) :=
  ColoredScalarTermProcess.continuous_process μ hRK D basis (E T x) ω

/-- The fixed-terminal integral process is a martingale in the SAME original filtration. -/
theorem martingale_process (T : NNReal) (x : X) :
    Martingale (I T x) D.filtration P :=
  ColoredScalarTermProcess.martingale_process μ hRK D basis (E T x)

/-- The same original colored field and finite scalar processes satisfy all mild clauses
with their verified NN-time initial extension; no competitor envelope is assumed. -/
theorem solution :
    Measurable (fun q : (NNReal × X) × Ω ↦ F (((q.1.1:ℝ),q.1.2),q.2)) ∧
    (∀ x, Adapted D.filtration (fun t : NNReal ↦ fun ω ↦ F (((t:ℝ),x),ω))) ∧
    (∀ (T : NNReal) x, MemLp (AdmissibleJointFields.physical μ (K := RK) (Φ T x)) 2
      (((GivenScalarIntegral.timeMeasure T).prod P).prod μ)) ∧
    (∀ (T : NNReal) x, ∀ᵐ q ∂(GivenScalarIntegral.timeMeasure T).prod P,
      AdmissibleTests.Admissible μ RK (fun y ↦ Φ T x (q,y))) ∧
    (∀ (T : NNReal) x, MemLp (I T x T) 2 P) ∧
    (∀ (T : NNReal) x, (fun ω ↦ F (((T:ℝ),x),ω)) =ᵐ[P]
      (fun ω ↦ HeatInitialProfile.value μ p u₀ T x + β * I T x T ω)) ∧
    (∀ x ω, F ((0,x),ω) = u₀ x) := by
  refine ⟨?_,?_,local_membership μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis,
    admissible_field μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis,
    memLp_terminal μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis,?_,?_⟩
  · exact (ColoredChaosJointField.measurable_field μ p k r C hu γ hγ hγr hC hD
      u₀ h₀ hb β D basis).comp (by fun_prop)
  · exact ColoredChaosAdapted.adapted_field μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis
  · exact mild_ae_all μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis
  · exact ColoredChaosJointField.field_zero μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis
end BCCK.ColoredChaosMildSolution

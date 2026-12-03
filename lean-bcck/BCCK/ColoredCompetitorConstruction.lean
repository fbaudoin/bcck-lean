module
public import BCCK.ColoredMildCompetitor

/-! # The original colored chaos field belongs to the general colored solution class -/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

namespace BCCK.ColoredCompetitorConstruction
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2 * γ < r) (hC : 0 ≤ C)
  (hD : 0 < 1 + 2 * γ - r)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (β : ℝ)
  {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p k.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p k.measurable)))

local notation "F" => ColoredChaosJointField.field μ p k r C hu γ hγ hγr hC hD
  u₀ h₀ hb β D basis
local notation "E" => ColoredChaosConvolution.term μ p k r C hu γ hγ hγr hC hD
  u₀ h₀ hb β D basis
local notation "hRK" => RieszKernel.measurable γ p k.measurable

/-- The actual original constructed field, using the nonnegative time coordinate. -/
def value (q : (ℝ≥0 × X) × Ω) : ℝ := F (((q.1.1 : ℝ),q.1.2),q.2)

local notation "U" => value μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis

/-- Its literal integrand agrees with the already constructed finite colored term. -/
theorem integrand_eq (T : ℝ≥0) (x : X) :
    ColoredMildCompetitor.integrand p U T x = (E T x).field := by
  funext q
  by_cases ht : 0 < q.1.1 ∧ q.1.1 < (T : ℝ)
  · change AdditiveHeatConvolution.kernel p T x (q.1.1,q.2) *
        F (((q.1.1.toNNReal : ℝ),q.2),q.1.2) =
        AdditiveHeatConvolution.kernel p T x (q.1.1,q.2) * F ((q.1.1,q.2),q.1.2)
    rw [Real.coe_toNNReal q.1.1 ht.1.le]
  · change AdditiveHeatConvolution.kernel p T x (q.1.1,q.2) *
        F (((q.1.1.toNNReal : ℝ),q.2),q.1.2) =
        AdditiveHeatConvolution.kernel p T x (q.1.1,q.2) * F ((q.1.1,q.2),q.1.2)
    simp [AdditiveHeatConvolution.kernel, ht]

/-- The original constructed field satisfies the general colored integrability data. -/
def field : ColoredMildCompetitor.Field μ p k.measurable γ D where
  value := U
  measurable_value := (ColoredChaosJointField.measurable_field μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis).comp (by fun_prop)
  adapted_value := ColoredChaosAdapted.adapted_field μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis
  membership := fun T x ↦ (integrand_eq μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis T x).symm
    ▸ (E T x).membership
  admissible := fun T x ↦ (integrand_eq μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis T x).symm
    ▸ (E T x).admissible_field

local notation "F₀" => field μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis
local notation "TERM" => ColoredMildCompetitor.term μ p k.measurable γ D F₀

/-- Both constructions use the same original terminal integral at every parameter. -/
theorem integral_ae (T : ℝ≥0) (x : X) :
    ColoredScalarTerms.value basis (E T x) =ᵐ[P] ColoredScalarTerms.value basis (TERM T x) := by
  apply ColoredScalarTerms.value_ae_of_physical_eq basis
  apply Filter.Eventually.of_forall
  intro q
  have he := integrand_eq μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis T x
  change ColoredScalarProduct.physical μ T (E T x).field q =
    ColoredScalarProduct.physical μ T (ColoredMildCompetitor.integrand p U T x) q
  rw [he]

/-- The genuine original chaos construction is a member of the colored solution class. -/
def constructed : ColoredMildCompetitor.Solution μ p k.measurable γ D basis u₀ β where
  toField := F₀
  mild := fun T x ↦ (ColoredChaosMildSolution.mild_ae_all μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis T x).trans
      ((integral_ae μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis T x).mono
        (fun _ h ↦ congrArg (fun v ↦ HeatInitialProfile.value μ p u₀ T x + β * v) h))
end BCCK.ColoredCompetitorConstruction

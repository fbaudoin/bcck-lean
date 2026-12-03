module
public import BCCK.WhiteHeatMildIdentity
public import BCCK.WhiteChaosZeroConvolution
/-! # A genuine original white mild solution at every nonnegative terminal time

The SAME jointly measurable adapted chaos field has a genuine original finite
scalar Itô process for its literal physical heat coefficient at EVERY terminal
parameter. Its local physical L², terminal finite second moment and mild equation
are derived, including terminal zero with its supplied initial representative.
The identical original divergence equals that same scalar integral. Full-class
uniqueness and colored-noise applications remain separate obligations.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteChaosMildSolution
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧ (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x, p t x x ≤ C * t ^ (-r))
  (hr : r < 1) (hC : 0 ≤ C) (β : ℝ)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))

local notation "U" => WhiteChaosConvolution.coefficient μ p hp hn hmass hsym hCK r C hu hr hC
  β u₀ h₀ hb D basis
local notation "Φ" => (fun (t : ℝ) (x : X) ↦
  RandomCovarianceEnergy.temporalWeighted (AdditiveHeatConvolution.kernel p t x) U)

/-- Every actual nonnegative terminal heat coefficient has local physical white L². -/
theorem local_membership (T : ℝ≥0) (x : X) :
    MemLp (Φ T x) 2 (((GivenWhiteScalarIntegral.timeMeasure T).prod P).prod μ) := by
  by_cases ht : 0 < (T : ℝ)
  · exact WhiteChaosConvolution.local_membership μ p hp hn hmass hsym hCK r C hu hr hC
      β u₀ h₀ hb D basis T ht x
  · have he : T = 0 := by exact_mod_cast le_antisymm (le_of_not_gt ht) T.coe_nonneg
    subst T
    exact WhiteChaosZeroConvolution.memLp_integrand μ p hp hn hmass hsym hCK r C hu hr hC
      β u₀ h₀ hb D basis x

local notation "M" => local_membership μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis
local notation "J" => WhiteChaosConvolution.measurable_scalar μ p hp hn hmass hsym hCK
  r C hu hr hC β u₀ h₀ hb D basis
local notation "A" => WhiteChaosConvolution.adapted_scalar μ p hp hn hmass hsym hCK
  r C hu hr hC β u₀ h₀ hb D basis

/-- The SAME original scalar Itô construction at every nonnegative terminal time. -/
def process (T : ℝ≥0) (x : X) : ℝ≥0 → Ω → ℝ :=
  GivenWhiteScalarIntegral.process μ D basis T (Φ T x) (M T x) (J T x) (A T x)
local notation "I" => process μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis

/-- At positive terminals this is exactly the already verified original process. -/
theorem process_positive (T : ℝ≥0) (ht : 0 < (T : ℝ)) (x : X) :
    I T x = WhiteChaosConvolution.process μ p hp hn hmass hsym hCK r C hu hr hC
      β u₀ h₀ hb D basis T ht x := rfl

/-- At terminal zero this is exactly the genuinely constructed original empty-horizon process. -/
theorem process_zero (x : X) :
    I 0 x = WhiteChaosZeroConvolution.process μ p hp hn hmass hsym hCK r C hu hr hC
      β u₀ h₀ hb D basis x := rfl

/-- The actual original field satisfies the mild equation at EVERY nonnegative terminal. -/
theorem mild_ae (T : ℝ≥0) (x : X) :
    (fun ω ↦ U (((T : ℝ),ω),x)) =ᵐ[P]
      (fun ω ↦ HeatInitialProfile.value μ p u₀ (T : ℝ) x + β * I T x T ω) := by
  by_cases ht : 0 < (T : ℝ)
  · rw [process_positive μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis T ht x]
    exact WhiteHeatMildIdentity.mild_ae μ p hp hn hmass hsym hCK r C hu hr hC
      β u₀ h₀ hb D basis T ht x
  · have he : T = 0 := by exact_mod_cast le_antisymm (le_of_not_gt ht) T.coe_nonneg
    subst T
    rw [process_zero]
    simpa only [NNReal.coe_zero, HeatInitialProfile.value_zero] using
      WhiteChaosZeroConvolution.initial_integral_ae μ p hp hn hmass hsym hCK r C hu hr hC
        β u₀ h₀ hb D basis x

/-- Every actual terminal integral has finite second moment on the original law. -/
theorem memLp_terminal (T : ℝ≥0) (x : X) : MemLp (I T x T) 2 P := by
  obtain ⟨z,_,he⟩ := ScalarSkorohod.White.exists_value μ D basis T (Φ T x) (M T x) (J T x) (A T x)
  exact (Lp.memLp z.val).ae_eq he

/-- Every actual terminal square is integrable. -/
theorem integrable_sq_terminal (T : ℝ≥0) (x : X) :
    Integrable (fun ω ↦ I T x T ω ^ 2) P :=
  (memLp_terminal μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis T x).integrable_sq

/-- The selected original finite integral has continuous sample paths. -/
theorem continuous_process (T : ℝ≥0) (x : X) (ω : Ω) :
    Continuous (fun s ↦ I T x s ω) :=
  GivenWhiteScalarIntegral.continuous_process μ D basis T (Φ T x) (M T x) (J T x) (A T x) ω

/-- Each original fixed-terminal integral process is a martingale in the SAME filtration. -/
theorem martingale_process (T : ℝ≥0) (x : X) : Martingale (I T x) D.filtration P :=
  GivenWhiteScalarIntegral.martingale_process μ D basis T (Φ T x) (M T x) (J T x) (A T x)

/-- The actual original white energy identity holds at every terminal, including zero. -/
theorem process_energy (T : ℝ≥0) (x : X) :
    (∫ ω, I T x T ω ^ 2 ∂P) =
      ∫ q : ℝ × Ω, ∫ y, Φ T x (q,y) ^ 2 ∂μ ∂(GivenWhiteScalarIntegral.timeMeasure T).prod P :=
  GivenWhiteScalarIntegral.process_energy μ D basis T (Φ T x) (M T x) (J T x) (A T x) T le_rfl

/-- The SAME original adjoint divergence equals the SAME original finite scalar integral. -/
theorem divergence_ae (T : ℝ≥0) (x : X) :
    (GaussianDivergence.divergence D basis
      ⟨ScalarSkorohod.White.temporal μ D T (Φ T x) (M T x),
        ScalarSkorohod.White.mem_domain μ D basis T (Φ T x) (M T x) (J T x) (A T x)⟩).val
      =ᵐ[P] I T x T :=
  ScalarSkorohod.White.divergence_ae μ D basis T (Φ T x) (M T x) (J T x) (A T x)

/-- All clauses of the original white mild-solution definition hold for this actual construction. -/
theorem solution :
    Measurable (fun q : (ℝ≥0 × X) × Ω ↦ U (((q.1.1 : ℝ),q.2),q.1.2)) ∧
    (∀ x, Adapted D.filtration (fun t : ℝ≥0 ↦ fun ω ↦ U (((t : ℝ),ω),x))) ∧
    (∀ (T : ℝ≥0) x, MemLp (Φ T x) 2 (((GivenWhiteScalarIntegral.timeMeasure T).prod P).prod μ)) ∧
    (∀ (T : ℝ≥0) x, MemLp (I T x T) 2 P) ∧
    (∀ (T : ℝ≥0) x, (fun ω ↦ U (((T : ℝ),ω),x)) =ᵐ[P]
      (fun ω ↦ HeatInitialProfile.value μ p u₀ (T : ℝ) x + β * I T x T ω)) ∧
    (∀ x ω, U ((0,ω),x) = u₀ x) := by
  refine ⟨WhiteChaosAdapted.measurable_nnField μ p hp hn hmass hsym hCK r C hu hr hC
    β u₀ h₀ hb D basis, ?_, M, ?_, ?_, ?_⟩
  · exact WhiteChaosAdapted.adapted_field μ p hp hn hmass hsym hCK r C hu hr hC
      β u₀ h₀ hb D basis
  · exact memLp_terminal μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis
  · exact mild_ae μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis
  · exact WhiteChaosZeroConvolution.field_zero μ p hp hn hmass hsym hCK r C hu hr hC
      β u₀ h₀ hb D basis

end BCCK.WhiteChaosMildSolution

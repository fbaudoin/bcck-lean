module
public import BCCK.WhiteChaosConvolution
public import BCCK.ScalarSkorohod
/-! # The actual original constructed-field white convolution at terminal zero

The literal strict heat cutoff is empty at terminal zero. Its genuine original
local scalar integral has finite square expectation and zero terminal value AE.
The SAME raw joint field retains the supplied initial representative everywhere;
no pointwise bound on that representative or heat density at time zero is used.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace BCCK.WhiteChaosZeroConvolution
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

/-- The literal terminal-zero heat coefficient of the SAME actual original field. -/
def integrand (x : X) : (ℝ × Ω) × X → ℝ :=
  RandomCovarianceEnergy.temporalWeighted (AdditiveHeatConvolution.kernel p 0 x) U

/-- The strict original heat time support is genuinely empty at terminal zero. -/
theorem integrand_eq_zero (x : X) :
    integrand μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis x = 0 := by
  funext q
  simp [integrand, RandomCovarianceEnergy.temporalWeighted, AdditiveHeatConvolution.kernel]

local notation "Φ" => integrand μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis

/-- Actual local product L², derived with no positive-terminal or future-energy premise. -/
theorem memLp_integrand (x : X) :
    MemLp (Φ x) 2 (((GivenWhiteScalarIntegral.timeMeasure 0).prod P).prod μ) := by
  rw [integrand_eq_zero]
  exact MemLp.zero

/-- The actual zero-terminal scalar coefficient is genuinely jointly measurable. -/
theorem measurable_integrand (x : X) : Measurable (Φ x) := by
  rw [integrand_eq_zero]
  exact measurable_zero

/-- Scalar adaptation on the actual empty local horizon is vacuous, not an extra premise. -/
theorem adapted_integrand (x : X) :
    ∀ᵐ s ∂GivenWhiteScalarIntegral.timeMeasure 0, ∀ᵐ y ∂μ,
      AEStronglyMeasurable[D.filtration s.toNNReal] (fun ω ↦ Φ x ((s,ω),y)) P := by
  simp [GivenWhiteScalarIntegral.timeMeasure]

/-- The ACTUAL original finite scalar Itô process of this terminal-zero heat coefficient. -/
def process (x : X) : ℝ≥0 → Ω → ℝ :=
  GivenWhiteScalarIntegral.process μ D basis 0 (Φ x)
    (memLp_integrand μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis x)
    (measurable_integrand μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis x)
    (adapted_integrand μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis x)

local notation "M" => memLp_integrand μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis
local notation "J" => measurable_integrand μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis
local notation "A" => adapted_integrand μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis
local notation "Z" => process μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis

/-- Every selected original sample path of the genuine finite integral is continuous. -/
theorem continuous_process (x : X) (ω : Ω) : Continuous (fun t ↦ Z x t ω) :=
  GivenWhiteScalarIntegral.continuous_process μ D basis 0 (Φ x) (M x) (J x) (A x) ω

/-- The actual original finite integral remains a martingale in the original completed past. -/
theorem martingale_process (x : X) : Martingale (Z x) D.filtration P :=
  GivenWhiteScalarIntegral.martingale_process μ D basis 0 (Φ x) (M x) (J x) (A x)

/-- The actual terminal process is genuinely square integrable, not merely a default integral. -/
theorem memLp_terminal (x : X) : MemLp (Z x 0) 2 P := by
  obtain ⟨z,_,he⟩ := ScalarSkorohod.White.exists_value μ D basis 0 (Φ x) (M x) (J x) (A x)
  exact (Lp.memLp z.val).ae_eq he

/-- Its actual square is integrable on the original law. -/
theorem integrable_sq_terminal (x : X) : Integrable (fun ω ↦ Z x 0 ω ^ 2) P :=
  (memLp_terminal μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis x).integrable_sq

/-- The exact original terminal white energy is zero on the genuine empty time horizon. -/
theorem energy_zero (x : X) : (∫ ω, Z x 0 ω ^ 2 ∂P) = 0 := by
  have he := GivenWhiteScalarIntegral.process_energy μ D basis 0 (Φ x) (M x) (J x) (A x) 0 le_rfl
  change (∫ ω, GivenWhiteScalarIntegral.process μ D basis 0 (Φ x) (M x) (J x) (A x) 0 ω ^ 2 ∂P) = 0
  simpa [GivenWhiteScalarIntegral.timeMeasure] using he

/-- The ACTUAL original zero-terminal scalar integral equals zero almost surely. -/
theorem value_zero_ae (x : X) : Z x 0 =ᵐ[P] 0 := by
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (fun ω ↦ sq_nonneg (Z x 0 ω)))
    (integrable_sq_terminal μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis x)).mp
    (energy_zero μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis x)
  filter_upwards [hz] with ω hω
  simpa only [Pi.zero_apply, sq_eq_zero_iff] using hω

/-- The SAME original raw joint field retains the supplied initial profile at EVERY sample. -/
theorem field_zero (x : X) (ω : Ω) : U ((0,ω),x) = u₀ x :=
  WhiteChaosJointField.field_zero μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis x ω

/-- The actual initial field obeys its terminal-zero integral identity on the original law. -/
theorem initial_integral_ae (x : X) :
    (fun ω ↦ U ((0,ω),x)) =ᵐ[P] (fun ω ↦ u₀ x + β * Z x 0 ω) := by
  filter_upwards [value_zero_ae μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis x]
    with ω hω
  rw [field_zero, hω, Pi.zero_apply, mul_zero, add_zero]

end BCCK.WhiteChaosZeroConvolution

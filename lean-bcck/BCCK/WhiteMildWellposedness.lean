module
public import BCCK.WhiteChaosMildSolution
public import BCCK.WhiteMildChaosCoefficients
/-! # Existence and uniqueness in the original white mild solution class

The actual constructed field is packaged as WhiteMildCompetitor.Solution on
its original given-noise probability space. Literal raw integrand equality
identifies the selected finite-horizon scalar processes, including terminal
zero. Uniqueness means almost-sure equality at each fixed time and point; no
simultaneous null set, raw-structure uniqueness, or colored-noise claim occurs.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.WhiteMildWellposedness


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
local notation "Φ" => (fun (T : ℝ≥0) (x : X) ↦
  RandomCovarianceEnergy.temporalWeighted (AdditiveHeatConvolution.kernel p T x) U)

/-- The same chosen constructed joint field, read at nonnegative time. -/
def value (q : (ℝ≥0 × X) × Ω) : ℝ := U (((q.1.1 : ℝ), q.2), q.1.2)
local notation "V" => value μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis

/-- The literal competitor integrand equals the original constructed heat coefficient. -/
theorem integrand_eq (T : ℝ≥0) (x : X) :
    WhiteMildCompetitor.integrand p V T x = Φ T x := by
  funext q
  change AdditiveHeatConvolution.kernel p T x (q.1.1, q.2) *
    U (((q.1.1.toNNReal : ℝ), q.1.2), q.2) =
      AdditiveHeatConvolution.kernel p T x (q.1.1, q.2) * U ((q.1.1, q.1.2), q.2)
  by_cases hs : q.1.1 ∈ Ioo (0 : ℝ) T
  · exact congrArg (fun a : ℝ ↦ AdditiveHeatConvolution.kernel p T x (q.1.1, q.2) * a)
      (congrArg (fun s : ℝ ↦ U ((s, q.1.2), q.2)) (Real.coe_toNNReal q.1.1 hs.1.le))
  · have hk : AdditiveHeatConvolution.kernel p T x (q.1.1, q.2) = 0 := ite_eq_right hs
    rw [hk, zero_mul, zero_mul]

/-- The actual field has precisely the original local-energy and adaptedness properties. -/
def field : WhiteMildCompetitor.Field μ p D where
  value := V
  measurable := WhiteChaosAdapted.measurable_nnField μ p hp hn hmass hsym hCK r C hu hr hC
    β u₀ h₀ hb D basis
  adapted := WhiteChaosAdapted.adapted_field μ p hp hn hmass hsym hCK r C hu hr hC
    β u₀ h₀ hb D basis
  membership T x := by
    rw [integrand_eq]
    exact WhiteChaosMildSolution.local_membership μ p hp hn hmass hsym hCK r C hu hr hC
      β u₀ h₀ hb D basis T x
local notation "F" => field μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis

/-- The selected original scalar processes agree as functions, at every terminal. -/
theorem process_eq (T : ℝ≥0) (x : X) :
    WhiteMildCompetitor.process μ p hp D basis F T x =
      WhiteChaosMildSolution.process μ p hp hn hmass hsym hCK r C hu hr hC
        β u₀ h₀ hb D basis T x := by
  unfold WhiteMildCompetitor.process WhiteChaosMildSolution.process
  congr 1
  exact integrand_eq μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis T x

/-- The constructed field is a solution in the same unrestricted original white class. -/
def constructed : WhiteMildCompetitor.Solution μ p hp D basis u₀ β where
  toField := F
  mild T x := by
    have he := WhiteChaosMildSolution.mild_ae μ p hp hn hmass hsym hCK r C hu hr hC
      β u₀ h₀ hb D basis T x
    have hpj := process_eq μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis T x
    exact he.trans (Eventually.of_forall (fun ω ↦
      congrArg (fun f : ℝ≥0 → Ω → ℝ ↦ HeatInitialProfile.value μ p u₀ (T : ℝ) x + β * f T ω)
        hpj.symm))
local notation "S" => constructed μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis

/-- There exists the chosen constructed solution, and every solution in the same
class agrees with it almost surely at each fixed nonnegative time and point. -/
theorem exists_ae_unique : ∃ s : WhiteMildCompetitor.Solution μ p hp D basis u₀ β,
    (∀ (T : ℝ≥0) (x : X) (ω : Ω), s.value ((T, x), ω) = V ((T, x), ω)) ∧
    (∀ v : WhiteMildCompetitor.Solution μ p hp D basis u₀ β, ∀ (T : ℝ≥0) (x : X),
      (fun ω ↦ s.value ((T, x), ω)) =ᵐ[P] (fun ω ↦ v.value ((T, x), ω))) := by
  refine ⟨S, ?_, ?_⟩
  · intro T x ω
    rfl
  · intro v T x
    exact WhiteMildChaosCoefficients.unique μ p hp hn hmass hsym hCK r C hu hr hC
      β u₀ h₀ hb D basis S v T x

end BCCK.WhiteMildWellposedness

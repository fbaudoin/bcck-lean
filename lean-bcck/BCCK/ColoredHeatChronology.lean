module

public import BCCK.OriginalTemporalChronology
public import BCCK.ColoredHeatKernelSymmetry
public import BCCK.ColoredHeatKernel

/-! # Original colored chronological kernels and their actual Itô coefficients

Full joint covariance test sections and literal heat-chain support give genuine
membership in the original completed chronological range. The original last-row
Itô integral equals the actual factorial-normalized source coefficient on the
unchanged given noise. Exact factorial tensor energy follows as well. Identifying
this constructed row with the physical colored heat convolution is separate.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.ColoredHeatChronology
open PAM.OrderedWienerTensor
private theorem chronological_energy {H Ω : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace Ω]
    {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data H Ω P)
    {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H)) (k : ℕ) (hk : 0 < k)
    (h : GivenChronologicalCreation.Kernel D basis k) :
    (k.factorial : ℝ) * ‖average (TemporalNoise.Space H) k h.val‖ ^ 2 = ‖h.val‖ ^ 2 := by
  have he := MultipleWienerIntegral.norm_integral_sq D basis k h.val
  rw [GivenChronologicalCreation.multiple_integral D basis k hk h,
    (GivenChronologicalCreation.orderedIntegral D basis k).norm_map] at he
  exact he.symm

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2 * γ < r) (hC : 0 ≤ C)
  (hD : 0 < 1 + 2 * γ - r)
  (u₀ : X → ℝ) (hu₀ : Measurable u₀) (huBound : MemLp u₀ ∞ μ) (β : ℝ)
local notation "hRK" => RieszKernel.measurable γ p hp
local notation "Sob" => RieszSobolev.Sobolev μ γ p hp
local notation "Cut" =>
  RieszProductCutoffs.admissible_cutoff μ p hp hn hmass r C hu hsym hCK γ hγ h2γr
local notation "Vect" => CovarianceTemporalTests.vector μ hRK (spanningSets μ)
  (measurableSet_spanningSets μ) Cut (RieszProductCutoffs.eventually_mem_cutoff μ)
local notation "Kern" => ColoredHeatKernel.tensor μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD
  u₀ hu₀ huBound β
local notation "Ord" => ColoredHeatTensor.tensor μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD
  u₀ hu₀ huBound β

theorem ordered_supported (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    Ord n T hT x ∈ OriginalTemporalChronology.supported Sob n := by
  apply OriginalTemporalChronology.supported_of_real
  have hs := CovarianceTemporalTests.temporal_sections μ hRK (spanningSets μ)
    (measurableSet_spanningSets μ) Cut (RieszProductCutoffs.eventually_mem_cutoff μ) n
    (ColoredHeatKernelSymmetry.orderedTest μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD
      u₀ hu₀ huBound β n T hT x)
  filter_upwards [hs] with a ha hnot
  obtain ⟨hTest, he⟩ := ha
  have hz := ColoredHeatChainSupport.zero_unless_chronological p
    (HeatInitialProfile.value μ p u₀) β n T x a (fun hc ↦ hnot hc.1)
  have hzero : (⟨fun y ↦ ColoredHeatTensor.raw μ p u₀ β n T x (a, y), hTest⟩ :
      AdmissibleTests.space (FiniteProductL2Tensor.tupleMeasure μ n)
        (FiniteFactorKernel.measurable_kernel hRK n)) = 0 := by
    apply Subtype.ext
    exact hz
  apply he.trans
  exact (congrArg (FiniteCovarianceTensor.ofTest μ hRK (spanningSets μ)
    (measurableSet_spanningSets μ) Cut (RieszProductCutoffs.eventually_mem_cutoff μ) n)
    hzero).trans (by simp only [FiniteCovarianceTensor.ofTest, map_zero]; rfl)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p hp) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ
    (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p hp)))

noncomputable def orderedKernel (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    GivenChronologicalCreation.Kernel D basis (n + 1) :=
  ⟨Ord (n + 1) T hT x,
    OriginalTemporalChronology.exists_completed Sob D basis (Nat.succ_pos n)
      (Ord (n + 1) T hT x)
      (ordered_supported μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD
        u₀ hu₀ huBound β (n + 1) T hT x)⟩

local notation "OK" => orderedKernel μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD
  u₀ hu₀ huBound β D basis

/-- Actual original Itô last-row integral equals the literal normalized source coefficient. -/
theorem integral_lift_source (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    GivenChronologicalCreation.integral D basis
      (GivenChronologicalCreation.lift D basis n (OK n T hT x)) =
      MultipleWienerIntegral.integral D basis (n + 1) (Kern n T hT x) := by
  have hi := GivenChronologicalCreation.integral_lift_multiple D basis n (OK n T hT x)
  have hk := ColoredHeatKernelSymmetry.kernel_eq_average μ p hp hn hmass hsym hCK r C hu
    γ hγ h2γr hC hD u₀ hu₀ huBound β n T hT x
  exact hi.trans ((MultipleWienerIntegral.integral_average D basis (n + 1)
    (Ord (n + 1) T hT x)).symm.trans
      (congrArg (MultipleWienerIntegral.integral D basis (n + 1)) hk.symm))

include D basis in
/-- Exact completed tensor factorial energy, derived from chronological membership. -/
theorem factorial_norm_kernel_sq (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    ((n + 1).factorial : ℝ) * ‖Kern n T hT x‖ ^ 2 = ‖Ord (n + 1) T hT x‖ ^ 2 := by
  have he := chronological_energy D basis (n + 1) (Nat.succ_pos n) (OK n T hT x)
  have hk := ColoredHeatKernelSymmetry.kernel_eq_average μ p hp hn hmass hsym hCK r C hu
    γ hγ h2γr hC hD u₀ hu₀ huBound β n T hT x
  exact (congrArg (fun f ↦ ((n + 1).factorial : ℝ) * ‖f‖ ^ 2) hk).trans he

end BCCK.ColoredHeatChronology

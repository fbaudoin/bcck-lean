module

public import BCCK.CovarianceTemporalTests
public import BCCK.ColoredHeatKernel

/-! # Genuine completed symmetry of the original colored source kernel

The actual original factorial-normalized heat-kernel tensor is proved equal
to the completed tensor average of the original ordered chain. Its fixed
symmetry and membership in the original full SymmetricPower follow from that
derived identity, without an assumed kernel-intertwining premise.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.ColoredHeatKernelSymmetry
open PAM.OrderedWienerTensor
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

def kernelTest (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    CovarianceTemporalTests.TestSpace μ hRK (n + 1) :=
  ⟨ColoredHeatKernel.rawKernel μ p u₀ β n T x,
    ColoredHeatKernel.kernel_mem μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD
      u₀ hu₀ huBound β n T hT x⟩

def orderedTest (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    CovarianceTemporalTests.TestSpace μ hRK n :=
  ⟨ColoredHeatTensor.raw μ p u₀ β n T x,
    ColoredHeatTensor.measurable_raw μ p hp u₀ hu₀ β n T x,
    ColoredHeatTensor.energy_lt_top μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD
      u₀ hu₀ huBound β n T hT x⟩

theorem kernel_eq_average (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    Kern n T hT x = average (TemporalNoise.Space Sob) (n + 1) (Ord (n + 1) T hT x) := by
  have hraw : CovarianceTemporalTests.averageTest μ hRK (n + 1)
      (orderedTest μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD u₀ hu₀ huBound β
        (n + 1) T hT x) =
      kernelTest μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD u₀ hu₀ huBound β n T hT x := by
    apply Subtype.ext
    funext q
    have he := CovarianceTemporalTests.averageTest_apply μ hRK (n + 1)
      (orderedTest μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD u₀ hu₀ huBound β
        (n + 1) T hT x) q.1 q.2
    have hs := congrFun (ColoredHeatChainSupport.scalarAverage_source p
      (HeatInitialProfile.value μ p u₀) β n T x) q
    exact he.trans hs
  have hv := CovarianceTemporalTests.vector_averageTest μ hRK (spanningSets μ)
    (measurableSet_spanningSets μ) Cut (RieszProductCutoffs.eventually_mem_cutoff μ) (n + 1)
    (orderedTest μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD u₀ hu₀ huBound β
      (n + 1) T hT x)
  exact (congrArg (Vect (n + 1)) hraw).symm.trans hv

theorem kernel_fixed (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X)
    (σ : Equiv.Perm (Fin (n + 1))) :
    permute (TemporalNoise.Space Sob) σ (Kern n T hT x) = Kern n T hT x := by
  have he := kernel_eq_average μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD
    u₀ hu₀ huBound β n T hT x
  exact (congrArg (permute (TemporalNoise.Space Sob) σ) he).trans
    ((permute_average (TemporalNoise.Space Sob) σ (Ord (n + 1) T hT x)).trans he.symm)

def symmetricKernel (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    SymmetricPower (TemporalNoise.Space Sob) (n + 1) :=
  ⟨Kern n T hT x, kernel_fixed μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD
    u₀ hu₀ huBound β n T hT x⟩

end BCCK.ColoredHeatKernelSymmetry

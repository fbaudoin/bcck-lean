module

public import BCCK.CovarianceTemporalTensor
public import BCCK.ColoredHeatChainEnergy
public import BCCK.FiniteRieszTensor

/-! # Actual ordered colored physical heat-chain temporal tensors

Derived full joint absolute energy places the literal ordered heat chain in
the original positive-real temporal Sobolev tensor power. Its raw scalar test
is not confused with its signed potential. Symmetrized source-kernel identity
and colored stochastic recursion remain separate.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace BCCK.ColoredHeatTensor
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

def raw (n : ℕ) (T : ℝ) (x : X) : (Fin n → ℝ) × (Fin n → X) → ℝ :=
  ColoredHeatChainMeasure.separatedChain p (HeatInitialProfile.value μ p u₀) β n T x

include hp hu₀ in
theorem measurable_raw (n : ℕ) (T : ℝ) (x : X) : Measurable (raw μ p u₀ β n T x) := by
  change Measurable (fun q : (Fin n → ℝ) × (Fin n → X) ↦
    WhiteHeatChainRecursion.chain p (HeatInitialProfile.value μ p u₀) β n
      (fun i ↦ (q.1 i, q.2 i)) T x)
  have ht : Measurable (fun q : (Fin n → ℝ) × (Fin n → X) ↦
      fun i : Fin n ↦ (q.1 i, q.2 i)) :=
    Measurable.of_eval (fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  have hm : Measurable (fun q : (Fin n → ℝ) × (Fin n → X) ↦
      ((T, x), fun i : Fin n ↦ (q.1 i, q.2 i))) := measurable_const.prodMk ht
  exact (WhiteHeatChainRecursion.measurable_chain p (HeatInitialProfile.value μ p u₀) β hp
    (HeatInitialProfile.measurable_value μ p hp u₀ hu₀) n).comp hm

include hp hn hmass hsym hCK hu hγ h2γr hC hD hu₀ huBound in
theorem energy_lt_top (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    AdmissibleJointFields.energy (PositiveTimePiL2Equivalence.realMeasure n)
      (FiniteProductL2Tensor.tupleMeasure μ n)
      (K := FiniteFactorKernel.kernel (K := RieszKernel.kernel γ p) n)
      (raw μ p u₀ β n T x) < ∞ :=
  (ColoredHeatChainEnergy.source_energy_bound μ p hp hn hmass hsym hCK r C hu
    γ hγ h2γr hC β u₀ hu₀ huBound 1 zero_lt_one hD n T hT x).trans_lt
    ENNReal.ofReal_lt_top

def tensor (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    HilbertPower (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p hp)) n :=
  CovarianceTemporalTensor.ofEnergy μ (RieszKernel.measurable γ p hp)
    (spanningSets μ) (measurableSet_spanningSets μ)
    (RieszProductCutoffs.admissible_cutoff μ p hp hn hmass r C hu hsym hCK γ hγ h2γr)
    (RieszProductCutoffs.eventually_mem_cutoff μ) n (raw μ p u₀ β n T x)
    (measurable_raw μ p hp u₀ hu₀ β n T x)
    (energy_lt_top μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD
      u₀ hu₀ huBound β n T hT x)

end BCCK.ColoredHeatTensor

module

public import BCCK.ColoredHeatTensor
public import BCCK.CovarianceFieldEnergy

/-! # Actual source ordered colored tensor sections and norm

The genuine finite temporal tensor reads as the original joint covariance
classes. Its norm is the literal product G_(2 gamma) source pairing and obeys
the derived Gamma/Laplace heat-chain bound. Ordered tensor norms carry no
permutation factorial; source symmetrization remains a separate operation.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.ColoredHeatTensorProperties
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
local notation "RK" => RieszKernel.kernel γ p
local notation "hRK" => RieszKernel.measurable γ p hp
local notation "Sob" => RieszSobolev.Sobolev μ γ p hp
local notation "TM" => PositiveTimePiL2Equivalence.realMeasure
local notation "PX" => FiniteProductL2Tensor.tupleMeasure μ
local notation "Cut" =>
  RieszProductCutoffs.admissible_cutoff μ p hp hn hmass r C hu hsym hCK γ hγ h2γr
local notation "Ten" =>
  ColoredHeatTensor.tensor μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD
    u₀ hu₀ huBound β
local notation "Raw" => ColoredHeatTensor.raw μ p u₀ β

def read (n : ℕ) : HilbertPower (TemporalNoise.Space Sob) n ≃ₗᵢ[ℝ]
    Lp (FiniteRieszTensor.Space μ p hp γ n) 2 (TM n) :=
  (TemporalTensorRealization.equivalence Sob n).trans
    (HilbertLpTransport.equivalence (TM n)
      (FiniteRieszTensor.equivalence μ p hp hn hmass r C hu hsym hCK γ hγ h2γr n))

theorem read_tensor (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    read μ p hp hn hmass hsym hCK r C hu γ hγ h2γr n (Ten n T hT x) =
      AdmissibleJointFields.fieldOfEnergy (TM n) (PX n)
        (FiniteFactorKernel.measurable_kernel hRK n) (Raw n T x)
        (ColoredHeatTensor.measurable_raw μ p hp u₀ hu₀ β n T x)
        (ColoredHeatTensor.energy_lt_top μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD
          u₀ hu₀ huBound β n T hT x) :=
  CovarianceTemporalTensor.equivalence_ofEnergy μ hRK (spanningSets μ)
    (measurableSet_spanningSets μ) Cut (RieszProductCutoffs.eventually_mem_cutoff μ) n
    (Raw n T x) (ColoredHeatTensor.measurable_raw μ p hp u₀ hu₀ β n T x)
    (ColoredHeatTensor.energy_lt_top μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD
      u₀ hu₀ huBound β n T hT x)

theorem tensor_sections (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    ∀ᵐ a ∂TM n, ∃ ha : AdmissibleTests.Admissible (PX n)
      (FiniteFactorKernel.kernel (K := RK) n) (fun y ↦ Raw n T x (a, y)),
      read μ p hp hn hmass hsym hCK r C hu γ hγ h2γr n (Ten n T hT x) a =
        SobolevCompletion.embed
          (AdmissiblePotential.transform (PX n) (FiniteFactorKernel.measurable_kernel hRK n))
          ⟨fun y ↦ Raw n T x (a, y), ha⟩ :=
  CovarianceTemporalTensor.ofEnergy_sections μ hRK (spanningSets μ)
    (measurableSet_spanningSets μ) Cut (RieszProductCutoffs.eventually_mem_cutoff μ) n
    (Raw n T x) (ColoredHeatTensor.measurable_raw μ p hp u₀ hu₀ β n T x)
    (ColoredHeatTensor.energy_lt_top μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD
      u₀ hu₀ huBound β n T hT x)

theorem norm_tensor_sq (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    ‖Ten n T hT x‖ ^ 2 = ∫ a, ∫ y, ∫ z,
      Raw n T x (a, y) * Raw n T x (a, z) *
        (∏ i, RieszKernel.kernel (2 * γ) p (y i) (z i)).toReal ∂PX n ∂PX n ∂TM n := by
  have hnorm := (read μ p hp hn hmass hsym hCK r C hu γ hγ h2γr n).norm_map
    (Ten n T hT x)
  rw [read_tensor] at hnorm
  rw [← hnorm, ← real_inner_self_eq_norm_sq]
  have hfin := ColoredHeatTensor.energy_lt_top μ p hp hn hmass hsym hCK r C hu
    γ hγ h2γr hC hD u₀ hu₀ huBound β n T hT x
  have hmeas := ColoredHeatTensor.measurable_raw μ p hp u₀ hu₀ β n T x
  have hm := AdmissibleJointFields.memLp_physical (TM n) (PX n)
    (FiniteFactorKernel.measurable_kernel hRK n) hmeas hfin
  have ha := JointCovarianceEnergy.admissible_ae (PX n)
    (FiniteFactorKernel.measurable_kernel hRK n) (TM n) hmeas hfin
  have he := AdmissibleJointFields.inner_fields (TM n) (PX n)
    (FiniteFactorKernel.measurable_kernel hRK n) hm hm ha ha
  simpa only [AdmissibleJointFields.fieldOfEnergy,
    FiniteRieszTensor.source_covariance μ p hp hn hsym hCK γ hγ n] using he


theorem norm_tensor_sq_le_energy (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    ENNReal.ofReal (‖Ten n T hT x‖ ^ 2) ≤
      ColoredHeatChainMeasure.energy μ p (HeatInitialProfile.value μ p u₀) β (K := RK) n T x := by
  have hnorm := (read μ p hp hn hmass hsym hCK r C hu γ hγ h2γr n).norm_map
    (Ten n T hT x)
  rw [read_tensor] at hnorm
  rw [← hnorm]
  exact CovarianceFieldEnergy.norm_field_sq_le (TM n) (PX n)
    (FiniteFactorKernel.measurable_kernel hRK n)
    (ColoredHeatTensor.measurable_raw μ p hp u₀ hu₀ β n T x)
    (ColoredHeatTensor.energy_lt_top μ p hp hn hmass hsym hCK r C hu γ hγ h2γr hC hD
      u₀ hu₀ huBound β n T hT x)

theorem norm_tensor_sq_bound (ρ : ℝ) (hρ : 0 < ρ)
    (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    ‖Ten n T hT x‖ ^ 2 ≤
      lpNorm u₀ ∞ μ ^ 2 * ColoredHeatChainEnergy.lagConstant γ r C ρ β ^ n *
        Real.exp (ρ * T) := by
  have he := (norm_tensor_sq_le_energy μ p hp hn hmass hsym hCK r C hu
    γ hγ h2γr hC hD u₀ hu₀ huBound β n T hT x).trans
      (ColoredHeatChainEnergy.source_energy_bound μ p hp hn hmass hsym hCK r C hu
        γ hγ h2γr hC β u₀ hu₀ huBound ρ hρ hD n T hT x)
  apply (ENNReal.ofReal_le_ofReal_iff ?_).mp he
  exact mul_nonneg (mul_nonneg (sq_nonneg _)
    (pow_nonneg (ColoredHeatChainEnergy.lagConstant_nonneg r C γ hγ h2γr hC β ρ hρ hD) n))
      (Real.exp_pos _).le

end BCCK.ColoredHeatTensorProperties

module
public import BCCK.FundamentalColoredEnergy
public import BCCK.ColoredHeatKernelSymmetry

/-! # Actual full-test colored endpoint tensors and their normalized variance bound -/

@[expose] public section
open MeasureTheory Set UniformSpace
open scoped ENNReal TensorProduct
noncomputable section
namespace BCCK.FundamentalColoredTensor
open PAM.OrderedWienerTensor

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (β : ℝ)
  (hp : Measurable (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s+t) x y)
  (γ r C : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hC : 0 ≤ C)
  (hD : 0 < 1+2*γ-r)
  (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))

local notation "RK" => RieszKernel.kernel γ p
local notation "hRK" => RieszKernel.measurable γ p hp
local notation "H" => TemporalNoise.Space (RieszSobolev.Sobolev μ γ p hp)
local notation "TM" => PositiveTimePiL2Equivalence.realMeasure
local notation "PX" => FiniteProductL2Tensor.tupleMeasure μ
local notation "FK" => FiniteFactorKernel.kernel (K := RK)
local notation "CovE" => FundamentalColoredHalf.energy μ p β (K := RK)
local notation "Cut" =>
  RieszProductCutoffs.admissible_cutoff μ p hp hn hmass r C hu hsym hCK γ hγ h2γr
local notation "Vect" => CovarianceTemporalTests.vector μ hRK (spanningSets μ)
  (measurableSet_spanningSets μ) Cut (RieszProductCutoffs.eventually_mem_cutoff μ)

omit [SigmaFinite μ] in
def raw (n : ℕ) (T : ℝ) (x y : X) :=
  ColoredHeatChainMeasure.separatedChain p (fun t z ↦ p t z y) β n T x

include hp in
omit [SigmaFinite μ] in
theorem measurable_raw (n : ℕ) (T : ℝ) (x y : X) : Measurable (raw p β n T x y) := by
  have h : Measurable (fun q : (Fin n → ℝ) × (Fin n → X) ↦
      ((T,x,y), fun i : Fin n ↦ (q.1 i,q.2 i))) :=
    measurable_const.prodMk (Measurable.of_eval fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  unfold raw ColoredHeatChainMeasure.separatedChain
  simp_rw [← FundamentalKernel.ordered_eq_chain]
  exact (FundamentalWhiteJoint.measurable_ordered p β hp n).comp h

def orderedTest (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :
    CovarianceTemporalTests.TestSpace μ hRK n :=
  ⟨raw p β n T x y, measurable_raw p β hp n T x y,
    (FundamentalColoredEnergy.damped_energy μ p β hp hn hmass hsym hCK γ r C hγ h2γr hC hD hu
      1 zero_lt_one n T hT x y).trans_lt ENNReal.ofReal_lt_top⟩

local notation "Ord" => orderedTest μ p β hp hn hmass hsym hCK γ r C hγ h2γr hC hD hu
local notation "Avg" => CovarianceTemporalTests.averageTest μ hRK

/-- The original symmetric covariance tensor at the endpoint, in all degrees. -/
def kernel (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) : SymmetricPower H n :=
  ⟨average H n (Vect n (Ord n T hT x y)),
    average_mem H _⟩

local notation "G" => kernel μ p β hp hn hmass hsym hCK γ r C hγ h2γr hC hD hu

theorem kernel_val (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :
    (G n T hT x y).val = Vect n (Avg n (Ord n T hT x y)) :=
  (CovarianceTemporalTests.vector_averageTest μ hRK (spanningSets μ)
    (measurableSet_spanningSets μ) Cut (RieszProductCutoffs.eventually_mem_cutoff μ) n
    (Ord n T hT x y)).symm

theorem factorial_norm_le (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :
    ENNReal.ofReal ((n.factorial : ℝ)*‖G n T hT x y‖^2) ≤ CovE n T x y := by
  let f := Avg n (Ord n T hT x y)
  let e := CovarianceTemporalTensor.equivalence μ hRK (spanningSets μ)
    (measurableSet_spanningSets μ) Cut (RieszProductCutoffs.eventually_mem_cutoff μ) n
  have h := e.norm_map (Vect n f)
  change ‖e (Vect n f)‖ = ‖Vect n f‖ at h
  have he := CovarianceTemporalTensor.equivalence_ofEnergy μ hRK (spanningSets μ)
    (measurableSet_spanningSets μ) Cut (RieszProductCutoffs.eventually_mem_cutoff μ) n f
    f.property.1 f.property.2
  change e (Vect n f) = _ at he
  rw [he] at h
  have hb := CovarianceFieldEnergy.norm_field_sq_le (TM n) (PX n)
    (FiniteFactorKernel.measurable_kernel hRK n) f.property.1 f.property.2
  rw [h] at hb
  have ha := FiniteJointCovariance.scalarAverage_energy μ hRK n (Ord n T hT x y).property
    (ColoredHeatChainSupport.slot_unique p (fun t z ↦ p t z y) β n T x)
  have ha' : (f : (Fin n → ℝ) × (Fin n → X) → ℝ) =
      FiniteJointCovariance.scalarAverage n (Ord n T hT x y) := by
    funext q
    exact CovarianceTemporalTests.averageTest_apply μ hRK n (Ord n T hT x y) q.1 q.2
  rw [← ha'] at ha
  change AdmissibleJointFields.energy (TM n) (PX n) (K := FK n) f =
    ENNReal.ofReal ((n.factorial : ℝ)⁻¹)*CovE n T x y at ha
  rw [ha] at hb
  have hf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hc : ENNReal.ofReal (n.factorial:ℝ)*ENNReal.ofReal ((n.factorial:ℝ)⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul hf.le,mul_inv_cancel₀ hf.ne',ENNReal.ofReal_one]
  have hfin := mul_le_mul' (le_rfl : ENNReal.ofReal (n.factorial:ℝ) ≤ _) hb
  rw [← mul_assoc,hc,one_mul,← ENNReal.ofReal_mul hf.le] at hfin
  change ENNReal.ofReal ((n.factorial : ℝ)*‖(G n T hT x y).val‖^2) ≤ _
  rw [kernel_val]
  exact hfin

end BCCK.FundamentalColoredTensor

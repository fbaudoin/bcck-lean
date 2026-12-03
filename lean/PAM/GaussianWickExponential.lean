module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Compensated Gaussian exponentials on abstract isonormal Hilbert domains

Scalar Gaussian laws give integrability and exact moments at every real order.
The Hilbert version uses an actual linear isometry into probability L² with its
centered Gaussian law. Its two-factor identity retains the signed Hilbert
pairing. No spatial points, covariance kernel or bounded diagonal is required.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace PAM.GaussianWickExponential

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The positive compensated scalar exponential, also at zero variance. -/
def scalar (X : Ω → ℝ) (v : ℝ≥0) (β : ℝ) (ω : Ω) : ℝ :=
  Real.exp (β * X ω - β ^ 2 * v / 2)

omit [MeasurableSpace Ω] in
/-- Every scalar Gaussian compensated exponential is strictly positive pointwise. -/
theorem scalar_pos (X : Ω → ℝ) (v : ℝ≥0) (β : ℝ) (ω : Ω) :
    0 < scalar X v β ω := Real.exp_pos _

/-- Actual scalar Gaussian integrability, including all negative intensities. -/
theorem integrable_scalar {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) μ) (β : ℝ) : Integrable (scalar X v β) μ := by
  have hi := (hX.integrable_fun_comp (integrable_exp_mul_gaussianReal β)).mul_const
    (Real.exp (-(β ^ 2 * v / 2)))
  apply hi.congr
  filter_upwards [] with ω
  simp only [scalar, Real.exp_sub, Real.exp_neg, div_eq_mul_inv]

/-- Its expectation is exactly one, with the actual Gaussian law discharged. -/
theorem integral_scalar {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) μ) (β : ℝ) :
    (∫ ω, scalar X v β ω ∂μ) = 1 := by
  have he : scalar X v β = fun ω ↦ Real.exp (β * X ω) * Real.exp (-(β ^ 2 * v / 2)) := by
    ext ω
    rw [scalar, Real.exp_sub, Real.exp_neg, div_eq_mul_inv]
  rw [he, integral_mul_const]
  change mgf X μ β * Real.exp (-(β ^ 2 * v / 2)) = 1
  rw [mgf_gaussianReal hX]
  simp only [zero_mul, zero_add, ← Real.exp_add]
  convert Real.exp_zero using 2
  ring

omit [MeasurableSpace Ω] in
/-- A real power is another compensated exponential times its exact moment factor. -/
theorem scalar_rpow (X : Ω → ℝ) (v : ℝ≥0) (β p : ℝ) (ω : Ω) :
    scalar X v β ω ^ p =
      Real.exp (β ^ 2 * v * p * (p - 1) / 2) * scalar X v (p * β) ω := by
  rw [scalar, ← Real.exp_mul, scalar, ← Real.exp_add]
  congr 1
  ring

/-- All real powers are genuinely integrable; no positive-variance assumption is needed. -/
theorem integrable_scalar_rpow {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) μ) (β p : ℝ) :
    Integrable (fun ω ↦ scalar X v β ω ^ p) μ := by
  simpa only [scalar_rpow] using
    (integrable_scalar hX (p * β)).const_mul (Real.exp (β ^ 2 * v * p * (p - 1) / 2))

/-- The exact real moment formula needed for Gaussian path exponentials. -/
theorem integral_scalar_rpow {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) μ) (β p : ℝ) :
    (∫ ω, scalar X v β ω ^ p ∂μ) = Real.exp (β ^ 2 * v * p * (p - 1) / 2) := by
  simp only [scalar_rpow, integral_const_mul, integral_scalar hX, mul_one]

/-- The scalar Mehler Gaussian integral at correlation a and variance v. -/
def mehler (a : ℝ) (v : ℝ≥0) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z, F (a * x + Real.sqrt (1 - a ^ 2) * z) ∂gaussianReal 0 v

/-- Exact factorization of a compensated exponential under scalar Gaussian mixing. -/
theorem scalar_mehler_factor (a : ℝ) (ha : |a| ≤ 1) (v : ℝ≥0) (β x z : ℝ) :
    scalar id v β (a * x + Real.sqrt (1 - a ^ 2) * z) =
      scalar id v (a * β) x * scalar id v (β * Real.sqrt (1 - a ^ 2)) z := by
  have hs : 0 ≤ 1 - a ^ 2 := by nlinarith [sq_abs a, abs_nonneg a]
  simp only [scalar, id_eq, ← Real.exp_add, mul_pow, Real.sq_sqrt hs]
  congr 1
  ring

/-- The actual Gaussian mixing section is integrable, including both endpoints. -/
theorem integrable_mehler_scalar (a : ℝ) (ha : |a| ≤ 1) (v : ℝ≥0) (β x : ℝ) :
    Integrable (fun z ↦ scalar id v β (a * x + Real.sqrt (1 - a ^ 2) * z))
      (gaussianReal 0 v) := by
  simpa only [scalar_mehler_factor a ha] using
    (integrable_scalar (HasLaw.id (μ := gaussianReal 0 v))
      (β * Real.sqrt (1 - a ^ 2))).const_mul (scalar id v (a * β) x)

/-- Scalar Mehler action on actual compensated Gaussian exponentials.
This proves a test-family action; the full polynomial and Lp theories are separate. -/
theorem mehler_scalar (a : ℝ) (ha : |a| ≤ 1) (v : ℝ≥0) (β x : ℝ) :
    mehler a v (scalar id v β) x = scalar id v (a * β) x := by
  simp only [mehler, scalar_mehler_factor a ha, integral_const_mul,
    integral_scalar (HasLaw.id (μ := gaussianReal 0 v)), mul_one]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (W : H →ₗᵢ[ℝ] Lp ℝ 2 μ)

/-- The compensated exponential of a deterministic Hilbert vector. -/
def hilbert (h : H) (ω : Ω) : ℝ := Real.exp (W h ω - ‖h‖ ^ 2 / 2)

/-- The abstract Hilbert exponential is the literal compensated scalar variable. -/
theorem hilbert_eq_scalar (h : H) :
    hilbert W h = scalar (W h : Ω → ℝ) (‖h‖ ^ 2).toNNReal 1 := by
  ext ω
  simp only [hilbert, scalar, one_mul, one_pow, Real.coe_toNNReal _ (sq_nonneg _)]

variable (hLaw : ∀ h : H, HasLaw (W h : Ω → ℝ) (gaussianReal 0 (‖h‖ ^ 2).toNNReal) μ)
include hLaw

/-- Genuine integrability on an arbitrary isonormal Hilbert domain. -/
theorem integrable_hilbert (h : H) : Integrable (hilbert W h) μ := by
  rw [hilbert_eq_scalar]
  exact integrable_scalar (hLaw h) 1

/-- The actual Hilbert exponential is normalized to expectation one. -/
theorem integral_hilbert (h : H) : (∫ ω, hilbert W h ω ∂μ) = 1 := by
  rw [hilbert_eq_scalar]
  exact integral_scalar (hLaw h) 1

/-- Every real Hilbert-exponential moment is integrable. -/
theorem integrable_hilbert_rpow (h : H) (p : ℝ) :
    Integrable (fun ω ↦ hilbert W h ω ^ p) μ := by
  rw [hilbert_eq_scalar]
  exact integrable_scalar_rpow (hLaw h) 1 p

/-- The exact real moment formula in the abstract Hilbert norm. -/
theorem integral_hilbert_rpow (h : H) (p : ℝ) :
    (∫ ω, hilbert W h ω ^ p ∂μ) = Real.exp (‖h‖ ^ 2 * p * (p - 1) / 2) := by
  rw [hilbert_eq_scalar, integral_scalar_rpow (hLaw h)]
  simp only [one_pow, one_mul, Real.coe_toNNReal _ (sq_nonneg _)]

/-- Exact moments after scaling the Hilbert test vector by the noise intensity. -/
theorem integral_hilbert_smul_rpow (h : H) (β p : ℝ) :
    (∫ ω, hilbert W (β • h) ω ^ p ∂μ) =
      Real.exp (β ^ 2 * ‖h‖ ^ 2 * p * (p - 1) / 2) := by
  rw [integral_hilbert_rpow W hLaw, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- The pth root of the moment is computed for every strictly positive real p. -/
theorem rootMoment_hilbert_smul (h : H) (β p : ℝ) (hp : 0 < p) :
    (∫ ω, hilbert W (β • h) ω ^ p ∂μ) ^ (1 / p) =
      Real.exp (β ^ 2 * ‖h‖ ^ 2 * (p - 1) / 2) := by
  rw [integral_hilbert_smul_rpow W hLaw, ← Real.exp_mul]
  congr 1
  field_simp

/-- Wick exponentials attain the manuscript's hypercontractive constant.
This special-family equality does not assert Nelson's inequality on their sums. -/
theorem rootMoment_hyperIntensity (h : H) (β p : ℝ) (hp : 2 ≤ p) :
    (∫ ω, hilbert W (β • h) ω ^ p ∂μ) ^ (1 / p) =
      (∫ ω, hilbert W ((β * Real.sqrt (p - 1)) • h) ω ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
  rw [rootMoment_hilbert_smul W hLaw h β p (by linarith),
    rootMoment_hilbert_smul W hLaw h _ 2 (by norm_num), mul_pow,
    Real.sq_sqrt (by linarith)]
  congr 1
  ring

omit hLaw in
/-- The product identity has the original signed Hilbert pairing, not its absolute value. -/
theorem hilbert_mul_ae (h k : H) :
    (fun ω ↦ hilbert W h ω * hilbert W k ω) =ᵐ[μ]
      (fun ω ↦ Real.exp (inner ℝ h k) * hilbert W (h + k) ω) := by
  have he := Lp.coeFn_add (W h) (W k)
  rw [← map_add] at he
  filter_upwards [he] with ω hω
  simp only [hilbert, ← Real.exp_add]
  congr 1
  rw [hω, Pi.add_apply, norm_add_sq_real]
  ring

/-- The signed two-factor covariance identity has genuinely integrable products. -/
theorem integrable_hilbert_mul (h k : H) :
    Integrable (fun ω ↦ hilbert W h ω * hilbert W k ω) μ :=
  ((integrable_hilbert W hLaw (h + k)).const_mul (Real.exp (inner ℝ h k))).congr
    (hilbert_mul_ae W h k).symm

/-- Exact two-factor Gaussian exponential expectation with possibly negative pairing. -/
theorem integral_hilbert_mul (h k : H) :
    (∫ ω, hilbert W h ω * hilbert W k ω ∂μ) = Real.exp (inner ℝ h k) := by
  rw [integral_congr_ae (hilbert_mul_ae W h k), integral_const_mul,
    integral_hilbert W hLaw, mul_one]

end PAM.GaussianWickExponential

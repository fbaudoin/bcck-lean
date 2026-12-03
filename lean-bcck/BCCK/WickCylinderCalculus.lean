module
public import BCCK.WickPolynomialGrowth
public import BCCK.WickPolynomialDerivative
public import BCCK.CylinderPolynomialGrowth
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Ordinary calculus of all Wick cylinder test degrees

The genuine finite polynomials supply actual derivatives and polynomial
growth of their linear pullbacks, including degree zero and singular maps.
These are inputs for actual original Gaussian row tests, not assumed identities.
-/

@[expose] public section
noncomputable section
namespace BCCK.WickCylinderCalculus
open CylinderPolynomialGrowth

/-- The literal ordinary derivative coefficient, with the constant degree handled exactly. -/
def derivativeCoefficient (v : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 0
  | n + 1 => fun x ↦ PAM.WickPolynomial.coefficient x v n

/-- Actual ordinary differentiation at every scalar argument and EVERY degree. -/
theorem hasDerivAt_coefficient (v : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y ↦ PAM.WickPolynomial.coefficient y v n)
      (derivativeCoefficient v n x) x := by
  cases n with
  | zero => exact WickPolynomialDerivative.hasDerivAt_coefficient_zero v x
  | succ n => exact WickPolynomialDerivative.hasDerivAt_coefficient v x n

/-- Every literal scalar Wick test has genuine polynomial growth. -/
theorem growth_coefficient (v : ℝ) (n : ℕ) :
    Growth (fun x : ℝ ↦ PAM.WickPolynomial.coefficient x v n) :=
  of_bound _ (WickPolynomialGrowth.constant v n) n
    (fun x ↦ WickPolynomialGrowth.norm_coefficient_le v x n)

/-- Every literal derivative coefficient has genuine polynomial growth, including zero. -/
theorem growth_derivativeCoefficient (v : ℝ) (n : ℕ) : Growth (derivativeCoefficient v n) := by
  cases n with
  | zero => exact constant 0
  | succ n => exact growth_coefficient v n

/-- The actual derivative coefficient is continuous at every degree. -/
theorem continuous_derivativeCoefficient (v : ℝ) (n : ℕ) :
    Continuous (derivativeCoefficient v n) := by
  cases n with
  | zero => exact continuous_const
  | succ n => exact (WickPolynomialGrowth.contDiff_coefficient v n).continuous

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every bounded linear Wick pullback has its ACTUAL ordinary Frechet derivative. -/
theorem hasFDerivAt_linear (v : ℝ) (n : ℕ) (p : E →L[ℝ] ℝ) (z : E) :
    HasFDerivAt (fun x ↦ PAM.WickPolynomial.coefficient (p x) v n)
      (derivativeCoefficient v n (p z) • p) z :=
  (hasDerivAt_coefficient v n (p z)).comp_hasFDerivAt z p.hasFDerivAt

/-- Genuine Wick-cylinder growth survives arbitrary original linear coordinates. -/
theorem growth_linear (v : ℝ) (n : ℕ) (p : E →L[ℝ] ℝ) :
    Growth (fun z ↦ PAM.WickPolynomial.coefficient (p z) v n) :=
  (growth_coefficient v n).comp_linear p

/-- The ACTUAL Wick-cylinder derivative map has genuine polynomial operator-norm growth. -/
theorem growth_derivative_linear (v : ℝ) (n : ℕ) (p : E →L[ℝ] ℝ) :
    Growth (fun z ↦ derivativeCoefficient v n (p z) • p) :=
  ((growth_derivativeCoefficient v n).comp_linear p).smul (constant p)

/-- The ACTUAL Wick-cylinder Frechet derivative is a continuous operator-valued map. -/
theorem continuous_derivative_linear (v : ℝ) (n : ℕ) (p : E →L[ℝ] ℝ) :
    Continuous (fun z ↦ derivativeCoefficient v n (p z) • p) :=
  ((continuous_derivativeCoefficient v n).comp p.continuous).smul continuous_const

end BCCK.WickCylinderCalculus

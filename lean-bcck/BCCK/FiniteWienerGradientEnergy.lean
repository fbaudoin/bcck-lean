module
public import BCCK.WienerGradientEnergy

/-! # Exact finite original polynomial-gradient energy

All finite coefficient families use the actual original noise and the true
closed-derivative core from FiniteWienerPolynomials. The normalization is
n times n!, including its literal zero contribution at degree zero.
-/

@[expose] public section
open MeasureTheory
open scoped DirectSum Topology Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.FiniteWienerGradientEnergy
open FiniteWienerPolynomials
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

/-- Exact original gradient energy at every degree, including the scalar zero degree. -/
theorem norm_grade_sq (n : ℕ) (f : HilbertWienerTransport.Kernel H n) :
    ‖gradeGradient D basis n f‖ ^ 2 = (n : ℝ) * (n.factorial : ℝ) * ‖f‖ ^ 2 := by
  cases n with
  | zero => simp only [gradeGradient, zero_apply, norm_zero, Nat.cast_zero, zero_mul,
      zero_pow two_ne_zero]
  | succ n => exact WienerGradientEnergy.norm_component_sq D basis n f

/-- Actual finite original gradient is precisely the literal sum over its dependent support. -/
theorem gradient_eq_sum (a : Coefficients H) :
    gradient D basis a = ∑ n ∈ a.support, gradeGradient D basis n (a n) := by
  simp only [gradient, DirectSum.toModule, DFinsupp.lsum, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, DFinsupp.sumAddHom_apply, DFinsupp.sum,
    LinearMap.toAddMonoidHom_coe, ContinuousLinearMap.coe_coe]

/-- Exact factorial/degree energy of every genuine finite original Gaussian gradient. -/
theorem norm_gradient_sq (a : Coefficients H) :
    ‖gradient D basis a‖ ^ 2 =
      ∑ n ∈ a.support, (n : ℝ) * (n.factorial : ℝ) * ‖a n‖ ^ 2 := by
  calc
    _ = inner ℝ (gradient D basis a) (gradient D basis a) :=
      (real_inner_self_eq_norm_sq _).symm
    _ = inner ℝ (gradient D basis a) (∑ n ∈ a.support, gradeGradient D basis n (a n)) :=
      congrArg (fun v ↦ inner ℝ (gradient D basis a) v) (gradient_eq_sum D basis a)
    _ = ∑ n ∈ a.support, inner ℝ (gradient D basis a) (gradeGradient D basis n (a n)) :=
      inner_sum _ _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n _
      rw [FiniteWienerClosability.inner_gradient_grade, real_inner_self_eq_norm_sq, norm_grade_sq]

/-- Finite core kernels have an actual unconditional degree-weighted energy sum. -/
theorem hasSum_gradient_energy (a : Coefficients H) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * (n.factorial : ℝ) * ‖a n‖ ^ 2) (‖gradient D basis a‖ ^ 2) := by
  classical
  rw [norm_gradient_sq]
  exact hasSum_sum_of_ne_finset_zero (s := a.support) (fun n hn ↦ by
    rw [DFinsupp.notMem_support_iff.mp hn, norm_zero, zero_pow two_ne_zero, mul_zero])

end BCCK.FiniteWienerGradientEnergy

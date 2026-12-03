module
public import BCCK.BinaryTensorCoefficients
public import BCCK.GivenWickOrthogonalAddition
public import BCCK.IndependentLpProduct
public import BCCK.RealFinitePolynomial
public import BCCK.WienerIsometryTransport
public import PAM.WickSeries

/-! # Actual same-noise product of diagonal chaoses and mixed symmetric coefficients -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter UniformSpace Finset
open scoped ENNReal ProbabilityTheory InnerProductSpace
noncomputable section
namespace BCCK.GivenWickMixedProduct

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "T" => GivenWickSeries.term D basis

variable (u v : TemporalNoise.Space H) (h : IndepFun (D.W u) (D.W v) P)

include h in
/-- Each diagonal coefficient uses just its own original scalar Gaussian coordinate. -/
theorem indep_term (n m : ℕ) : IndepFun (T u n : Ω → ℝ) (T v m : Ω → ℝ) P := by
  have hu := PAM.WickSeries.measurable_coefficient (X := id) (v := fun _ ↦ ‖u‖^2)
    measurable_id measurable_const n
  have hv := PAM.WickSeries.measurable_coefficient (X := id) (v := fun _ ↦ ‖v‖^2)
    measurable_id measurable_const m
  exact (h.comp hu hv).congr (GivenWickPolynomial.term_ae D basis u n).symm
    (GivenWickPolynomial.term_ae D basis v m).symm

/-- The literal product is a genuine class on the original complete probability measure. -/
def product (n m : ℕ) : Lp ℝ 2 P :=
  (IndependentLpProduct.memLp_mul P (Lp.memLp (T u n)) (Lp.memLp (T v m))
    (indep_term D basis u v h n m)).toLp _

local notation "Q" => product D basis u v h

theorem product_ae (n m : ℕ) : (Q n m : Ω → ℝ) =ᵐ[P] fun ω ↦ T u n ω * T v m ω :=
  MemLp.coeFn_toLp _

include h in
/-- The actual normalized diagonal of the scaled sum expands as a finite product polynomial. -/
theorem polynomial_value (huv : inner ℝ u v = 0) (k : ℕ) (a : ℝ) :
    T (a • u+v) k = ∑ n ∈ range (k+1), a^n • Q n (k-n) := by
  have horth : inner ℝ (a • u) v = 0 := by rw [real_inner_smul_left,huv,mul_zero]
  have hAdd := GivenWickOrthogonalAddition.term_add_ae D basis (a • u) v horth k
  have hsc (n : ℕ) : (T (a • u) n : Ω → ℝ) =ᵐ[P] fun ω ↦ a^n * T u n ω := by
    rw [WienerIsometryTransport.term_smul D basis u a n]
    filter_upwards [Lp.coeFn_smul (a^n) (T u n)] with ω hw
    exact hw.trans rfl
  have hp (n : ℕ) : (a^n • Q n (k-n) : Lp ℝ 2 P) =ᵐ[P] fun ω ↦
      a^n * (T u n ω * T v (k-n) ω) := by
    filter_upwards [Lp.coeFn_smul (a^n) (Q n (k-n)),product_ae D basis u v h n (k-n)]
      with ω h₁ h₂
    simp only [h₁,Pi.smul_apply,smul_eq_mul,h₂]
  apply Lp.ext
  filter_upwards [hAdd,ae_all_iff.mpr hsc,ae_all_iff.mpr hp,
    Lp.coeFn_finsetSum (range (k+1)) (fun n ↦ a^n • Q n (k-n))]
    with ω hAdd hsc hp hs
  rw [hAdd,hs,Finset.sum_apply,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro n _
  rw [hsc n,hp n,mul_assoc]

include h in
/-- The product of two actual diagonal chaoses is the exact normalized mixed coefficient. -/
theorem product_eq_coefficient (huv : inner ℝ u v = 0) (k n : ℕ) (hn : n ≤ k) :
    ((k.factorial : ℝ)⁻¹) • HilbertWienerTransport.integral D basis k
      (BinaryTensorCoefficients.coefficient k u v n) = Q n (k-n) := by
  apply RealFinitePolynomial.coeff_eq (k+1) _ _ _ n (Nat.lt_succ_of_le hn)
  intro a
  rw [← polynomial_value D basis u v h huv]
  unfold GivenWickSeries.term
  rw [BinaryTensorCoefficients.diagonal_add,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [map_smul,smul_comm]

end BCCK.GivenWickMixedProduct

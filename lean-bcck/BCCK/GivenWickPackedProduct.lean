module
public import BCCK.GivenWickMixedProduct
public import BCCK.BinaryTensorPacked
public import BCCK.OriginalIntervalIndependence

/-! # Original orthogonal diagonal Wiener products are actual packed symmetric Wiener integrals -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter UniformSpace Finset
open scoped ENNReal ProbabilityTheory InnerProductSpace
noncomputable section
namespace BCCK.GivenWickPackedProduct
open PAM.OrderedWienerTensor

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "I" => HilbertWienerTransport.integral D basis
local notation "T" => TemporalNoise.Space H
local notation "K" => PAM.WienerDiagonalTensor.diagonal T

omit [CompleteSpace H] [P.IsComplete] in
/-- Two orthogonal directions of the actual given Gaussian process are independent. -/
theorem indep_noise (u v : T) (h : inner ℝ u v = 0) : IndepFun (D.W u) (D.W v) P := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let left : Unit → Ω → ℝ := fun _ ↦ D.W u
  let right : Unit → Ω → ℝ := fun _ ↦ D.W v
  have hG : IsGaussianProcess (Sum.elim left right) P := by
    apply (D.gaussian.comp_right (Sum.elim (fun _ : Unit ↦ u) (fun _ : Unit ↦ v))).congr
    intro w
    cases w <;> exact EventuallyEq.rfl
  have hI := hG.indepFun_of_covariance_eq_zero (fun _ ↦ (D.measurable u).aemeasurable)
    (fun _ ↦ (D.measurable v).aemeasurable) (fun _ _ ↦
      (OriginalIntervalIndependence.covariance_eq_inner D u v).trans h)
  exact hI.comp (measurable_pi_apply ()) (measurable_pi_apply ())

/-- Exact original unnormalized diagonal product, including any zero degree. -/
theorem packed_integral_ae (u v : T) (h : inner ℝ u v = 0) (n m : ℕ) :
    (I (n+m) (HilbertSymmetrization.projection T (n+m)
      (pureHilbert T (Fin.append (fun _ : Fin n ↦ u) (fun _ : Fin m ↦ v))))) =ᵐ[P]
    (fun ω ↦ I n (K n u) ω * I m (K m v) ω) := by
  let hn : ℝ := (n.factorial : ℝ)⁻¹
  let hm : ℝ := (m.factorial : ℝ)⁻¹
  let R := HilbertSymmetrization.projection T (n+m)
    (pureHilbert T (Fin.append (fun _ : Fin n ↦ u) (fun _ : Fin m ↦ v)))
  let hi := indep_noise D u v h
  have he := GivenWickMixedProduct.product_eq_coefficient D basis u v hi h (n+m) n (by omega)
  rw [Nat.add_sub_cancel_left, BinaryTensorPacked.coefficient_add, map_smul, smul_smul,
    BinaryTensorPacked.factorial_coefficient] at he
  change (hn*hm) • I (n+m) R = GivenWickMixedProduct.product D basis u v hi n m at he
  have hb : hn*hm ≠ 0 := mul_ne_zero
    (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))
    (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)))
  filter_upwards [Lp.coeFn_smul (hn*hm) (I (n+m) R),
    GivenWickMixedProduct.product_ae D basis u v hi n m,
    Lp.coeFn_smul hn (I n (K n u)),Lp.coeFn_smul hm (I m (K m v))] with ω hL hR h₁ h₂
  have hx := congrArg (fun f : Lp ℝ 2 P ↦ f ω) he
  rw [hL,hR] at hx
  change (hn • I n (K n u)) ω = hn * I n (K n u) ω at h₁
  change (hm • I m (K m v)) ω = hm * I m (K m v) ω at h₂
  change (hn*hm)*I (n+m) R ω =
    (hn • I n (K n u)) ω * (hm • I m (K m v)) ω at hx
  rw [h₁,h₂] at hx
  apply mul_left_cancel₀ hb
  exact hx.trans (by ring)

end BCCK.GivenWickPackedProduct

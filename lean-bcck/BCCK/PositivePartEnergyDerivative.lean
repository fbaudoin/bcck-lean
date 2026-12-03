module

public import BCCK.WeakCurveQuadraticChain
public import PAM.L2Pairing

/-! # Weak derivative of the squared positive-part norm in the original L² -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace
noncomputable section

namespace BCCK.PositivePartEnergyDerivative

private theorem scalar_remainder (x y : ℝ) :
    0 ≤ max y 0 * max y 0 - max x 0 * max x 0 - 2 * ((y-x)*max x 0) ∧
    max y 0 * max y 0 - max x 0 * max x 0 - 2 * ((y-x)*max x 0) ≤ (y-x)*(y-x) := by
  rcases le_total x 0 with hx|hx <;> rcases le_total y 0 with hy|hy
  · rw [max_eq_right hx,max_eq_right hy]
    constructor <;> nlinarith [sq_nonneg (y-x)]
  · rw [max_eq_right hx,max_eq_left hy]
    constructor <;> nlinarith [mul_nonneg (neg_nonneg.mpr hx) hy]
  · rw [max_eq_left hx,max_eq_right hy]
    constructor <;> nlinarith [mul_nonneg hx (neg_nonneg.mpr hy)]
  · rw [max_eq_left hx,max_eq_left hy]
    constructor <;> nlinarith [sq_nonneg (y-x)]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The positive-part squared norm has the literal quadratic remainder
bound in the original real L² space. -/
theorem remainder (x y : Lp ℝ 2 μ) :
    |‖(Lp.posPart y)‖^2 - ‖(Lp.posPart x)‖^2 - inner ℝ (y-x) ((2:ℝ) • (Lp.posPart x))| ≤ ‖y-x‖^2 := by
  have hx := PAM.L2Pairing.integrable_mul (Lp.posPart x) (Lp.posPart x)
  have hy := PAM.L2Pairing.integrable_mul (Lp.posPart y) (Lp.posPart y)
  have hdiff := (PAM.L2Pairing.integrable_mul (y-x) (Lp.posPart x)).const_mul 2
  have hi := (hy.sub hx).sub hdiff
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq,real_inner_smul_right,
    PAM.L2Pairing.inner_eq_integral_mul,PAM.L2Pairing.inner_eq_integral_mul,
    PAM.L2Pairing.inner_eq_integral_mul,PAM.L2Pairing.inner_eq_integral_mul,
    ← integral_const_mul,← integral_sub hy hx]
  have he := integral_sub (hy.sub hx) hdiff
  simp only [Pi.sub_apply] at he
  rw [← he]
  have hnon : 0 ≤ ∫ a, (((Lp.posPart y) a*(Lp.posPart y) a)-((Lp.posPart x) a*(Lp.posPart x) a)) -
      2*((y-x : Lp ℝ 2 μ) a*(Lp.posPart x) a) ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [Lp.coeFn_posPart x,Lp.coeFn_posPart y,Lp.coeFn_sub y x] with a hxa hya hz
    simpa only [Pi.zero_apply,Pi.sub_apply,hxa,hya,hz] using (scalar_remainder (x a) (y a)).1
  rw [abs_of_nonneg hnon]
  apply integral_mono_ae hi (PAM.L2Pairing.integrable_mul (y-x) (y-x))
  filter_upwards [Lp.coeFn_posPart x,Lp.coeFn_posPart y,Lp.coeFn_sub y x] with a hxa hya hz
  simpa only [Pi.sub_apply,hxa,hya,hz] using (scalar_remainder (x a) (y a)).2

/-- The time derivative of the positive-part energy requires only the
weak time derivative against every original restricted L² test. -/
theorem hasDerivWithinAt (f : ℝ → Lp ℝ 2 μ) (a : Lp ℝ 2 μ) (I : Set ℝ) (t : ℝ)
    (hf : ∀ g, HasDerivWithinAt (fun q ↦ inner ℝ (f q) g) (inner ℝ a g) I t) :
    HasDerivWithinAt (fun q ↦ ‖(Lp.posPart (f q))‖^2) (2 * inner ℝ a (Lp.posPart (f t))) I t := by
  have hd := WeakCurveQuadraticChain.hasDerivWithinAt f a I t hf
    (fun y ↦ ‖(Lp.posPart y)‖^2) ((2:ℝ) • (Lp.posPart (f t))) 1 zero_le_one
    (fun y ↦ by simpa only [one_mul] using remainder (f t) y)
  simpa only [Function.comp_def,real_inner_smul_right] using hd

end BCCK.PositivePartEnergyDerivative

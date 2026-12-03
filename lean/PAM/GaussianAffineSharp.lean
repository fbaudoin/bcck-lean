module

public import PAM.GaussianAffineMoment
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# A sharp real-exponent affine Gaussian moment estimate

For every real p at least two, an affine standard Gaussian variable satisfies
E|a+bZ|^p <= (a^2+(p-1)b^2)^(p/2). The constant p-1 is retained exactly.
This affine estimate is a prerequisite for tensorization; it is not full Nelson contraction.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace PAM.GaussianAffineSharp
open GaussianAffineMoment

/-- Concavity controls the lower absolute moment by the pth absolute moment. -/
theorem lower_moment_le (p : ℝ) (hp : 2 ≤ p) (a b : ℝ) :
    moment (p - 2) a b ≤ moment p a b ^ ((p - 2) / p) := by
  have hp0 : 0 < p := by linarith
  let θ := (p - 2) / p
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hp0.le
  have hθ1 : θ ≤ 1 := (div_le_one hp0).mpr (by linarith)
  have he (x : ℝ) : (|a + b * x| ^ p) ^ θ = |a + b * x| ^ (p - 2) := by
    rw [← Real.rpow_mul (abs_nonneg _)]
    congr 1
    dsimp [θ]
    field_simp
  have hi : Integrable ((fun y : ℝ ↦ y ^ θ) ∘ (fun x ↦ |a + b * x| ^ p))
      (gaussianReal 0 1) := by
    simpa only [Function.comp_def, he] using
      integrable_abs_rpow a b (p - 2) (by linarith)
  have h := (Real.concaveOn_rpow hθ0 hθ1).le_map_integral
    (continuousOn_id.rpow_const (fun _ _ ↦ Or.inr hθ0)) isClosed_Ici
    (Eventually.of_forall (fun x ↦ Real.rpow_nonneg (abs_nonneg (a + b * x)) p))
    (integrable_abs_rpow a b p hp0.le) hi
  simpa only [he, GaussianAffineMoment.moment, θ] using h

/-- Every nonzero Gaussian scale has strictly positive positive-order absolute moment. -/
theorem moment_pos (p : ℝ) (hp : 0 < p) (a b : ℝ) (hb : b ≠ 0) :
    0 < moment p a b := by
  have : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (by norm_num)
  have hx : ∀ᵐ x : ℝ ∂gaussianReal 0 1, x ≠ -a / b :=
    Measure.ae_ne (gaussianReal 0 1) _
  have hnonzero : ∀ᵐ x : ℝ ∂gaussianReal 0 1, a + b * x ≠ 0 := by
    filter_upwards [hx] with x hx
    intro h
    apply hx
    apply (eq_div_iff hb).mpr
    linarith
  have hm : moment p a b ≠ 0 := by
    intro hz
    have he := (integral_eq_zero_iff_of_nonneg
      (fun x ↦ Real.rpow_nonneg (abs_nonneg (a + b * x)) p)
      (integrable_abs_rpow a b p hp.le)).mp hz
    obtain ⟨x, hx, he⟩ := (hnonzero.and he).exists
    have hpos := Real.rpow_pos_of_pos (abs_pos.mpr hx) p
    simp only [Pi.zero_apply] at he
    linarith
  exact lt_of_le_of_ne (moment_nonneg p a b) (Ne.symm hm)

/-- Gaussian sign symmetry preserves the shifted moment. -/
theorem moment_neg_scale (p : ℝ) (hp : 0 ≤ p) (a b : ℝ) :
    moment p a (-b) = moment p a b := by
  have h := integral_map (μ := gaussianReal 0 1) (φ := fun x : ℝ ↦ -x)
    (f := fun x : ℝ ↦ |a + b * x| ^ p) (by fun_prop) (by fun_prop)
  rw [gaussianReal_map_neg, neg_zero] at h
  simpa only [GaussianAffineMoment.moment, mul_neg, neg_mul] using h.symm

/-- The square of the p-norm has derivative bounded by 2(p-1)b on the positive half-line. -/
theorem exists_normSquare_derivative (p : ℝ) (hp : 2 ≤ p) (a b : ℝ) (hb : 0 < b) :
    ∃ d : ℝ, HasDerivAt (fun z ↦ moment p a z ^ (2 / p)) d b ∧ d ≤ 2 * (p - 1) * b := by
  have hp0 : 0 < p := by linarith
  have hm : 0 < moment p a b := moment_pos p hp0 a b hb.ne'
  have hd := (hasDerivAt_moment p hp a b).rpow_const (p := 2 / p) (Or.inl hm.ne')
  refine ⟨_, hd, ?_⟩
  have hc : p * (2 / p) = 2 := by field_simp
  have hsum : (p - 2) / p + (2 / p - 1) = 0 := by field_simp; ring
  calc
    _ = 2 * (p - 1) * b * (moment (p - 2) a b * moment p a b ^ (2 / p - 1)) := by
      calc
        _ = (p * (2 / p)) * (p - 1) * b *
            (moment (p - 2) a b * moment p a b ^ (2 / p - 1)) := by ring
        _ = _ := by rw [hc]
    _ ≤ 2 * (p - 1) * b *
        (moment p a b ^ ((p - 2) / p) * moment p a b ^ (2 / p - 1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (lower_moment_le p hp a b)
        (Real.rpow_nonneg hm.le _))
          (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hb.le)
    _ = 2 * (p - 1) * b := by
      rw [← Real.rpow_add hm, hsum, Real.rpow_zero, mul_one]

/-- The sharp affine Gaussian square-norm estimate for a nonnegative scale. -/
theorem normSquare_le_of_nonneg (p : ℝ) (hp : 2 ≤ p) (a b : ℝ) (hb : 0 ≤ b) :
    moment p a b ^ (2 / p) ≤ a ^ 2 + (p - 1) * b ^ 2 := by
  have hp0 : 0 < p := by linarith
  let g : ℝ → ℝ := fun z ↦ moment p a z ^ (2 / p) - (p - 1) * z ^ 2
  have hd (z : ℝ) (hz : 0 < z) : ∃ d, HasDerivAt g d z ∧ d ≤ 0 := by
    obtain ⟨d, hd, hle⟩ := exists_normSquare_derivative p hp a z hz
    refine ⟨_, hd.sub (((hasDerivAt_id z).pow 2).const_mul (p - 1)), ?_⟩
    dsimp
    nlinarith
  have hcont : Continuous g := by
    apply Continuous.sub
    · exact (continuous_iff_continuousAt.mpr
        (fun z ↦ (hasDerivAt_moment p hp a z).continuousAt)).rpow_const
          (fun _ ↦ Or.inr (div_nonneg (by norm_num) hp0.le))
    · fun_prop
  have hanti : AntitoneOn g (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hcont.continuousOn
    · intro z hz
      have hz' : 0 < z := by simpa only [interior_Ici, mem_Ioi] using hz
      obtain ⟨d, hd, _⟩ := hd z hz'
      exact hd.differentiableAt.differentiableWithinAt
    · intro z hz
      have hz' : 0 < z := by simpa only [interior_Ici, mem_Ioi] using hz
      obtain ⟨d, hd, hle⟩ := hd z hz'
      rw [hd.deriv]
      exact hle
  have he : moment p a 0 ^ (2 / p) = a ^ 2 := by
    rw [GaussianAffineMoment.moment_zero, ← Real.rpow_mul (abs_nonneg _)]
    have hc : p * (2 / p) = 2 := by field_simp
    rw [hc, Real.rpow_two, sq_abs]
  have hh := hanti (by simp) hb hb
  dsimp [g] at hh
  rw [he] at hh
  nlinarith

/-- The affine square-norm bound holds for every real scale. -/
theorem normSquare_le (p : ℝ) (hp : 2 ≤ p) (a b : ℝ) :
    moment p a b ^ (2 / p) ≤ a ^ 2 + (p - 1) * b ^ 2 := by
  by_cases hb : 0 ≤ b
  · exact normSquare_le_of_nonneg p hp a b hb
  · have h := normSquare_le_of_nonneg p hp a (-b) (by linarith)
    rw [moment_neg_scale p (by linarith)] at h
    simpa only [neg_sq] using h

/-- Every real p>=2 has the exact affine Gaussian p-1 moment bound. -/
theorem moment_le (p : ℝ) (hp : 2 ≤ p) (a b : ℝ) :
    moment p a b ≤ (a ^ 2 + (p - 1) * b ^ 2) ^ (p / 2) := by
  have hp0 : 0 < p := by linarith
  have h := Real.rpow_le_rpow (Real.rpow_nonneg (moment_nonneg p a b) _)
    (normSquare_le p hp a b) (by linarith : 0 ≤ p / 2)
  rw [← Real.rpow_mul (moment_nonneg p a b)] at h
  have he : (2 / p) * (p / 2) = 1 := by field_simp
  simpa only [he, Real.rpow_one] using h

end PAM.GaussianAffineSharp

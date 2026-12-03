module

public import BCCK.HeatResolventRangeCalculus

/-! # Genuine positive-time derivatives of the unbounded heat multiplier

The derivative extends continuously at zero resolvent frequency through the
actual flat exponential function. Scalar and supremum-norm derivatives are
proved for the same original multiplier; no bounded spectral parameter is used.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace BCCK.HeatMultiplierDerivative
open HeatResolventRangeCalculus

/-- The flat reciprocal-exponential product is genuinely continuous through zero. -/
def invGlue (u : ℝ) : ℝ := u⁻¹ * expNegInvGlue u

/-- Continuity follows from the actual smooth flat-function polynomial theorem. -/
theorem continuous_invGlue : Continuous invGlue := by
  change Continuous (fun u : ℝ ↦ u⁻¹ * expNegInvGlue u)
  simpa only [Polynomial.eval_X] using
    expNegInvGlue.continuous_polynomial_eval_inv_mul Polynomial.X

/-- Joint derivative field on positive time and the entire original compact spectral interval. -/
def positiveDerivative : C(Ioi (0 : ℝ) × Coordinate, ℝ) where
  toFun q := positivePhi q - (Real.exp q.1.val / q.1.val) * invGlue (q.2.val / q.1.val)
  continuous_toFun := positivePhi.continuous.sub
    (((Real.continuous_exp.comp (continuous_subtype_val.comp continuous_fst)).div
      (continuous_subtype_val.comp continuous_fst) (fun q ↦ ne_of_gt q.1.property)).mul
        (continuous_invGlue.comp ((continuous_subtype_val.comp continuous_snd).div
          (continuous_subtype_val.comp continuous_fst) (fun q ↦ ne_of_gt q.1.property))))

/-- Actual positive-time heat multiplier derivative; no time-zero derivative is asserted. -/
def derivative (t : ℝ) : C(Coordinate, ℝ) :=
  if ht : 0 < t then positiveDerivative.curry ⟨t, ht⟩ else 0

/-- The derivative is genuinely zero at the zero resolvent endpoint. -/
theorem derivative_apply_zero (t : ℝ) (ht : 0 < t) (ρ : Coordinate) (hρ : (ρ : ℝ) = 0) :
    derivative t ρ = 0 := by
  simp only [derivative, dite_eq_left ht, ContinuousMap.curry_apply, positiveDerivative,
    ContinuousMap.coe_mk, positivePhi, invGlue, hρ, zero_div, inv_zero,
    expNegInvGlue.zero, mul_zero, sub_self]

/-- The exact scalar derivative uses the true unbounded generator parameter. -/
theorem derivative_apply_pos (t : ℝ) (ht : 0 < t) (ρ : Coordinate) (hρ : 0 < (ρ : ℝ)) :
    derivative t ρ = -((ρ : ℝ)⁻¹ - 1) * Real.exp (-t * ((ρ : ℝ)⁻¹ - 1)) := by
  have he : positivePhi (⟨t, ht⟩, ρ) = Real.exp (-t * ((ρ : ℝ)⁻¹ - 1)) :=
    by simpa only [phi, dite_eq_left ht, ContinuousMap.curry_apply] using phi_apply_pos t ht ρ hρ
  change Real.exp t * expNegInvGlue ((ρ : ℝ) / t) = _ at he
  simp only [derivative, dite_eq_left ht, ContinuousMap.curry_apply, positiveDerivative,
    ContinuousMap.coe_mk, invGlue]
  change Real.exp t * expNegInvGlue ((ρ : ℝ) / t) -
    Real.exp t / t * (((ρ : ℝ) / t)⁻¹ * expNegInvGlue ((ρ : ℝ) / t)) = _
  rw [← he]
  field_simp
  ring

/-- Joint continuous extension gives positive-time norm continuity of the derivative family. -/
theorem continuousOn_derivative : ContinuousOn derivative (Ioi (0 : ℝ)) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have he : (Ioi (0 : ℝ)).domRestrict derivative = positiveDerivative.curry := by
    funext t
    dsimp only [Set.domRestrict, derivative]
    split_ifs with ht
    · rfl
    · exact (ht t.property).elim
  rw [he]
  exact positiveDerivative.curry.continuous

/-- The true unbounded heat derivative has the scalar bound 1/t, uniformly in spectral frequency. -/
theorem derivative_bound (t : ℝ) (ht : 0 < t) (ρ : Coordinate) : ‖derivative t ρ‖ ≤ t⁻¹ := by
  by_cases hρ : (ρ : ℝ) = 0
  · rw [derivative_apply_zero t ht ρ hρ, norm_zero]
    exact (inv_pos.mpr ht).le
  · have hp : 0 < (ρ : ℝ) := lt_of_le_of_ne ρ.property.1 (Ne.symm hρ)
    let a := (ρ : ℝ)⁻¹ - 1
    have ha : 0 ≤ a := sub_nonneg.mpr ((one_le_inv₀ hp).mpr ρ.property.2)
    rw [derivative_apply_pos t ht ρ hp, norm_mul, norm_neg, Real.norm_eq_abs,
      abs_of_nonneg ha, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    change a * Real.exp (-t * a) ≤ t⁻¹
    rw [← one_div]
    apply (le_div_iff₀ ht).mpr
    have hb := Real.mul_exp_neg_le_exp_neg_one (t * a)
    have h1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    rw [show -(t * a) = -t * a by ring] at hb
    nlinarith [hb.trans h1]

/-- Genuine operator-norm precursor: the continuous-map derivative has norm at most 1/t. -/
theorem norm_derivative_le (t : ℝ) (ht : 0 < t) : ‖derivative t‖ ≤ t⁻¹ :=
  (ContinuousMap.norm_le _ (inv_pos.mpr ht).le).mpr (derivative_bound t ht)

/-- Exact scalar derivative at every positive time, including the flat resolvent endpoint. -/
theorem hasDerivAt_phi_apply (t : ℝ) (ht : 0 < t) (ρ : Coordinate) :
    HasDerivAt (fun a : ℝ ↦ phi a ρ) (derivative t ρ) t := by
  by_cases hρ : (ρ : ℝ) = 0
  · rw [derivative_apply_zero t ht ρ hρ]
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds ht] with a ha
    exact phi_apply_zero a ha ρ hρ
  · have hp : 0 < (ρ : ℝ) := lt_of_le_of_ne ρ.property.1 (Ne.symm hρ)
    have hd := (((hasDerivAt_id t).neg.mul_const ((ρ : ℝ)⁻¹ - 1)).exp)
    simp only [Pi.neg_apply, id_eq] at hd
    have hd' : HasDerivAt (fun a : ℝ ↦ Real.exp (-a * ((ρ : ℝ)⁻¹ - 1)))
        (derivative t ρ) t := by
      convert hd using 1
      rw [derivative_apply_pos t ht ρ hp]
      ring
    apply hd'.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds ht] with a ha
    exact phi_apply_pos a ha ρ hp

/-- Finite positive-time intervals have actual integrable derivatives in supremum norm. -/
theorem intervalIntegrable_derivative (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable derivative volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply continuousOn_derivative.mono
  intro u hu
  exact lt_of_lt_of_le (lt_min ha hb) hu.1

/-- Actual vector FTC identifies the original continuous heat multiplier through its derivative. -/
theorem phi_eq_add_integral (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    phi b = phi a + ∫ u in a..b, derivative u := by
  apply ContinuousMap.ext
  intro ρ
  have hi := intervalIntegrable_derivative a b ha hb
  have he := (ContinuousMap.evalCLM ℝ ρ).intervalIntegral_comp_comm hi
  change (∫ u in a..b, derivative u ρ) = (∫ u in a..b, derivative u) ρ at he
  have hsi : IntervalIntegrable (fun u ↦ derivative u ρ) volume a b := by
    constructor
    · exact (ContinuousMap.evalCLM ℝ ρ : C(Coordinate, ℝ) →L[ℝ] ℝ).integrable_comp hi.1
    · exact (ContinuousMap.evalCLM ℝ ρ : C(Coordinate, ℝ) →L[ℝ] ℝ).integrable_comp hi.2
  have hs := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu ↦ hasDerivAt_phi_apply u (lt_of_lt_of_le (lt_min ha hb) hu.1) ρ) hsi
  simp only [ContinuousMap.add_apply]
  rw [← he, hs]
  abel

/-- The same original heat multiplier has a genuine positive-time supremum-norm derivative. -/
theorem hasDerivAt_phi (t : ℝ) (ht : 0 < t) : HasDerivAt phi (derivative t) t := by
  have ha : 0 < t / 2 := half_pos ht
  have hi := intervalIntegrable_derivative (t / 2) t ha ht
  have hc := continuousOn_derivative.continuousAt (isOpen_Ioi.mem_nhds ht)
  have hd₀ := intervalIntegral.integral_hasDerivAt_right hi
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi continuousOn_derivative t ht) hc
  have hd := hd₀.const_add (phi (t / 2))
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with a ha'
  exact phi_eq_add_integral (t / 2) a ha ha'

/-- The actual derivative function, not merely an auxiliary scalar candidate, is norm continuous. -/
theorem continuousOn_deriv_phi : ContinuousOn (deriv phi) (Ioi (0 : ℝ)) := by
  apply continuousOn_derivative.congr
  intro t ht
  exact (hasDerivAt_phi t ht).deriv

/-- The original heat multiplier is genuinely C¹ in the continuous-map supremum norm. -/
theorem contDiffOn_phi : ContDiffOn ℝ 1 phi (Ioi (0 : ℝ)) := by
  apply (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioi 0)).mpr
  refine ⟨fun t ht ↦ (hasDerivAt_phi t ht).differentiableAt.differentiableWithinAt, ?_⟩
  apply continuousOn_deriv_phi.congr
  intro t ht
  exact derivWithin_of_mem_nhds (isOpen_Ioi.mem_nhds ht)

end BCCK.HeatMultiplierDerivative

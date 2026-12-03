module
public import BCCK.EuclideanGaussianFourierComplexEnergy
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-! # Smooth compact frequency functions are dense in the weighted Euclidean norm -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ContDiff FourierTransform SchwartzMap ENNReal NNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.EuclideanWeightedFourierApproximation

open EuclideanGaussianHeat
variable (n : ℕ)
local notation "Xₙ" => Space n
local notation "νₙ" => (volume : Measure (Space n))
local notation "W" => frequencyWeight n

private def weight (x : Xₙ) : ℝ := Real.sqrt (1 + W x)

private theorem weight_pos (x : Xₙ) : 0 < weight n x :=
  Real.sqrt_pos_of_pos (by linarith [frequencyWeight_nonneg n x])

private theorem weight_sq (x : Xₙ) : weight n x ^ 2 = 1+W x :=
  Real.sq_sqrt (by linarith [frequencyWeight_nonneg n x])

private theorem weight_smooth : ContDiff ℝ ∞ (weight n) := by
  unfold weight frequencyWeight
  apply ((contDiff_const (c := (1:ℝ))).add
    ((contDiff_const (c := 4 * Real.pi ^ 2)).mul (contDiff_norm_sq ℝ))).sqrt
  intro x
  have h : 0 ≤ 4 * Real.pi ^ 2 * ‖x‖^2 := by positivity
  linarith

theorem l2_norm_sq (f : ComplexSpace n) : ‖f‖^2 = ∫ x : Xₙ, ‖f x‖^2 ∂νₙ := by
  have hcast (r : ℝ) : (r : ℂ)^2 = Complex.ofReal (r^2) :=
    (Complex.ofReal_pow r 2).symm
  have h : Complex.ofReal (‖f‖^2) = inner ℂ f f := by
    rw [inner_self_eq_norm_sq_to_K]
    exact (hcast ‖f‖).symm
  rw [L2.inner_def] at h
  have hI : (∫ x : Xₙ, inner ℂ (f x) (f x) ∂νₙ) =
      Complex.ofReal (∫ x : Xₙ, ‖f x‖^2 ∂νₙ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    exact Eventually.of_forall (fun x ↦ (inner_self_eq_norm_sq_to_K (f x)).trans (hcast ‖f x‖))
  exact Complex.ofReal_injective (h.trans hI)

/-- For complex spatial data with finite weighted frequency energy, a Schwartz
spatial test has arbitrarily small error in the true shifted Fourier norm. -/
theorem exists_schwartz_error (f : ComplexSpace n)
    (hf : Integrable (complexWeightedDensity n f) νₙ) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : 𝓢(Xₙ, ℂ), Integrable (complexWeightedDensity n (g.toLp 2 νₙ-f)) νₙ ∧
      ‖g.toLp 2 νₙ-f‖^2 + (∫ x : Xₙ, complexWeightedDensity n (g.toLp 2 νₙ-f) x ∂νₙ) < ε^2 := by
  let F := (𝓕 f : ComplexSpace n)
  let b := weight n
  let A := fun x : Xₙ ↦ (b x : ℂ) * F x
  have hA : MemLp A 2 νₙ := by
    apply (memLp_two_iff_integrable_sq_norm
      ((Complex.continuous_ofReal.comp (weight_smooth n).continuous).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable F))).mpr
    have hI := ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).mp
      (Lp.memLp F)).add hf
    apply hI.congr
    exact Eventually.of_forall (fun x ↦ by
      change ‖F x‖^2 + W x * ‖F x‖^2 = ‖(b x : ℂ) * F x‖^2
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (weight_pos n x),mul_pow,show b x^2 = 1+W x from weight_sq n x]
      ring)
  let a := hA.toLp A
  have hd : Dense {c : ComplexSpace n | ∃ q : Xₙ → ℂ,
      (c : Xₙ → ℂ) =ᵐ[νₙ] q ∧ HasCompactSupport q ∧ ContDiff ℝ ∞ q} :=
    Lp.dense_hasCompactSupport_contDiff (by norm_num)
  obtain ⟨c,hca,hc⟩ := Metric.dense_iff.mp hd a (ε/2) (half_pos hε)
  obtain ⟨q,hq,hqs,hqd⟩ := hc
  let r := fun x : Xₙ ↦ ((b x)⁻¹ : ℝ) • q x
  have hrs : HasCompactSupport r := by
    apply hqs.mono
    intro x hx
    contrapose hx
    rw [Function.notMem_support] at hx ⊢
    simp only [r,hx,smul_zero]
  have hrd : ContDiff ℝ ∞ r := ((weight_smooth n).inv (fun x ↦ (weight_pos n x).ne')).smul hqd
  let Q := hrs.toSchwartzMap hrd
  let g : 𝓢(Xₙ, ℂ) := 𝓕⁻ Q
  let d := g.toLp 2 νₙ-f
  let H := (𝓕 d : ComplexSpace n)
  have hH : (H : Xₙ → ℂ) =ᵐ[νₙ] fun x ↦ r x-F x := by
    have he : H = Q.toLp 2 νₙ-F := by
      change 𝓕 (g.toLp 2 νₙ - f) = _
      rw [← SchwartzMap.toLp_fourierInv_eq Q]
      change (Lp.fourierTransformₗᵢ Xₙ ℂ) (𝓕⁻ (Q.toLp 2 νₙ) - f) = _
      rw [map_sub]
      exact congrArg (fun v : ComplexSpace n ↦ v - F)
        ((Lp.fourierTransformₗᵢ Xₙ ℂ).apply_symm_apply (Q.toLp 2 νₙ))
    rw [he]
    filter_upwards [Lp.coeFn_sub (Q.toLp 2 νₙ) F, Q.coeFn_toLp 2 νₙ] with x hx hx'
    rw [hx,Pi.sub_apply,hx']
    rfl
  have herror : (fun x : Xₙ ↦ (b x : ℂ) * H x) =ᵐ[νₙ] (c-a : ComplexSpace n) := by
    filter_upwards [hH,hq,hA.coeFn_toLp,Lp.coeFn_sub c a] with x hx hcx hax hdiff
    rw [hx,hdiff,Pi.sub_apply,hcx,hax,mul_sub]
    change (b x : ℂ) * ((b x)⁻¹ • q x) - (b x : ℂ) * F x = q x - (b x : ℂ) * F x
    rw [Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀
      (Complex.ofReal_ne_zero.mpr (weight_pos n x).ne'), one_mul]
  have hI : Integrable (fun x : Xₙ ↦ (1 + W x) * ‖H x‖^2) νₙ := by
    apply ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (c-a))).mp
      (Lp.memLp (c-a))).congr
    filter_upwards [herror] with x hx
    rw [← hx,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos n x),mul_pow]
    exact congrArg (fun r : ℝ ↦ r * ‖H x‖^2) (weight_sq n x)
  have hn : Integrable (fun x : Xₙ ↦ ‖H x‖ ^ 2) νₙ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable H)).mp (Lp.memLp H)
  have hw : Integrable (complexWeightedDensity n d) νₙ := by
    apply (hI.sub hn).congr
    exact Eventually.of_forall (fun x ↦ by
      change (1+W x)*‖H x‖^2-‖H x‖^2=W x*‖H x‖^2
      ring)
  have hsum : ‖d‖^2 + (∫ x : Xₙ, complexWeightedDensity n d x ∂νₙ) = ‖c-a‖^2 := by
    have hparseval : ‖H‖ = ‖d‖ := (Lp.fourierTransformₗᵢ Xₙ ℂ).norm_map d
    rw [← hparseval,l2_norm_sq n H,l2_norm_sq n (c-a),← integral_add hn hw]
    apply integral_congr_ae
    filter_upwards [herror] with x hx
    rw [← hx,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos n x),mul_pow]
    have hb : b x ^ 2 = 1+W x := weight_sq n x
    change ‖H x‖^2 + W x*‖H x‖^2 = b x^2 * ‖H x‖^2
    rw [hb]
    ring
  refine ⟨g,hw,?_⟩
  change ‖d‖^2 + (∫ x : Xₙ, complexWeightedDensity n d x ∂νₙ) < ε^2
  rw [hsum]
  have hh : ‖c-a‖ < ε := by
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.mp hca).trans (half_lt_self hε)
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mpr hh

end BCCK.EuclideanWeightedFourierApproximation

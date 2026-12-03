module

public import PAM.BoundedHeatSemigroup
public import PAM.BoundedHeatCompatibility
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Uniform time continuity on bounded physical functions

The original Hilbert generator bounds the diagonal kernel increment uniformly in
the vertex. Conservation then bounds the off-diagonal row mass, giving a uniform
operator increment on bounded functions. The semigroup law propagates this bound
to a Lipschitz estimate in time, so continuity is in operator norm.
-/

@[expose] public section

open Set
open scoped NNReal Classical

namespace PAM.LocallyFiniteGraph.WeightedGraph

noncomputable section

variable {V : Type*} (G : WeightedGraph V)

private theorem norm_hilbertHeat_sub_id_le (h : ℝ) (hh : 0 ≤ h) :
    ‖G.heatOperator h - ContinuousLinearMap.id ℂ G.Hilbert‖ ≤ 2 * h := by
  have hd : ∀ r ∈ Icc (0 : ℝ) h, HasDerivWithinAt G.heatOperator
      (G.laplacianOperator.comp (G.heatOperator r)) (Icc 0 h) r :=
    fun r _ ↦ (G.heatOperator_hasDerivAt r).hasDerivWithinAt
  have hb : ∀ r ∈ Ico (0 : ℝ) h,
      ‖G.laplacianOperator.comp (G.heatOperator r)‖ ≤ 2 := by
    intro r hr
    calc
      _ ≤ ‖G.laplacianOperator‖ * ‖G.heatOperator r‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 2 * 1 := mul_le_mul G.norm_laplacianOperator_le
        (G.norm_heatOperator_le r hr.1) (norm_nonneg _) (by norm_num)
      _ = 2 := mul_one 2
  have he := norm_image_sub_le_of_norm_deriv_le_segment' hd hb h ⟨hh, le_rfl⟩
  simpa only [G.heatOperator_zero, sub_zero] using he

private theorem norm_kernelVector (x : V) : ‖G.kernelVector x‖ = (G.rootMass x)⁻¹ := by
  classical
  rw [kernelVector, lp.norm_single (by norm_num), norm_inv,
    Complex.norm_of_nonneg (G.rootMass_pos x).le]

private theorem one_sub_heatKernel_mass_le (t : ℝ≥0) (x : V) :
    1 - G.heatKernel t x x * G.mass x ≤
      ‖G.heatOperator t - ContinuousLinearMap.id ℂ G.Hilbert‖ := by
  let A := G.heatOperator t - ContinuousLinearMap.id ℂ G.Hilbert
  have hi : inner ℂ (G.kernelVector x) (A (G.kernelVector x)) =
      (G.heatKernel t x x : ℂ) - (G.mass x : ℂ)⁻¹ := by
    simp only [A, sub_apply, ContinuousLinearMap.id_apply, inner_sub_right]
    rw [← G.heatKernelComplex_eq_inner, ← G.ofReal_heatKernel t t.property,
      G.inner_kernelVector, G.value_kernelVector]
    simp
  have hk := G.norm_kernelVector x
  have hr : 0 ≤ (G.rootMass x)⁻¹ := inv_nonneg.mpr (G.rootMass_pos x).le
  have hb : ‖(G.heatKernel t x x : ℂ) - (G.mass x : ℂ)⁻¹‖ ≤
      ‖A‖ * ((G.rootMass x)⁻¹) ^ 2 := by
    calc
      _ = ‖inner ℂ (G.kernelVector x) (A (G.kernelVector x))‖ := by rw [hi]
      _ ≤ ‖G.kernelVector x‖ * ‖A (G.kernelVector x)‖ := norm_inner_le_norm _ _
      _ ≤ (G.rootMass x)⁻¹ * (‖A‖ * (G.rootMass x)⁻¹) := by
        rw [hk]
        exact mul_le_mul_of_nonneg_left (by simpa only [hk] using
          (A.le_opNorm (G.kernelVector x))) hr
      _ = _ := by ring
  have hreal : ‖(G.heatKernel t x x : ℂ) - (G.mass x : ℂ)⁻¹‖ =
      |G.heatKernel t x x - (G.mass x)⁻¹| := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [hreal] at hb
  have hc : ((G.rootMass x)⁻¹) ^ 2 * G.mass x = 1 := by
    rw [← G.rootMass_sq]
    field_simp [G.rootMass_ne_zero x]
  have hm : |G.heatKernel t x x - (G.mass x)⁻¹| * G.mass x ≤ ‖A‖ := by
    calc
      _ ≤ (‖A‖ * ((G.rootMass x)⁻¹) ^ 2) * G.mass x :=
        mul_le_mul_of_nonneg_right hb (G.mass_pos x).le
      _ = _ := by rw [mul_assoc, hc, mul_one]
  have he : 1 - G.heatKernel t x x * G.mass x =
      -(G.heatKernel t x x - (G.mass x)⁻¹) * G.mass x := by
    have hm0 : G.mass x ≠ 0 := (G.mass_pos x).ne'
    rw [neg_mul, sub_mul, inv_mul_cancel₀ hm0]
    ring
  rw [he]
  exact (mul_le_mul_of_nonneg_right (neg_le_abs _) (G.mass_pos x).le).trans hm

private def offDiagonalWeight (t : ℝ≥0) (x y : V) : ℝ :=
  if y = x then 0 else G.heatKernel t x y * G.mass y

private theorem summable_offDiagonalWeight (t : ℝ≥0) (x : V) :
    Summable (G.offDiagonalWeight t x) := by
  classical
  apply (G.summable_heatKernel_mass t t.property x).of_norm_bounded
  intro y
  by_cases hy : y = x
  · subst y
    simp only [offDiagonalWeight, ite_true, norm_zero]
    exact mul_nonneg (G.heatKernel_nonneg t t.property x x) (G.mass_pos x).le
  · rw [offDiagonalWeight, ite_eq_right hy, Real.norm_eq_abs]
    exact le_of_eq (abs_of_nonneg
      (mul_nonneg (G.heatKernel_nonneg t t.property x y) (G.mass_pos y).le))

private theorem tsum_offDiagonalWeight (t : ℝ≥0) (x : V) :
    ∑' y, G.offDiagonalWeight t x y = 1 - G.heatKernel t x x * G.mass x := by
  classical
  have h := (G.summable_heatKernel_mass t t.property x).tsum_eq_add_tsum_ite x
  rw [G.tsum_heatKernel_mass t t.property x] at h
  change 1 = G.heatKernel t x x * G.mass x + ∑' y, G.offDiagonalWeight t x y at h
  linarith

private theorem norm_boundedHeat_apply_sub_le (t : ℝ≥0) (f : G.Bounded) (x : V) :
    ‖G.boundedHeatOperator t f x - f x‖ ≤
      (1 - G.heatKernel t x x * G.mass x) * (2 * ‖f‖) := by
  classical
  have he : G.boundedHeatOperator t f x - f x =
      ∑' y, (G.heatKernel t x y : ℂ) * (f y - f x) * (G.mass y : ℂ) := by
    have h := G.boundedHeatOperator_apply t (f - G.boundedConstant (f x)) x
    simpa only [map_sub, lp.coeFn_sub, Pi.sub_apply, G.boundedHeatOperator_constant,
      G.boundedConstant_apply] using h
  rw [he]
  have hs : HasSum (G.offDiagonalWeight t x)
      (1 - G.heatKernel t x x * G.mass x) := by
    simpa only [G.tsum_offDiagonalWeight] using (G.summable_offDiagonalWeight t x).hasSum
  apply tsum_of_norm_bounded (hs.mul_right (2 * ‖f‖))
  intro y
  by_cases hy : y = x
  · simp [hy, offDiagonalWeight]
  · have hq := G.heatKernel_nonneg t t.property x y
    have hm : 0 ≤ G.mass y := (G.mass_pos y).le
    simp only [offDiagonalWeight, ite_eq_right hy, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hq, abs_of_nonneg hm]
    have hf : ‖f y - f x‖ ≤ 2 * ‖f‖ := by
      calc
        _ ≤ ‖f y‖ + ‖f x‖ := norm_sub_le _ _
        _ ≤ ‖f‖ + ‖f‖ := add_le_add
          (lp.norm_apply_le_norm ENNReal.top_ne_zero f y)
          (lp.norm_apply_le_norm ENNReal.top_ne_zero f x)
        _ = _ := by ring
    calc
      _ ≤ G.heatKernel t x y * (2 * ‖f‖) * G.mass y :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hf (G.heatKernel_nonneg t t.property x y))
          (G.mass_pos y).le
      _ = _ := by ring

/-- A uniform operator increment estimate on all bounded physical functions. -/
theorem norm_boundedHeatOperator_sub_id_le (t : ℝ≥0) :
    ‖G.boundedHeatOperator t - ContinuousLinearMap.id ℂ G.Bounded‖ ≤ 4 * (t : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) t.property)
  intro f
  apply lp.norm_le_of_forall_le (mul_nonneg (mul_nonneg (by norm_num) t.property)
    (norm_nonneg f))
  intro x
  change ‖G.boundedHeatOperator t f x - f x‖ ≤ _
  apply (G.norm_boundedHeat_apply_sub_le t f x).trans
  have hd := (G.one_sub_heatKernel_mass_le t x).trans (G.norm_hilbertHeat_sub_id_le t t.property)
  calc
    _ ≤ (2 * (t : ℝ)) * (2 * ‖f‖) :=
      mul_le_mul_of_nonneg_right hd (mul_nonneg (by norm_num) (norm_nonneg f))
    _ = _ := by
      change (2 * (t : ℝ)) * (2 * ‖f‖) = (4 * (t : ℝ)) * ‖f‖
      ring

private theorem norm_boundedHeatOperator_sub_le_of_le (s t : ℝ≥0) (hst : s ≤ t) :
    ‖G.boundedHeatOperator t - G.boundedHeatOperator s‖ ≤ 4 * ((t : ℝ) - s) := by
  have he : G.boundedHeatOperator t - G.boundedHeatOperator s =
      (G.boundedHeatOperator (t - s) - ContinuousLinearMap.id ℂ G.Bounded).comp
        (G.boundedHeatOperator s) := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp,
      ← G.boundedHeatOperator_add, tsub_add_cancel_of_le hst]
  rw [he]
  calc
    _ ≤ ‖G.boundedHeatOperator (t - s) - ContinuousLinearMap.id ℂ G.Bounded‖ *
        ‖G.boundedHeatOperator s‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (4 * ((t - s : ℝ≥0) : ℝ)) * 1 :=
      mul_le_mul (G.norm_boundedHeatOperator_sub_id_le (t - s))
        (G.norm_boundedHeatOperator_le s) (norm_nonneg _)
        (mul_nonneg (by norm_num) (t - s).property)
    _ = _ := by rw [mul_one, NNReal.coe_sub hst]

/-- The bounded physical heat operators are Lipschitz in operator norm on nonnegative time. -/
theorem lipschitzWith_boundedHeatOperator : LipschitzWith 4 G.boundedHeatOperator := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [dist_eq_norm, NNReal.dist_eq]
  by_cases hst : s ≤ t
  · have hreal : (s : ℝ) ≤ t := by exact_mod_cast hst
    rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hreal), neg_sub]
    exact G.norm_boundedHeatOperator_sub_le_of_le s t hst
  · have hts : t ≤ s := le_of_not_ge hst
    have hreal : (t : ℝ) ≤ s := by exact_mod_cast hts
    rw [abs_of_nonneg (sub_nonneg.mpr hreal)]
    exact G.norm_boundedHeatOperator_sub_le_of_le t s hts

/-- Time continuity of the extension holds in operator norm, not just pointwise. -/
theorem continuous_boundedHeatOperator : Continuous G.boundedHeatOperator :=
  G.lipschitzWith_boundedHeatOperator.continuous

/-- Every bounded physical input has a supremum-norm-continuous heat evolution. -/
theorem continuous_boundedHeatOperator_apply (f : G.Bounded) :
    Continuous (fun t : ℝ≥0 ↦ G.boundedHeatOperator t f) :=
  G.continuous_boundedHeatOperator.clm_apply continuous_const

end

end PAM.LocallyFiniteGraph.WeightedGraph

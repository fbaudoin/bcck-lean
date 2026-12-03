module

public import BCCK.NestedIntervalReflectedLaw

/-! # The actual folded law has the reflected Gaussian image density -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology EuclideanSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.NestedIntervalReflectedDensity

open NestedIntervalReflectedLaw

/-- The scalar coordinate parametrization preserves the original Euclidean volume. -/
def axisIso : ℝ ≃ₗᵢ[ℝ] Line where
  toLinearEquiv := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.toLinearEquiv
  norm_map' x := by
    change ‖axis x‖ = ‖x‖
    rw [PiLp.norm_eq_of_L2, Fintype.sum_unique]
    exact Real.sqrt_sq (norm_nonneg x)

theorem axisIso_apply (x : ℝ) : axisIso x = axis x := rfl

private theorem abs_preimage (A : Set HalfLine) :
    axis ⁻¹' (fold ⁻¹' A) = (Subtype.val '' A) ∪ (fun x : ℝ ↦ -x) ⁻¹' (Subtype.val '' A) := by
  let B : Set ℝ := Subtype.val '' A
  have hB : B ⊆ Ici 0 := by rintro x ⟨y,_,rfl⟩; exact y.property
  ext x
  have hx : fold (axis x) ∈ A ↔ |x| ∈ B := by
    constructor
    · intro h
      exact ⟨fold (axis x), h, rfl⟩
    · rintro ⟨y,hy,he⟩
      have h : y = fold (axis x) := Subtype.ext he
      rwa [← h]
  change fold (axis x) ∈ A ↔ x ∈ B ∨ -x ∈ B
  rw [hx]
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h]
    refine ⟨Or.inl, ?_⟩
    rintro (h₁ | h₁)
    · exact h₁
    · have he : x = 0 := le_antisymm (neg_nonneg.mp (hB h₁)) h
      simpa only [he, neg_zero] using h₁
  · rw [abs_of_neg (lt_of_not_ge h)]
    refine ⟨Or.inr, ?_⟩
    rintro (h₁ | h₁)
    · exact (h (hB h₁)).elim
    · exact h₁

/-- The law on the original half-line has the sum of the direct and reflected
Gaussian densities with respect to ordinary Lebesgue measure. -/
theorem image_density (t : ℝ≥0) (ht : 0 < t) (x : HalfLine)
    (A : Set HalfLine) (hA : MeasurableSet A) :
    (law x).real ((fun a : HalfPath ↦ a t) ⁻¹' A) =
      ∫ y in (Subtype.val '' A),
        EuclideanGaussianSource.sourceKernel 1 t (axis x) (axis y) +
          EuclideanGaussianSource.sourceKernel 1 t (axis x) (axis (-y)) := by
  rw [marginal_density t ht x A hA]
  let B : Set ℝ := Subtype.val '' A
  let N := (fun y : ℝ ↦ -y) ⁻¹' B
  let f (y : Line) := EuclideanGaussianSource.sourceKernel 1 t (axis x) y
  let g (y : ℝ) := f (axis y)
  have hB : MeasurableSet B := (MeasurableEmbedding.subtype_coe measurableSet_Ici).measurableSet_image.mpr hA
  have hB₀ : B ⊆ Ici 0 := by rintro y ⟨z,_,rfl⟩; exact z.property
  have hN : MeasurableSet N := measurable_neg hB
  have hfg : Integrable f volume := by
    simpa only [f, EuclideanGaussianSource.sourceKernel,
      PositiveTimeHeat.zeroExtend_of_pos _ (NNReal.coe_pos.mpr ht)] using
      EuclideanGaussianHeat.integrable_row (t:ℝ) (axis x)
  have hg : Integrable g volume := axisIso.measurePreserving.integrable_comp_emb
    axisIso.toMeasurableEquiv.measurableEmbedding |>.mpr hfg
  let j : ℝ ≃ₗᵢ[ℝ] ℝ := LinearIsometryEquiv.neg ℝ
  have hg' : Integrable (fun y : ℝ ↦ g (-y)) volume :=
    j.measurePreserving.integrable_comp_emb j.toMeasurableEquiv.measurableEmbedding |>.mpr hg
  have hj : ∫ y in N, g y = ∫ y in B, g (-y) := by
    simpa only [j, LinearIsometryEquiv.coe_neg, neg_neg] using
      j.measurePreserving.setIntegral_preimage_emb j.toMeasurableEquiv.measurableEmbedding
        (fun y : ℝ ↦ g (-y)) B
  have hdis : AEDisjoint (volume : Measure ℝ) B N := by
    apply measure_mono_null (t := ({0} : Set ℝ)) _ (measure_singleton 0)
    rintro y ⟨hy,hy'⟩
    have h₀ : 0 ≤ y := hB₀ hy
    have h₁ : 0 ≤ -y := hB₀ hy'
    exact le_antisymm (neg_nonneg.mp h₁) h₀
  have he : (∫ y in fold ⁻¹' A, f y) = ∫ y in axis ⁻¹' (fold ⁻¹' A), g y := by
    exact (axisIso.measurePreserving.setIntegral_preimage_emb
      axisIso.toMeasurableEquiv.measurableEmbedding f (fold ⁻¹' A)).symm
  change (∫ y in fold ⁻¹' A, f y) = ∫ y in B, g y + g (-y)
  rw [he, abs_preimage A, setIntegral_union₀ hdis hN.nullMeasurableSet
    hg.integrableOn hg.integrableOn, hj, integral_add hg.integrableOn hg'.integrableOn]

/-- The reflected Gaussian density on the closed half-line. -/
def imageKernel (t : ℝ) (x y : HalfLine) : ℝ :=
  EuclideanGaussianSource.sourceKernel 1 t (axis x) (axis y) +
    EuclideanGaussianSource.sourceKernel 1 t (axis x) (axis (-(y:ℝ)))

/-- Both Gaussian terms are positive, and the reflected term is bounded by
the direct term because both endpoints lie in the half-line. -/
theorem kernel_bound_by_direct (t : ℝ) (ht : 0 < t) (x y : HalfLine) :
    EuclideanGaussianSource.sourceKernel 1 t (axis x) (axis y) ≤ imageKernel t x y ∧
      imageKernel t x y ≤ 2 * EuclideanGaussianSource.sourceKernel 1 t (axis x) (axis y) := by
  have hD : dist (axis x) (axis y) ≤ dist (axis x) (axis (-(y:ℝ))) := by
    simp only [← axisIso_apply, axisIso.dist_map, Real.dist_eq, sub_neg_eq_add]
    rw [abs_of_nonneg (add_nonneg x.property y.property)]
    have hx0 : (0:ℝ) ≤ x := x.property
    have hy0 : (0:ℝ) ≤ y := y.property
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hD' : (dist (axis x) (axis y))^2 ≤ (dist (axis x) (axis (-(y:ℝ))))^2 :=
    pow_le_pow_left₀ dist_nonneg hD _
  have hp₀ := (EuclideanGaussianSource.properties 1).nonneg t ht (axis x) (axis (-(y:ℝ)))
  have hp : EuclideanGaussianSource.sourceKernel 1 t (axis x) (axis (-(y:ℝ))) ≤
      EuclideanGaussianSource.sourceKernel 1 t (axis x) (axis y) := by
    simp only [EuclideanGaussianSource.sourceKernel, PositiveTimeHeat.zeroExtend_of_pos _ ht,
      EuclideanGaussianHeat.kernel_formula t ht]
    apply mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hD') (by positivity))
  unfold imageKernel
  constructor <;> linarith

/-- At the reflecting endpoint the image formula is exactly twice the
original Gaussian diagonal. -/
theorem endpoint_kernel (t : ℝ) :
    imageKernel t ⟨0, le_rfl⟩ ⟨0, le_rfl⟩ =
      2 * EuclideanGaussianSource.sourceKernel 1 t 0 0 := by
  have h : axis 0 = 0 := by ext i; rfl
  simp only [imageKernel, neg_zero, h, two_mul]

/-- The actual image density cannot have a positive all-time diagonal
lower power with walk dimension strictly exceeding two. -/
theorem endpoint_no_lower (d c : ℝ) (hd : 2 < d) (hc : 0 < c) :
    ¬ ∀ t > 0, c * t ^ (-(1:ℝ)/d) ≤ imageKernel t ⟨0, le_rfl⟩ ⟨0, le_rfl⟩ := by
  simpa only [endpoint_kernel] using
    NestedIntervalWalkDimension.doubled_gaussian_no_lower d c hd hc

end BCCK.NestedIntervalReflectedDensity

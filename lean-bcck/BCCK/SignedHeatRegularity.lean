module
public import BCCK.HeatSpatialSmoothing

/-! Positive bounded-profile control yields the literal signed L∞ source condition.
A bounded measurable representative is constructed; no pointwise bound is assumed
on an arbitrary original L∞ representative. -/
@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace BCCK.SignedHeatRegularity
variable {X : Type*} [MeasurableSpace X] [MetricSpace X]

omit [MetricSpace X] in
/-- Constructive bounded measurable representative with the exact original essential norm. -/
theorem bounded_representative (μ : Measure X) (f : X → ℝ) (hf : MemLp f ∞ μ) :
    ∃ g : X → ℝ, Measurable g ∧ g =ᵐ[μ] f ∧ ∀ x, ‖g x‖ ≤ lpNorm f ∞ μ := by
  let N := lpNorm f ∞ μ
  let F := hf.aestronglyMeasurable.mk f
  let g := fun x ↦ max (-N) (min N (F x))
  have hN : 0 ≤ N := lpNorm_nonneg
  have hFm : Measurable F := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg : Measurable g := measurable_const.max (measurable_const.min hFm)
  have hb (x : X) : ‖g x‖ ≤ N := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  refine ⟨g,hg,?_,hb⟩
  filter_upwards [hf.aestronglyMeasurable.ae_eq_mk, ae_le_lpNorm_exponent_top hf] with x hx hn
  rw [Real.norm_eq_abs, abs_le] at hn
  change max (-N) (min N (F x)) = f x
  change f x = F x at hx
  rw [← hx, min_eq_right hn.2, max_eq_right hn.1]

/-- All original signed L∞ classes inherit the literal wBE estimate, with only
one factor2 from shifting a bounded representative into [0,2‖f‖∞]. -/
theorem of_nonnegative (μ : Measure X) (p : ℝ → X → X → ℝ)
    (heat : SourceHeatKernelProperties.Properties μ p) (κ dw A : ℝ)
    (hpos : ∀ t > 0, ∀ (g : X → ℝ), Measurable g → (∀ y, 0 ≤ g y) →
      ∀ L ≥ 0, (∀ y, ‖g y‖ ≤ L) → ∀ x y,
      |HeatSpatialSmoothing.average μ p t g x - HeatSpatialSmoothing.average μ p t g y| ≤
        A*dist x y^κ*t^(-κ/dw)*L) :
    HeatSpatialSmoothing.WeakBakryEmery μ p κ dw (2*A) := by
  intro t ht f hf x y
  obtain ⟨g,hg,hgf,hgb⟩ := bounded_representative μ f hf
  let N := lpNorm f ∞ μ
  have hN : 0 ≤ N := lpNorm_nonneg
  let G := fun z ↦ g z + N
  have hGm : Measurable G := hg.add measurable_const
  have hgn (z : X) : 0 ≤ G z := by
    have hh := hgb z
    rw [Real.norm_eq_abs, abs_le] at hh
    dsimp only [G]
    linarith
  have hGb (z : X) : ‖G z‖ ≤ 2*N := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hgn z)]
    have hh := hgb z
    rw [Real.norm_eq_abs, abs_le] at hh
    dsimp only [G]
    linarith
  have hgtop : MemLp g ∞ μ := memLp_top_of_bound hg.aestronglyMeasurable N (ae_of_all μ hgb)
  have hshift (z : X) : HeatSpatialSmoothing.average μ p t G z =
      HeatSpatialSmoothing.average μ p t g z + N := by
    have hk := HeatL2Operator.integrable_kernel_row μ (p t) (heat.mass t ht) z
    have hi := HeatSpatialSmoothing.integrable_average μ p heat.mass t ht g hgtop z
    change (∫ v, p t z v*(g v+N) ∂μ) = (∫ v, p t z v*g v ∂μ) + N
    simp_rw [mul_add]
    rw [integral_add hi (hk.mul_const N), integral_mul_const, heat.mass t ht z, one_mul]
  have hh := hpos t ht G hGm hgn (2*N) (mul_nonneg (by norm_num) hN) hGb x y
  rw [hshift x, hshift y, HeatSpatialSmoothing.average_congr μ p t hgf x,
    HeatSpatialSmoothing.average_congr μ p t hgf y] at hh
  simp only [add_sub_add_right_eq_sub] at hh
  convert hh using 1; dsimp only [N]; ring

end BCCK.SignedHeatRegularity

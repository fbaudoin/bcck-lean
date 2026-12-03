module
public import BCCK.ConditionalSpatialMoments

/-! # Tonelli and Jensen for replacing the independent middle heat kernel -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace BCCK.MiddleKernelJensen

variable {X A Ω : Type*} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace Ω]
  (μ : Measure X) [SFinite μ] (P : Measure A) (Q : Measure Ω) [IsProbabilityMeasure Q]
  (K : (X × X) × Ω → ℝ≥0∞) (hK : Measurable K)
  (g f : X × A → ℝ≥0∞) (hg : Measurable g) (hf : Measurable f)

/-- Actual original outer average with an independently sampled middle kernel. -/
def nested (w : A × Ω) : ℝ≥0∞ :=
  ∫⁻ z, g (z,w.1) * ConditionalSpatialMoments.average μ K z f w ∂μ
local notation "N" => nested μ K g f

include hK hg hf in
/-- The literal nested average is jointly measurable in both samples. -/
theorem measurable_nested : Measurable N := by
  let k : ((A × Ω) × X) × X → ℝ≥0∞ := fun y ↦
    K ((y.1.2,y.2),y.1.1.2) * f (y.2,y.1.1.1)
  have hk : Measurable k := (hK.comp (by fun_prop)).mul (hf.comp (by fun_prop))
  let j : (A × Ω) × X → ℝ≥0∞ := fun y ↦ g (y.2,y.1.1) * ∫⁻ z, k (y,z) ∂μ
  have hj : Measurable j := (hg.comp (by fun_prop)).mul hk.lintegral_prod_right'
  exact hj.lintegral_prod_right'

include hK hg hf in
/-- Tonelli replaces the actual middle kernel by its exact pointwise mean. -/
theorem mean (p : X → X → ℝ≥0∞)
    (hp : ∀ z y, (∫⁻ ω, K ((z,y),ω) ∂Q) = p z y) (a : A) :
    (∫⁻ ω, N (a,ω) ∂Q) = ∫⁻ z, g (z,a)*(∫⁻ y, p z y * f (y,a) ∂μ) ∂μ := by
  let k : (Ω × X) × X → ℝ≥0∞ := fun y ↦ K ((y.1.2,y.2),y.1.1) * f (y.2,a)
  have hk : Measurable k := (hK.comp (by fun_prop)).mul (hf.comp (by fun_prop))
  let j : Ω × X → ℝ≥0∞ := fun y ↦ g (y.2,a) * ∫⁻ z, k (y,z) ∂μ
  have hj : Measurable j := (hg.comp (by fun_prop)).mul hk.lintegral_prod_right'
  calc
    _ = ∫⁻ ω, ∫⁻ z, j (ω,z) ∂μ ∂Q := rfl
    _ = ∫⁻ z, ∫⁻ ω, j (ω,z) ∂Q ∂μ := lintegral_lintegral_swap hj.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro z
      have hm : Measurable (fun ω ↦ ConditionalSpatialMoments.average μ K z f (a,ω)) :=
        (ConditionalSpatialMoments.measurable_average μ K hK z f hf).comp
          (measurable_const.prodMk measurable_id)
      change (∫⁻ ω, g (z,a) * ConditionalSpatialMoments.average μ K z f (a,ω) ∂Q) = _
      rw [lintegral_const_mul _ hm]
      exact congrArg (g (z,a) * ·) (NonnegativeKernelOperator.mean μ Q K hK p z (hp z)
        (fun y ↦ f (y,a)) (hf.comp (measurable_id.prodMk measurable_const)))

include hK hg hf in
/-- A genuine heat minorization gives a product bound through the independent middle interval. -/
theorem lower_rank_one (p : X → X → ℝ≥0∞)
    (hp : ∀ z y, (∫⁻ ω, K ((z,y),ω) ∂Q) = p z y)
    (c : ℝ≥0∞) (v : X → ℝ≥0∞) (hv : Measurable v)
    (hm : ∀ z y, c*v z*v y ≤ p z y) (q : ℝ) (hq : 1 ≤ q) :
    (∫⁻ a, (c*(∫⁻ z, g (z,a)*v z ∂μ)*(∫⁻ y, v y*f (y,a) ∂μ)) ^ q ∂P) ≤
      ∫⁻ w, N w ^ q ∂P.prod Q := by
  have hN := measurable_nested μ K hK g f hg hf
  rw [lintegral_prod _ (hN.pow_const q).aemeasurable]
  apply lintegral_mono
  intro a
  have hV : Measurable (fun y ↦ v y * f (y,a)) :=
    hv.mul (hf.comp (measurable_id.prodMk measurable_const))
  have hG : Measurable (fun z ↦ g (z,a) * v z) :=
    (hg.comp (measurable_id.prodMk measurable_const)).mul hv
  let B := ∫⁻ y, v y * f (y,a) ∂μ
  have hs (z : X) : c*v z*B ≤ ∫⁻ y, p z y * f (y,a) ∂μ := by
    rw [← lintegral_const_mul (c*v z) hV]
    apply lintegral_mono
    intro y
    change c*v z*(v y*f (y,a)) ≤ p z y*f (y,a)
    rw [← mul_assoc]
    exact mul_le_mul' (hm z y) le_rfl
  have he : c*(∫⁻ z, g (z,a)*v z ∂μ)*B = ∫⁻ z, g (z,a)*(c*v z*B) ∂μ := by
    rw [mul_comm c, mul_assoc,← lintegral_mul_const (c*B) hG]
    apply lintegral_congr
    intro z
    ac_rfl
  have hA : Measurable (fun ω ↦ N (a,ω)) := hN.comp (measurable_const.prodMk measurable_id)
  have hn := PositiveIntegralMoment.probability_jensen Q q hq _ hA
  rw [mean μ Q K hK g f hg hf p hp a] at hn
  apply le_trans _ hn
  apply ENNReal.rpow_le_rpow _ (zero_le_one.trans hq)
  rw [he]
  exact lintegral_mono (fun z ↦ mul_le_mul' le_rfl (hs z))
end BCCK.MiddleKernelJensen

module
public import BCCK.NonnegHeatProfiles

/-! # Original bounded nonnegative heat profiles compose and vary continuously at positive times -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace BCCK.HeatBoundedProfileSemigroup

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  (p : ℝ → X → X → ℝ) (heat : SourceHeatKernelProperties.Properties μ p)
  (f : X → ℝ) (hf : Measurable f) (B : ℝ) (hB : 0 ≤ B)
  (hn : ∀ y, 0 ≤ f y) (hb : ∀ y, ‖f y‖ ≤ B)
local notation "P" => fun t ↦ HeatInitialProfile.value μ p f t

include heat hn in
/-- A literal positive-time heat profile of a nonnegative function is nonnegative. -/
theorem nonneg (t : ℝ) (ht : 0 < t) (x : X) : 0 ≤ P t x := by
  change 0 ≤ HeatInitialProfile.value μ p f t x
  rw [HeatInitialProfile.value,ite_eq_left ht,HeatSpatialSmoothing.average]
  exact integral_nonneg (fun y ↦ mul_nonneg (heat.nonneg t ht x y) (hn y))

include heat hb in
theorem norm_le (t : ℝ) (ht : 0 < t) (x : X) : ‖P t x‖ ≤ B := by
  change ‖HeatInitialProfile.value μ p f t x‖ ≤ B
  rw [HeatInitialProfile.value,ite_eq_left ht,HeatSpatialSmoothing.average]
  exact HeatStrongFeller.norm_integral_le μ (p t)
    (HeatL2Operator.integrable_kernel_row μ (p t) (heat.mass t ht))
    (heat.nonneg t ht) (heat.mass t ht) x f B hb

variable [SigmaFinite μ]

include heat hf hb hn in
/-- Genuine heat composition for each bounded measurable nonnegative test. -/
theorem compose (t s : ℝ) (ht : 0 < t) (hs : 0 < s) (x : X) :
    HeatInitialProfile.value μ p (P s) t x = P (t+s) x := by
  let H := NonnegHeatProfiles.value μ p
  let F := fun y ↦ ENNReal.ofReal (f y)
  let G := P s
  have hF : MemLp f ⊤ μ := memLp_top_of_bound hf.aestronglyMeasurable B (ae_of_all μ hb)
  have hGm : Measurable G := (HeatInitialProfile.measurable_value μ p heat.measurable f hf).comp
    (measurable_const.prodMk measurable_id)
  have hGn := nonneg μ p heat f hn s hs
  have hG : MemLp G ⊤ μ := memLp_top_of_bound hGm.aestronglyMeasurable B
    (ae_of_all μ (norm_le μ p heat f B hb s hs))
  have hGe : (fun y ↦ ENNReal.ofReal (G y)) = H s F :=
    funext (fun y ↦ (NonnegHeatProfiles.ofReal_eq μ p heat s hs f hF (ae_of_all μ hn) y).symm)
  apply (ENNReal.ofReal_eq_ofReal_iff
    (nonneg μ p heat G hGn t ht x) (nonneg μ p heat f hn (t+s) (add_pos ht hs) x)).mp
  rw [← NonnegHeatProfiles.ofReal_eq μ p heat t ht G hG (ae_of_all μ hGn) x,
    ← NonnegHeatProfiles.ofReal_eq μ p heat (t+s) (add_pos ht hs) f hF (ae_of_all μ hn) x,hGe]
  exact NonnegHeatProfiles.compose μ p heat t s ht hs F hf.ennreal_ofReal x

variable [MetricSpace X]
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})

omit [SigmaFinite μ] in
include heat hp hf hb in
/-- Bounded observables have continuous original heat averages as positive time varies. -/
theorem add_tendsto (t : ℝ) (ht : 0 < t) (x : X) :
    Tendsto (fun ε : ℝ≥0 ↦ P (t+ε) x) (𝓝[>] 0) (𝓝 (P t x)) := by
  let J (ε : ℝ≥0) (y : X) := p (t+ε) x y
  have hp' (ε : ℝ≥0) : 0 < t+(ε:ℝ) := add_pos_of_pos_of_nonneg ht ε.coe_nonneg
  have hM (ε : ℝ≥0) : (∫ y, J ε y ∂μ) = 1 := heat.mass _ (hp' ε) x
  have hI (ε : ℝ≥0) : Integrable (J ε) μ :=
    HeatL2Operator.integrable_kernel_row μ (p (t+ε)) (heat.mass _ (hp' ε)) x
  have hC (y : X) : ContinuousAt (fun ε : ℝ≥0 ↦ J ε y) 0 := by
    have he : Continuous (fun ε : ℝ≥0 ↦ ((t+(ε:ℝ)),(x,y))) := by fun_prop
    exact (hp.comp_continuous he (fun ε ↦ hp' ε)).continuousAt
  have h := (HeatStrongFeller.continuousAt_bounded_integral μ J hI
    (fun ε ↦ heat.nonneg _ (hp' ε) x) hM 0 hC f hf B hb).tendsto
  have he (ε : ℝ≥0) : (∫ y, J ε y * f y ∂μ) = P (t+ε) x := by
    simp only [J,HeatInitialProfile.value,ite_eq_left (hp' ε),HeatSpatialSmoothing.average]
  simp only [he,NNReal.coe_zero, add_zero] at h
  exact h.mono_left nhdsWithin_le_nhds
end BCCK.HeatBoundedProfileSemigroup

module
public import BCCK.BoundedHeatMarginalApproximation
public import BCCK.BoundedOccupationLimit

/-! # The actual heat-smoothed bounded-potential occupation tends to the original tilt -/

@[expose] public section
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace BCCK.BoundedOccupationHeatLimit

variable {X A : Type*} [MetricSpace X] [MeasurableSpace X] [MeasurableSpace A]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (Q : Measure A) [IsProbabilityMeasure Q]
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (x : X) (hlaw : ∀ t : ℝ≥0, 0 < t → ∀ E : Set X, MeasurableSet E →
    Q.real (B t ⁻¹' E) = ∫ y in E, p t x y ∂μ)
  (ψ : X → ℝ) (hψ : Measurable ψ)

variable (M : ℝ) (hM : 0 ≤ M) (hb : ∀ y, ‖ψ y‖ ≤ M)
  (w : A → ℝ) (hw : MemLp w ∞ Q) (T : ℝ≥0) (β : ℝ)

include hB hlaw hψ heat s hp hM hb hw in
/-- Exact limit of the original regularized path tilt for any bounded Borel potential. -/
theorem tendsto_tilt :
    Tendsto (fun ε : ℝ≥0 ↦ ∫ a, w a*Real.exp
      (β*∫ t in Ioo (0:ℝ) T, HeatInitialProfile.value μ p ψ ε (B t.toNNReal a)) ∂Q)
      (𝓝[>] 0) (𝓝 (∫ a, w a*Real.exp (β*∫ t in Ioo (0:ℝ) T, ψ (B t.toNNReal a)) ∂Q)) := by
  let ν := volume.restrict (Ioo (0:ℝ) T)
  let : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  let F (ε : ℝ≥0) (z : ℝ × A) := HeatInitialProfile.value μ p ψ ε (B z.1.toNNReal z.2)
  let G (z : ℝ × A) := ψ (B z.1.toNNReal z.2)
  have hP : Measurable (fun z : ℝ × A ↦ B z.1.toNNReal z.2) :=
    hB.comp (measurable_fst.real_toNNReal.prodMk measurable_snd)
  have hF (ε : ℝ≥0) : Measurable (F ε) :=
    (HeatInitialProfile.measurable_value μ p heat.measurable ψ hψ).comp
      (measurable_const.prodMk hP)
  have hG : Measurable G := hψ.comp hP
  have hψtop : MemLp ψ ∞ μ :=
    memLp_top_of_bound hψ.aestronglyMeasurable M (ae_of_all μ hb)
  let U := M+lpNorm ψ ∞ μ
  have hFV : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, ∀ z, ‖F ε z‖ ≤ U := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    intro z
    have he : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
    change ‖HeatInitialProfile.value μ p ψ ε (B z.1.toNNReal z.2)‖ ≤ U
    rw [Real.norm_eq_abs]
    exact (HeatInitialProfile.abs_value_le μ p heat.nonneg heat.mass ψ hψtop ε he _).trans
      (le_add_of_nonneg_left hM)
  have hGV (z : ℝ × A) : ‖G z‖ ≤ U := (hb _).trans (le_add_of_nonneg_right lpNorm_nonneg)
  have hLimit : ∀ᵐ t ∂ν, Tendsto (fun ε : ℝ≥0 ↦ ∫ a, ‖F ε (t,a)-G (t,a)‖ ∂Q)
      (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) T))]
      with t ht
    have ht' : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht.1
    exact (show Tendsto (fun ε : ℝ≥0 ↦ ∫ a, ‖F ε (t,a)-G (t,a)‖ ∂Q)
      (𝓝[>] 0) (𝓝 0) from by
        exact BoundedHeatMarginalApproximation.tendsto_average μ p heat s hp Q B hB x hlaw ψ hψ M hM hb t.toNNReal ht')
  exact BoundedOccupationLimit.expectation ν Q _ F G (Eventually.of_forall hF) hG U hFV hGV w hw β hLimit
end BCCK.BoundedOccupationHeatLimit

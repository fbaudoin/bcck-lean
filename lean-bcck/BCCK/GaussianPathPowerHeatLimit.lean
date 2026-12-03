module

public import BCCK.BoundedOccupationPowers
public import BCCK.WhiteOccupationSectionError
public import BCCK.BoundedHeatMarginalApproximation

/-! # Original heat approximation for each actual diffusion occupation coefficient -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

noncomputable section

namespace BCCK.GaussianPathPowerHeatLimit

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)
  (Q : Measure A) [IsProbabilityMeasure Q] (B : ℝ≥0 → A → X)
  (hB : Measurable (Function.uncurry B))
  (V : X → ℝ) (hV : Measurable V) (M : ℝ) (hM : 0 ≤ M) (hVb : ∀ y, ‖V y‖ ≤ M)

include k hB hV hM hVb in
/-- Positive-time marginal approximation yields the exact original
starting-law limit at every order, without taking a supremum over time. -/
theorem of_marginals (w : A → ℝ) (hw : MemLp w ∞ Q) (T : ℝ≥0) (β : ℝ) (n : ℕ)
    (h : ∀ t : ℝ≥0, 0 < t →
      Tendsto (fun ε : ℝ≥0 ↦ ∫ a, |HeatInitialProfile.value μ p V ε (B t a) - V (B t a)| ∂Q)
        (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε : ℝ≥0 ↦ ∫ a, w a *
      (β * ∫ s in Ioo (0 : ℝ) T, HeatInitialProfile.value μ p V ε (B s.toNNReal a)) ^ n /
        n.factorial ∂Q)
      (𝓝[>] 0) (𝓝 (∫ a, w a * (β * ∫ s in Ioo (0 : ℝ) T, V (B s.toNNReal a)) ^ n /
        n.factorial ∂Q)) := by
  let dt := volume.restrict (Ioo (0 : ℝ) (T : ℝ))
  let : IsFiniteMeasure dt := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  let F (ε : ℝ≥0) (a : ℝ × A) := HeatInitialProfile.value μ p V ε (B a.1.toNNReal a.2)
  let G (a : ℝ × A) := V (B a.1.toNNReal a.2)
  have hPath : Measurable (fun z : ℝ × A ↦ B z.1.toNNReal z.2) :=
    hB.comp (measurable_fst.real_toNNReal.prodMk measurable_snd)
  have hF (ε : ℝ≥0) : Measurable (F ε) :=
    (HeatInitialProfile.measurable_value μ p k.measurable V hV).comp
      (measurable_const.prodMk hPath)
  have hG : Measurable G := hV.comp hPath
  have hVtop : MemLp V ∞ μ :=
    memLp_top_of_bound hV.aestronglyMeasurable M (ae_of_all μ hVb)
  let U := M + lpNorm V ∞ μ
  have hUM : M ≤ U := le_add_of_nonneg_right lpNorm_nonneg
  have hFV : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, ∀ z, ‖F ε z‖ ≤ U := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    intro z
    change ‖HeatInitialProfile.value μ p V ε (B z.1.toNNReal z.2)‖ ≤ U
    rw [Real.norm_eq_abs]
    exact (HeatInitialProfile.abs_value_le μ p k.nonneg k.mass V hVtop ε
      (NNReal.coe_pos.mpr hε) _).trans (le_add_of_nonneg_left hM)
  have hGV (z : ℝ × A) : ‖G z‖ ≤ U := (hVb _).trans hUM
  have hMarginal : ∀ᵐ t ∂dt, Tendsto (fun ε : ℝ≥0 ↦ ∫ a, ‖F ε (t, a) - G (t, a)‖ ∂Q)
      (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [ae_restrict_mem (μ := volume)
      (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) T))] with t ht
    simpa only [Real.norm_eq_abs] using h t.toNNReal (Real.toNNReal_pos.mpr ht.1)
  exact BoundedOccupationPowers.tendsto dt Q _ F G (Eventually.of_forall hF)
    hG U (hM.trans hUM) hFV hGV w hw β n hMarginal

end BCCK.GaussianPathPowerHeatLimit

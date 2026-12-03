module
public import BCCK.TemporalNoise
public import PAM.HilbertStepEnergy

/-! # Exact L² transport between original positive-real and nonnegative time

Zero has zero Lebesgue measure. Both directions are genuinely measure
preserving, and inverse representatives agree in the original measures.
-/

@[expose] public section
open MeasureTheory Set
open scoped Topology ENNReal
noncomputable section
namespace BCCK.PositiveTimeL2Equivalence

/-- Original nonnegative Lebesgue time pushes to original strictly positive real time. -/
theorem measurePreserving_coe : MeasurePreserving NNReal.toReal
    PAM.HilbertStepEnergy.timeMeasure TemporalNoise.timeMeasure := by
  refine ⟨NNReal.continuous_coe.measurable, ?_⟩
  rw [PAM.HilbertStepEnergy.timeMeasure,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap]
  have hr : Set.range NNReal.toReal = Ici (0 : ℝ) := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact t.property
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  rw [hr, TemporalNoise.timeMeasure, restrict_Ioi_eq_restrict_Ici]

/-- The actual inverse time reading preserves the original measure too. -/
theorem measurePreserving_toNNReal : MeasurePreserving Real.toNNReal
    TemporalNoise.timeMeasure PAM.HilbertStepEnergy.timeMeasure := by
  refine ⟨continuous_real_toNNReal.measurable, ?_⟩
  rw [← measurePreserving_coe.map_eq, Measure.map_map continuous_real_toNNReal.measurable
    NNReal.continuous_coe.measurable]
  have he : Real.toNNReal ∘ NNReal.toReal = id := by
    funext t
    exact Real.toNNReal_coe
  rw [he, Measure.map_id]

variable (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Real-time reading of an original nonnegative-time L² class. -/
def forward : Lp H 2 PAM.HilbertStepEnergy.timeMeasure →ₗᵢ[ℝ] TemporalNoise.Space H :=
  Lp.compMeasurePreservingₗᵢ ℝ Real.toNNReal measurePreserving_toNNReal

/-- Original nonnegative-time reading of a positive-real-time class. -/
def backward : TemporalNoise.Space H →ₗᵢ[ℝ] Lp H 2 PAM.HilbertStepEnergy.timeMeasure :=
  Lp.compMeasurePreservingₗᵢ ℝ NNReal.toReal measurePreserving_coe

/-- The two genuine transports recover each original positive-time class. -/
theorem forward_backward (g : TemporalNoise.Space H) : forward H (backward H g) = g := by
  apply Lp.ext
  have hb := measurePreserving_toNNReal.quasiMeasurePreserving.ae_eq_comp
    (Lp.coeFn_compMeasurePreserving g measurePreserving_coe)
  filter_upwards [Lp.coeFn_compMeasurePreserving (backward H g) measurePreserving_toNNReal,
    hb, ae_restrict_mem measurableSet_Ioi] with t ht hb hpos
  exact ht.trans (hb.trans (congrArg g (Real.coe_toNNReal t hpos.le)))

/-- Actual onto isometry of the two original temporal L² spaces. -/
def equivalence : Lp H 2 PAM.HilbertStepEnergy.timeMeasure ≃ₗᵢ[ℝ] TemporalNoise.Space H :=
  LinearIsometryEquiv.ofSurjective (forward H) (fun g ↦ ⟨backward H g, forward_backward H g⟩)

end BCCK.PositiveTimeL2Equivalence

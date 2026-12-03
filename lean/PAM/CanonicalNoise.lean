module

public import PAM.IntrinsicSimpleIntegral
public import Mathlib.Probability.HasLaw

/-! # The actual coordinate-law realization of the original graph noise -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

namespace PAM.CanonicalNoise

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- Coordinate sample space for the whole time/spatial noise field. -/
abbrev Space (V : Type*) := (ℝ≥0 × V) → ℝ

/-- The actual original noise field, regarded as one product-valued random variable. -/
def process (ω : Ω) : Space V := fun p ↦ N.W p.1 p.2 ω

/-- The whole original coordinate field is measurable. -/
theorem measurable_process : Measurable (process N) :=
  measurable_pi_iff.mpr (fun p ↦ N.measurable p.1 p.2)

/-- Its law is the pushforward of the original probability measure. -/
def law : Measure (Space V) := μ.map (process N)

/-- The coordinate-law realization is a probability space; no completeness is asserted. -/
instance law_isProbability : IsProbabilityMeasure (law N) := by
  have := N.gaussian.isProbabilityMeasure
  change IsProbabilityMeasure (μ.map (process N))
  exact (Measure.isProbabilityMeasure_map_iff (measurable_process N).aemeasurable).mpr
    inferInstance

/-- The canonical coordinate process is genuinely Gaussian under its actual pushforward law. -/
theorem gaussian : IsGaussianProcess (fun p : ℝ≥0 × V ↦ fun w : Space V ↦ w p) (law N) := by
  constructor
  intro S
  have hm : Measurable (fun w : Space V ↦ fun i : S ↦ w i) :=
    measurable_pi_iff.mpr (fun i ↦ measurable_pi_apply (i : ℝ≥0 × V))
  refine ⟨hm.aemeasurable, ?_⟩
  change IsGaussian ((μ.map (process N)).map (fun w : Space V ↦ fun i : S ↦ w i))
  rw [Measure.map_map hm (measurable_process N)]
  exact (N.gaussian.hasGaussianLaw S).isGaussian_map

/-- Canonical coordinates have their original zero means. -/
theorem centered (t : ℝ≥0) (x : V) : (∫ w : Space V, w (t, x) ∂law N) = 0 := by
  rw [law, integral_map (measurable_process N).aemeasurable
    (measurable_pi_apply (t, x)).aestronglyMeasurable]
  exact N.centered t x

/-- Canonical coordinates retain the original raw covariance, with its original signs. -/
theorem moment (s t : ℝ≥0) (x y : V) :
    (∫ w : Space V, w (s, x) * w (t, y) ∂law N) = min (s : ℝ) t * N.covariance x y := by
  rw [law, integral_map (f := fun w : Space V ↦ w (s, x) * w (t, y))
    (measurable_process N).aemeasurable
    ((measurable_pi_apply (s, x)).mul (measurable_pi_apply (t, y))).aestronglyMeasurable]
  exact N.moment s t x y

/-- The original graph-noise object realized by the actual coordinate law. -/
def noise : IntrinsicSimpleIntegral.Noise (Space V) V (law N) where
  W t x w := w (t, x)
  covariance := N.covariance
  measurable _ _ := measurable_pi_apply _
  gaussian := gaussian N
  centered := centered N
  moment := moment N

end PAM.CanonicalNoise

module

public import PAM.ProbabilityCompletion
public import PAM.CanonicalNoise
public import PAM.Covariance
public import Mathlib.Probability.IdentDistrib

/-! # Original Gaussian graph noise on its actual probability-space completion

The original coordinate field is pulled back along a measure-preserving map.
Specializing to the identity on underlying points gives genuine Gaussian noise
on the ambient completion, with exactly the original covariance and joint law.
No completeness hypothesis on the original probability space is imposed. This
module does not assert descent of an arbitrary completion-only mild solution.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace PAM.NoiseCompletion

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  (N : IntrinsicSimpleIntegral.Noise Ω V μ)

section Pullback
variable {A : Type*} [MeasurableSpace A] {ν : Measure A}

/-- Pull back the literal coordinates and all their Gaussian laws, means and raw cross moments. -/
def pullback (F : A → Ω) (hF : MeasurePreserving F ν μ) :
    IntrinsicSimpleIntegral.Noise A V ν where
  W t x a := N.W t x (F a)
  covariance := N.covariance
  measurable t x := (N.measurable t x).comp hF.measurable
  gaussian := by
    constructor
    intro S
    have hm : Measurable (fun ω ↦ fun i : S ↦ N.W i.val.1 i.val.2 ω) :=
      measurable_pi_iff.mpr (fun i ↦ N.measurable i.val.1 i.val.2)
    refine ⟨(hm.comp hF.measurable).aemeasurable, ?_⟩
    change IsGaussian (ν.map ((fun ω ↦ fun i : S ↦ N.W i.val.1 i.val.2 ω) ∘ F))
    rw [← Measure.map_map hm hF.measurable, hF.map_eq]
    exact (N.gaussian.hasGaussianLaw S).isGaussian_map
  centered t x := by
    have h := hF.hasLaw.integral_comp (N.measurable t x).aestronglyMeasurable
    exact h.trans (N.centered t x)
  moment s t x y := by
    have h := hF.hasLaw.integral_comp
      ((N.measurable s x).mul (N.measurable t y)).aestronglyMeasurable
    exact h.trans (N.moment s t x y)

/-- The whole original coordinate field, not only its separate coordinates, retains its law. -/
theorem pullback_process_identDistrib (F : A → Ω) (hF : MeasurePreserving F ν μ) :
    IdentDistrib (CanonicalNoise.process (pullback N F hF)) (CanonicalNoise.process N) ν μ := by
  have hm := CanonicalNoise.measurable_process N
  refine ⟨(hm.comp hF.measurable).aemeasurable, hm.aemeasurable, ?_⟩
  change ν.map (CanonicalNoise.process N ∘ F) = μ.map (CanonicalNoise.process N)
  rw [← Measure.map_map hm hF.measurable, hF.map_eq]

end Pullback

/-- The original Gaussian graph noise realized on the actual ambient completion of its measure. -/
def noise : IntrinsicSimpleIntegral.Noise (NullMeasurableSpace Ω μ) V μ.completion :=
  pullback N (ProbabilityCompletion.forget μ) (ProbabilityCompletion.measurePreserving_forget μ)

/-- Completion preserves the original coordinate on every underlying sample,
without modification. -/
@[simp] theorem value_noise (t : ℝ≥0) (x : V) (ω : NullMeasurableSpace Ω μ) :
    (noise N).W t x ω = N.W t x (ProbabilityCompletion.forget μ ω) := rfl

/-- The raw covariance, including signs and unbounded diagonals, is literally unchanged. -/
@[simp] theorem covariance_noise : (noise N).covariance = N.covariance := rfl

/-- The extended diagonal supremum is unchanged even before a finiteness hypothesis is supplied. -/
@[simp] theorem diagonalBound_noise :
    Covariance.diagonalBound (noise N).covariance = Covariance.diagonalBound N.covariance := rfl

/-- The actual original Gaussian coordinate process has the same whole-field law
after completion. -/
theorem process_identDistrib :
    IdentDistrib (CanonicalNoise.process (noise N)) (CanonicalNoise.process N) μ.completion μ :=
  pullback_process_identDistrib N (ProbabilityCompletion.forget μ)
    (ProbabilityCompletion.measurePreserving_forget μ)

/-- Every chosen coordinate family retains its joint law; in particular all finite laws agree. -/
theorem coordinates_identDistrib {ι : Type*} (coordinates : ι → ℝ≥0 × V) :
    IdentDistrib (fun ω i ↦ (noise N).W (coordinates i).1 (coordinates i).2 ω)
      (fun ω i ↦ N.W (coordinates i).1 (coordinates i).2 ω) μ.completion μ :=
  (process_identDistrib N).comp
    (measurable_pi_iff.mpr (fun i ↦ measurable_pi_apply (coordinates i)))

/-- Completed coordinates have exactly the original zero mean. -/
theorem centered (t : ℝ≥0) (x : V) : (∫ ω, (noise N).W t x ω ∂μ.completion) = 0 :=
  (noise N).centered t x

/-- Completed coordinates have the original raw covariance at every deterministic pair of times. -/
theorem moment (s t : ℝ≥0) (x y : V) :
    (∫ ω, (noise N).W s x ω * (noise N).W t y ω ∂μ.completion) =
      min (s : ℝ) t * N.covariance x y :=
  (noise N).moment s t x y

end PAM.NoiseCompletion

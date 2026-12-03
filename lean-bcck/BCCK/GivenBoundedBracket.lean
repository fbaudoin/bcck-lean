module
public import BCCK.GivenBracketConvergence

/-! # A uniformly bounded original time grid limit has a true bracket moment estimate -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace BCCK.GivenBoundedBracket

open PAM.HilbertStepEnergy (timeMeasure)
open GivenBracketConvergence (bracket)
variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "Pr" => GivenPredictableIntegral.process D basis
local notation "Tμ" => timeMeasure.prod P

/-- The finite time window makes a fixed bounded amplitude a genuine bracket envelope. -/
theorem moment_le_of_approx (T R : ℝ≥0) (p C : ℝ) (hp : 2 ≤ p) (hC : 0 ≤ C)
    (f : ℕ → ℝ≥0 × Ω → H) (g : ℝ≥0 × Ω → H)
    (hf : ∀ n, StronglyMeasurable[D.filtration.predictable] (f n))
    (hg : StronglyMeasurable[D.filtration.predictable] g)
    (hf₂ : ∀ n, MemLp (f n) 2 Tμ) (hg₂ : MemLp g 2 Tμ)
    (hl : Tendsto (fun n ↦ (hf₂ n).toLp (f n)) atTop (𝓝 (hg₂.toLp g)))
    (hF : ∀ n q, ‖f n q‖ ≤ R) (hG : ∀ q, ‖g q‖ ≤ R)
    (hM : ∀ n, Integrable (fun ω ↦ |Pr (f n) (hf n) (hf₂ n) T ω|^p) P ∧
      (∫ ω, |Pr (f n) (hf n) (hf₂ n) T ω|^p ∂P) ≤
        C * ∫ ω, bracket T (f n) ω ^ (p/2) ∂P) :
    Integrable (fun ω ↦ |Pr g hg hg₂ T ω|^p) P ∧
      (∫ ω, |Pr g hg hg₂ T ω|^p ∂P) ≤ C * ∫ ω, bracket T g ω^(p/2) ∂P := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let ν := timeMeasure.restrict (Ioc 0 T)
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by
    rw [PAM.HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)
  have hE : Integrable (fun _ : Ω × ℝ≥0 ↦ (R : ℝ)^2) (P.prod ν) := integrable_const _
  have hEp : Integrable (fun ω : Ω ↦ (∫ _ : ℝ≥0, (R : ℝ)^2 ∂ν)^(p/2)) P :=
    integrable_const _
  apply GivenBracketConvergence.moment_le_of_approx D basis T p C hp hC f g hf hg hf₂ hg₂ hl
    (fun _ ↦ (R : ℝ)^2) hE hEp _ _ hM
  · intro n
    exact Eventually.of_forall (fun q ↦ (sq_le_sq₀ (norm_nonneg _) R.coe_nonneg).mpr (hF n (q.2,q.1)))
  · exact Eventually.of_forall (fun q ↦ (sq_le_sq₀ (norm_nonneg _) R.coe_nonneg).mpr (hG (q.2,q.1)))

end BCCK.GivenBoundedBracket

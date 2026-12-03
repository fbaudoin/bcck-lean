module
public import BCCK.GivenBracketConvergence
public import BCCK.RadialCap

/-! # Removing deterministic radial caps in the original bracket estimate -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace BCCK.GivenBracketCap

open PAM.HilbertStepEnergy (timeMeasure)
open GivenBracketConvergence (bracket)
variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "Pr" => GivenPredictableIntegral.process D basis
local notation "Tμ" => timeMeasure.prod P

include D in
omit [CompleteSpace H] [P.IsComplete] in
/-- Original pathwise bracket is finite and integrable under the original L² energy. -/
theorem bracket_integrable (T : ℝ≥0) (g : ℝ≥0 × Ω → H) (hg₂ : MemLp g 2 Tμ) :
    Integrable (bracket T g) P := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let ν := timeMeasure.restrict (Ioc 0 T)
  have hs : MeasurePreserving (Prod.swap : Ω × ℝ≥0 → ℝ≥0 × Ω)
      (P.prod ν) (ν.prod P) := Measure.measurePreserving_swap
  have hl : MemLp g 2 (ν.prod P) := hg₂.mono_measure
    (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hm : MemLp (fun q : Ω × ℝ≥0 ↦ g (q.2,q.1)) 2 (P.prod ν) := hl.comp_measurePreserving hs
  exact ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm).integral_prod_left

/-- A genuine cap sequence passes the source estimate with the original bracket as envelope. -/
theorem moment_le_of_caps (T : ℝ≥0) (p C : ℝ) (hp : 2 ≤ p) (hC : 0 ≤ C)
    (g : ℝ≥0 × Ω → H) (hg : StronglyMeasurable[D.filtration.predictable] g) (hg₂ : MemLp g 2 Tμ)
    (hB : Integrable (fun ω ↦ (bracket T g ω)^(p/2)) P)
    (hM : ∀ n : ℕ, let f := fun q ↦ RadialCap.cap (n : ℝ≥0) (g q)
      let hf := @RadialCap.stronglyMeasurable_cap H _ _ (ℝ≥0 × Ω) D.filtration.predictable (n : ℝ≥0) g hg
      let hf₂ := RadialCap.memLp_cap (n : ℝ≥0) hg₂
      Integrable (fun ω ↦ |Pr f hf hf₂ T ω|^p) P ∧
        (∫ ω, |Pr f hf hf₂ T ω|^p ∂P) ≤ C * ∫ ω, (bracket T f ω)^(p/2) ∂P) :
    Integrable (fun ω ↦ |Pr g hg hg₂ T ω|^p) P ∧
      (∫ ω, |Pr g hg hg₂ T ω|^p ∂P) ≤ C * ∫ ω, (bracket T g ω)^(p/2) ∂P := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let ν := timeMeasure.restrict (Ioc 0 T)
  let R : ℕ → ℝ≥0 := fun n ↦ n
  have hR : Tendsto R atTop atTop := tendsto_natCast_atTop_atTop
  have hs : MeasurePreserving (Prod.swap : Ω × ℝ≥0 → ℝ≥0 × Ω)
      (P.prod ν) (ν.prod P) := Measure.measurePreserving_swap
  have hl : MemLp g 2 (ν.prod P) := hg₂.mono_measure
    (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hm : MemLp (fun q : Ω × ℝ≥0 ↦ g (q.2,q.1)) 2 (P.prod ν) := hl.comp_measurePreserving hs
  have hI := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  apply GivenBracketConvergence.moment_le_of_approx D basis T p C hp hC
    (fun n q ↦ RadialCap.cap (R n) (g q)) g
    (fun n ↦ @RadialCap.stronglyMeasurable_cap H _ _ (ℝ≥0 × Ω) D.filtration.predictable (R n) g hg) hg
    (fun n ↦ RadialCap.memLp_cap (R n) hg₂) hg₂
    (RadialCap.tendsto_cap_Lp hg₂ hR) (fun q ↦ ‖g (q.2,q.1)‖^2) hI hB _ _ hM
  · intro n
    exact Eventually.of_forall (fun q ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (RadialCap.norm_cap_le (R n) (g (q.2,q.1))))
  · exact Eventually.of_forall (fun _ ↦ le_rfl)

end BCCK.GivenBracketCap

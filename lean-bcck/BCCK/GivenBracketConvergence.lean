module
public import BCCK.SampleBracketLimit
public import BCCK.MomentFatou
public import BCCK.GivenItoLpContinuity
public import BCCK.JointLpSubsequence

/-! # Passing actual original bracket estimates through product L² approximation -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace BCCK.GivenBracketConvergence

open PAM.HilbertStepEnergy (timeMeasure)
variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "I" => GivenItoLpContinuity.atTime D basis
local notation "Pr" => GivenPredictableIntegral.process D basis
local notation "Tμ" => timeMeasure.prod P

/-- The actual original pathwise bracket at the prescribed horizon. -/
def bracket (T : ℝ≥0) (ψ : ℝ≥0 × Ω → H) (ω : Ω) : ℝ :=
  ∫ s in Ioc 0 T, ‖ψ (s,ω)‖^2 ∂timeMeasure

/-- Actual (L^2) limits plus a genuine integrable bracket envelope pass
any common-order bracket estimate to the original limiting Itô value. -/
theorem moment_le_of_approx (T : ℝ≥0) (p C : ℝ) (hp : 2 ≤ p) (hC : 0 ≤ C)
    (f : ℕ → ℝ≥0 × Ω → H) (g : ℝ≥0 × Ω → H)
    (hf : ∀ n, StronglyMeasurable[D.filtration.predictable] (f n))
    (hg : StronglyMeasurable[D.filtration.predictable] g)
    (hf₂ : ∀ n, MemLp (f n) 2 Tμ) (hg₂ : MemLp g 2 Tμ)
    (hl : Tendsto (fun n ↦ (hf₂ n).toLp (f n)) atTop (𝓝 (hg₂.toLp g)))
    (G : Ω × ℝ≥0 → ℝ)
    (hG : Integrable G (P.prod (timeMeasure.restrict (Ioc 0 T))))
    (hGp : Integrable (fun ω ↦ (∫ s in Ioc 0 T, G (ω,s) ∂timeMeasure)^(p/2)) P)
    (hFd : ∀ n, ∀ᵐ q ∂P.prod (timeMeasure.restrict (Ioc 0 T)), ‖f n (q.2,q.1)‖^2 ≤ G q)
    (hgd : ∀ᵐ q ∂P.prod (timeMeasure.restrict (Ioc 0 T)), ‖g (q.2,q.1)‖^2 ≤ G q)
    (hM : ∀ n, Integrable (fun ω ↦ |Pr (f n) (hf n) (hf₂ n) T ω|^p) P ∧
      (∫ ω, |Pr (f n) (hf n) (hf₂ n) T ω|^p ∂P) ≤
        C * ∫ ω, bracket T (f n) ω ^ (p/2) ∂P) :
    Integrable (fun ω ↦ |Pr g hg hg₂ T ω|^p) P ∧
      (∫ ω, |Pr g hg hg₂ T ω|^p ∂P) ≤ C * ∫ ω, bracket T g ω^(p/2) ∂P := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let ν := timeMeasure.restrict (Ioc 0 T)
  have hswap : MeasurePreserving (Prod.swap : Ω × ℝ≥0 → ℝ≥0 × Ω)
      (P.prod timeMeasure) Tμ := Measure.measurePreserving_swap
  have hrestrict : P.prod ν ≤ P.prod timeMeasure :=
    Measure.prod_mono le_rfl Measure.restrict_le_self
  let X (n : ℕ) := Pr (f n) (hf n) (hf₂ n) T
  let Y := Pr g hg hg₂ T
  have hI := GivenItoLpContinuity.tendsto_atTime D basis T f g hf hg hf₂ hg₂ hl
  obtain ⟨k,hk,h₁,h₂⟩ := JointLpSubsequence.exists_ae_tendsto_both Tμ P
    (fun n ↦ (hf₂ n).toLp (f n)) (hg₂.toLp g) (fun n ↦ I T (f n) (hf n) (hf₂ n))
    (I T g hg hg₂) hl hI f g X Y (fun n ↦ (hf₂ n).coeFn_toLp) hg₂.coeFn_toLp
    (fun n ↦ (GivenItoLpContinuity.process_ae D basis T (f n) (hf n) (hf₂ n)).symm)
    (GivenItoLpContinuity.process_ae D basis T g hg hg₂).symm
  let F (n : ℕ) (q : Ω × ℝ≥0) := ‖f (k n) (q.2,q.1)‖^2
  let b (q : Ω × ℝ≥0) := ‖g (q.2,q.1)‖^2
  have hF : ∀ n, AEStronglyMeasurable (F n) (P.prod ν) := by
    intro n
    exact (((hf₂ (k n)).aestronglyMeasurable.norm.pow 2).comp_quasiMeasurePreserving
      hswap.quasiMeasurePreserving).mono_measure hrestrict
  have hb : AEStronglyMeasurable b (P.prod ν) :=
    ((hg₂.aestronglyMeasurable.norm.pow 2).comp_quasiMeasurePreserving
      hswap.quasiMeasurePreserving).mono_measure hrestrict
  have ht : ∀ᵐ q ∂P.prod ν, Tendsto (fun n ↦ F n q) atTop (𝓝 (b q)) := by
    have hh := ((hswap.quasiMeasurePreserving.ae h₁).filter_mono (ae_mono hrestrict))
    filter_upwards [hh] with q hq
    exact (continuous_norm.pow 2).continuousAt.tendsto.comp hq
  have hB := SampleBracketLimit.tendsto_bracket_moment P ν (p/2) (by linarith)
    F b G hF hb hG
    (fun n ↦ (hFd (k n)).mono (fun q hq ↦ ⟨sq_nonneg _,hq⟩))
    (hgd.mono (fun q hq ↦ ⟨sq_nonneg _,hq⟩)) ht hGp
  have hlimit : Tendsto (fun n ↦ C * ∫ ω, bracket T (f (k n)) ω^(p/2) ∂P) atTop
      (𝓝 (C * ∫ ω, bracket T g ω^(p/2) ∂P)) := hB.2.2.const_mul C
  have hNon : 0 ≤ C * ∫ ω, bracket T g ω^(p/2) ∂P :=
    mul_nonneg hC (integral_nonneg (fun ω ↦ Real.rpow_nonneg
      (integral_nonneg (fun _ ↦ sq_nonneg _)) _))
  have hYm : AEMeasurable Y P :=
    ((GivenPredictableIntegral.measurable_process D basis g hg hg₂).comp
      (measurable_const.prodMk measurable_id)).aemeasurable
  exact MomentFatou.abs_rpow_integrable_le p (by linarith) (X ∘ k) Y hYm h₂
    (fun n ↦ (hM (k n)).1) _ _ hNon hlimit (fun n ↦ (hM (k n)).2)

end BCCK.GivenBracketConvergence

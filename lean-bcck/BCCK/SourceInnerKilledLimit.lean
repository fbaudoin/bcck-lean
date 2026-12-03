module
public import BCCK.DominatedKernelStrongLimit
public import BCCK.InnerKilledIntegralLimit
public import BCCK.SourceBallKilledL2

/-! # Actual original killed L² operators under inner-ball exhaustion

The unchanged original process and starting laws yield the signed row limit.
Common original heat-row domination then proves strong L² convergence,
without any supplied operator limit or canonical part-domain assumption.
-/
@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace BCCK.SourceInnerKilledLimit
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
  (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
  (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
  (hc : ∀ x, ∀ᵐ ω ∂P x, Continuous (fun s : ℝ≥0 ↦ B s ω))
  (r dw c C : ℝ) (hdw : 1 < dw) (hcv : 0 < c) (hCv : 0 < C)
  (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ x, ∀ A : Set X, MeasurableSet A →
    (P x).real (B s ⁻¹' A) = ∫ v in A, p s x v ∂μ)
  (hlower : ∀ s > 0, ∀ x y,
    c * s ^ (-r) * Real.exp (-(C * (dist x y ^ dw / s) ^ (1 / (dw - 1)))) ≤ p s x y)
  (hupper : ∀ s > 0, ∀ x y,
    p s x y ≤ C * s ^ (-r) * Real.exp (-(c * (dist x y ^ dw / s) ^ (1 / (dw - 1)))))
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hsym : ∀ t > 0, ∀ x y, p t x y = p t y x) (z : X) (R : ℝ)


local notation "κ" => fun R ↦ SourceBallKilledSemigroup.kernel
  μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp z R
local notation "A" => fun R ↦ SourceBallKilledL2.operator
  μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp hsym z R

/-- Same original killed operators converge strongly along the actual strict inner radii. -/
theorem tendsto_operator (t : ℝ≥0) (ht : 0 < t) (f : Lp ℝ 2 μ) :
    Tendsto (fun n ↦ A (InnerBallExhaustion.radius R n) t ht f) atTop (𝓝 (A R t ht f)) := by
  apply DominatedKernelStrongLimit.tendsto μ (p t)
    (SourceBallKilledL2.measurable_slice p hp t ht)
    (SourceBallKilledSemigroup.nonneg p r dw c C hcv hlower t (NNReal.coe_pos.mpr ht))
    (SourceBallKilledL2.row_mass μ p P B hlaw t ht) (hsym t (NNReal.coe_pos.mpr ht))
    (C*(t:ℝ)^(-r)) (SourceBallKilledL2.upper p r dw c C hcv hCv hupper t ht)
    (κ R t) (fun n ↦ κ (InnerBallExhaustion.radius R n) t)
    (SourceBallKilledSemigroup.domination μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp z R t ht)
    (fun n ↦ SourceBallKilledSemigroup.domination μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp z (InnerBallExhaustion.radius R n) t ht)
    (SourceBallKilledSemigroup.mass_le_one μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp z R t)
    (fun n ↦ SourceBallKilledSemigroup.mass_le_one μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp z (InnerBallExhaustion.radius R n) t) f
  intro x
  exact InnerKilledIntegralLimit.tendsto_integral (P x) ℱ B hadapt (hc x) z R t
    f (Lp.stronglyMeasurable f).measurable
    (SourceBallKilledL2.integrable_row μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp z R t ht f x)
end BCCK.SourceInnerKilledLimit

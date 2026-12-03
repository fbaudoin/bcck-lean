module
public import BCCK.SemigroupLaplaceStrongLimit
public import BCCK.SourceInnerKilledLimit
public import BCCK.SourceBallKilledResolvent

/-! # Actual inner-ball resolvent convergence on the SAME original ambient L²

The original killed orbits supply every measurability, contraction and
positive-time limit input to vectorwise Bochner dominated convergence.
On the true supported state this is the existing original killed resolvent.
-/
@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace BCCK.SourceInnerKilledResolvent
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



local notation "E" => fun R ↦ SourceBallKilledEvolution.evolution μ p P ℱ B hadapt hsmp hc
  r dw c C hdw hcv hCv hlaw hlower hupper hp hsym z R
local notation "ct" => fun R ↦ SourceBallKilledC0.continuous_orbit μ p P ℱ B hadapt hsmp hc
  r dw c C hdw hcv hCv hlaw hlower hupper hp hsym z R
local notation "con" => fun R ↦ SourceBallKilledC0.norm_apply_le μ p P ℱ B hadapt hsmp hc
  r dw c C hdw hcv hCv hlaw hlower hupper hp hsym z R

/-- The genuine vectorwise Laplace operator on ambient L², with zero-time ball projection. -/
def ambient (R : ℝ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  SymmetricSemigroupResolvent.operator (E R) (ct R) (con R)

/-- Actual ambient inner-ball Laplace operators converge strongly on every original L² vector. -/
theorem tendsto (f : Lp ℝ 2 μ) :
    Tendsto (fun n ↦ ambient μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp hsym z (InnerBallExhaustion.radius R n) f) atTop
      (𝓝 (ambient μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
        hlaw hlower hupper hp hsym z R f)) := by
  apply SemigroupLaplaceStrongLimit.tendsto (E R)
    (fun n ↦ E (InnerBallExhaustion.radius R n)) (ct R)
    (fun n ↦ ct (InnerBallExhaustion.radius R n)) (con R)
    (fun n ↦ con (InnerBallExhaustion.radius R n))
  intro t ht f
  simpa only [SourceBallKilledEvolution.evolution_of_pos μ p P ℱ B hadapt hsmp hc
    r dw c C hdw hcv hCv hlaw hlower hupper hp hsym z _ ht] using
    SourceInnerKilledLimit.tendsto_operator μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp hsym z R t ht f

/-- On the true supported state this is EXACTLY the earlier original killed resolvent. -/
theorem ambient_on_state (u : SourceBallKilledState.space μ z R) :
    ambient μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp hsym
      z R (u : Lp ℝ 2 μ) =
    (SourceBallKilledResolvent.operator μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp hsym z R u : Lp ℝ 2 μ) :=
  (SourceBallKilledResolvent.ambient_operator_apply μ p P ℱ B hadapt hsmp hc r dw c C
    hdw hcv hCv hlaw hlower hupper hp hsym z R u).symm
end BCCK.SourceInnerKilledResolvent

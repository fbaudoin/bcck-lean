module
public import BCCK.SourceBallHuntNearDiagonal
public import BCCK.SourceBallHuntOperator
public import BCCK.SourceBallHuntJointContinuity
public import BCCK.SourceAhlforsKilledPart
/-!
# Jointly continuous original named-part kernel with exact core lower bound

One pair of structural constants works for all balls. The same literal Hunt
kernel represents the actual supported killed semigroup, whose full right
generator graph is the weak graph of the original named compact-interior part.
Original form regularity and full original weak association are retained;
killed association and a support-only boundary criterion are not premises.
-/
@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace BCCK.SourceNamedKilledKernel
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

  (hsym : ∀ t > 0, ∀ x y, p t x y = p t y x)
  (s : SourceHeatKernelProperties.SemigroupData μ p)

local notation "T" => SourceBallKilledState.evolution μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (ι : V →L[ℝ] Lp ℝ 2 μ) (hj : Function.Injective ι)
  (hassoc : ∀ f a : Lp ℝ 2 μ, (f,a) ∈ s.generator.graph ↔
    ClosedFormAssociation.WeakGraph ι f a)
  [CompleteSpace X]
  (hD : Dense {a : V | ∃ f : X → ℝ, Continuous f ∧ (ι a : X → ℝ) =ᵐ[μ] f})
  (hUniform : ∀ ψ : X → ℝ, Continuous ψ → HasCompactSupport ψ → ∀ ε : ℝ, 0 < ε →
    ∃ (w : V) (f : X → ℝ), Continuous f ∧ HasCompactSupport f ∧
      (ι w : X → ℝ) =ᵐ[μ] f ∧ ∀ x, |f x-ψ x| ≤ ε)
  (dh CV : ℝ)
  (hvol : ∀ x : X, ∀ a > 0, μ (Metric.ball x a) ≤ ENNReal.ofReal (CV*a^dh))
local notation "Part" => fun z R ↦ SourceNamedCoreCompletion.part μ p P B r dw c C hcv hCv
  hlaw hlower hupper hp hsym s ι hassoc z R

local notation "S" => fun z R ↦ SourceBallKilledState.space μ z R


local notation "F" => SourceBallHuntDensityMeasurable.kernel p P B
include hj hD hUniform dh CV hvol in
theorem certificate (cv : ℝ) (hcvVol : 0 < cv)
    (hlvol : ∀ x : X, ∀ a > 0, ENNReal.ofReal (cv*a^dh) ≤ μ (Metric.ball x a))
    (hr : 0 ≤ r) (hCV : 0 < CV) (hdim : dw*r=dh) :
    ∃ ε k : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < k ∧ ∀ z : X, ∀ R : ℝ, 0 < R →
      (ContinuousOn (fun q : ℝ × (X × X) ↦ F z R q.1.toNNReal q.2.1 q.2.2)
        {q | 0 < q.1 ∧ q.2.1 ∈ Metric.ball z R ∧ q.2.2 ∈ Metric.ball z R}) ∧
      (∀ t : ℝ≥0, 0 < t → ∀ f : S z R,
        ((T z R t f : Lp ℝ 2 μ) : X → ℝ) =ᵐ[μ]
          fun x ↦ ∫ y, F z R t x y*(f : Lp ℝ 2 μ) y ∂μ) ∧
      (∀ f a : S z R,
        (∃ u : Part z R, ι (u : V) = (f : Lp ℝ 2 μ) ∧ ∀ v : Part z R,
          ClosedFormAssociation.energy ι (u : V) (v : V) =
            -inner ℝ (a : Lp ℝ 2 μ) (ι (v : V))) ↔
        HasDerivWithinAt (fun t : ℝ ↦ T z R t.toNNReal f) a (Ici 0) 0) ∧
      (∀ x y, dist x z < ε^2*R → dist y z < ε^2*R →
        k*(ε*R)^(-dh) ≤ F z R (Real.toNNReal ((ε*R)^dw)) x y) := by
  have hratio : r=dh/dw := by rw [eq_div_iff (zero_lt_one.trans hdw).ne',mul_comm,hdim]
  obtain ⟨ε,k,hε,hε1,hk,hBound⟩ := SourceBallHuntNearDiagonal.source_bound μ p P ℱ B hadapt hsmp hc
    r dw c C hdw hcv hCv hlaw hlower hupper hp hr dh hdim
  refine ⟨ε,k,hε,hε1,hk,?_⟩
  intro z R hR
  refine ⟨?_,?_,?_,hBound z R hR⟩
  · exact SourceBallHuntJointContinuity.continuousOn_real_density μ p P ℱ B hadapt hsmp hc
      r dw c C hdw hcv hCv hlaw hlower hupper hp dh cv CV hcvVol hlvol hvol hr hCV hratio hsym z R
  · intro t ht f
    exact SourceBallHuntOperator.evolution_ae μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp dh cv CV hcvVol hlvol hvol hr hsym z R t ht (f : Lp ℝ 2 μ)
  · intro f a
    exact SourceAhlforsKilledPart.original_rightDerivative_iff μ p P ℱ B hadapt hsmp hc
      r dw c C hdw hcv hCv hlaw hlower hupper hp hsym s ι hj hassoc hD hUniform dh CV hvol
      z R cv hcvVol hlvol f a
end BCCK.SourceNamedKilledKernel

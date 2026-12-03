module
public import BCCK.SourceKilledPartAssociation
public import BCCK.AhlforsProper
/-!
# Original Ahlfors named-part generator

Completeness and the literal two-sided Ahlfors volume bounds derive properness.
The original form's compact-interior closure is weakly associated with the
actual killed generator on the supported state, and hence with its full
right-derivative graph. Both original regularity clauses and the honest full
original weak association are retained; no support-only part criterion is used.
-/
@[expose] public section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter UniformSpace
open scoped Topology NNReal ENNReal InnerProductSpace
noncomputable section
namespace BCCK.SourceAhlforsKilledPart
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
  (z : X) (R : ℝ)
local notation "Part" => SourceNamedCoreCompletion.part μ p P B r dw c C hcv hCv
  hlaw hlower hupper hp hsym s ι hassoc z R

local notation "S" => SourceBallKilledState.space μ z R

local notation "A" => SourceBallKilledGenerator.operator μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R

include hj hD hUniform dh CV hvol in
/-- The actual killed generator is associated with the original named part. -/
theorem original_weakGraph_iff (cv : ℝ) (hcvVol : 0 < cv)
    (hlvol : ∀ x : X, ∀ a > 0, ENNReal.ofReal (cv*a^dh) ≤ μ (Metric.ball x a))
    (f a : S) :
    (∃ u : Part, ι (u : V) = (f : Lp ℝ 2 μ) ∧ ∀ v : Part,
      ClosedFormAssociation.energy ι (u : V) (v : V) =
        -inner ℝ (a : Lp ℝ 2 μ) (ι (v : V))) ↔ (f,a) ∈ (A).graph := by
  let : ProperSpace X := AhlforsProper.properSpace μ dh cv CV hcvVol hlvol hvol
  exact SourceKilledPartAssociation.original_weakGraph_iff μ p P ℱ B hadapt hsmp hc
    r dw c C hdw hcv hCv hlaw hlower hupper hp hsym s ι hj hassoc hD hUniform
    dh CV hvol z R f a

include hj hD hUniform dh CV hvol in
/-- The same original part equation characterizes the entire right derivative graph. -/
theorem original_rightDerivative_iff (cv : ℝ) (hcvVol : 0 < cv)
    (hlvol : ∀ x : X, ∀ a > 0, ENNReal.ofReal (cv*a^dh) ≤ μ (Metric.ball x a))
    (f a : S) :
    (∃ u : Part, ι (u : V) = (f : Lp ℝ 2 μ) ∧ ∀ v : Part,
      ClosedFormAssociation.energy ι (u : V) (v : V) =
        -inner ℝ (a : Lp ℝ 2 μ) (ι (v : V))) ↔
      HasDerivWithinAt (fun t : ℝ ↦ T z R t.toNNReal f) a (Ici 0) 0 := by
  exact (original_weakGraph_iff μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
    hlaw hlower hupper hp hsym s ι hj hassoc hD hUniform dh CV hvol z R cv hcvVol hlvol f a).trans
    (SourceBallKilledGenerator.mem_graph_iff μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp hsym z R (f,a))
end BCCK.SourceAhlforsKilledPart

module
public import BCCK.SourceInnerKilledResolvent
public import BCCK.SemigroupClosedEnergy
public import BCCK.ResolventEnergyBound
/-! # Actual original projected resolvents as uniformly bounded killed-energy vectors

The true zero-time ball projection places every original L² input in the honest
supported state. Its actual resolvent energy vector preserves the exact
ambient Laplace value and has the derived energy-norm bound.
-/

@[expose] public section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter UniformSpace
open scoped Topology NNReal ENNReal InnerProductSpace
noncomputable section
namespace BCCK.SourceKilledResolventVector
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




local notation "S" => SourceBallKilledState.space μ z R
local notation "Q" => L2SetProjection.operator μ (Metric.ball z R) measurableSet_ball
local notation "T" => SourceBallKilledState.evolution μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R
local notation "ct" => SourceBallKilledState.continuous_orbit μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R
local notation "con" => SourceBallKilledState.norm_apply_le μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R
local notation "sym" => SourceBallKilledState.inner_evolution μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R
local notation "add" => SourceBallKilledState.evolution_comp μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R
local notation "zero" => SourceBallKilledState.evolution_zero μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R
local notation "R₁" => SymmetricSemigroupResolvent.operator T ct con
local notation "inj" => SymmetricSemigroupResolvent.injective_operator T ct con sym add zero
local notation "rsym" => SymmetricSemigroupResolvent.inner_operator T ct con sym
local notation "sign" => SemigroupClosedEnergy.coreSign T ct con sym add zero
local notation "F" => SemigroupClosedEnergy.Space T ct con sym add zero
local notation "j" => SemigroupClosedEnergy.inclusion T ct con sym add zero
local notation "E" => SourceBallKilledEvolution.evolution μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R
local notation "AR" => SourceInnerKilledResolvent.ambient μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R

/-- The actual original ball projection, regarded in its genuine closed supported state. -/
def projection (f : Lp ℝ 2 μ) : S := ⟨Q f,⟨f,rfl⟩⟩

/-- The existing original resolvent, now in the genuine completed killed energy. -/
def vector (f : Lp ℝ 2 μ) : F := ResolventEnergyBound.vector R₁ inj rsym sign
  (projection μ z R f)

/-- The true shifted killed-energy norm is bounded by the original ambient input norm. -/
theorem norm_vector_le (f : Lp ℝ 2 μ) : ‖vector μ p P ℱ B hadapt hsmp hc r dw c C
    hdw hcv hCv hlaw hlower hupper hp hsym z R f‖ ≤ ‖f‖ :=
  (ResolventEnergyBound.norm_vector_le R₁ inj rsym sign (projection μ z R f)).trans
    (L2SetProjection.norm_linearMap_le μ (Metric.ball z R) measurableSet_ball f)

/-- Original semigroup absorption proves the actual ambient resolvent ignores outside input. -/
theorem ambient_projection (f : Lp ℝ 2 μ) : AR (Q f) = AR f := by
  have he (t : ℝ≥0) : E t (Q f) = E t f := by
    have hh := SourceBallKilledEvolution.evolution_comp μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp hsym z R t 0
    have h := congrArg (fun A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ ↦ A f) hh
    simpa only [SourceBallKilledEvolution.evolution_zero,ContinuousLinearMap.comp_apply,
      add_zero] using h
  change (∫ t in Ioi (0 : ℝ), Real.exp (-t) • E t.toNNReal (Q f)) =
    ∫ t in Ioi (0 : ℝ), Real.exp (-t) • E t.toNNReal f
  apply integral_congr_ae
  filter_upwards with t
  rw [he]

/-- The actual completed energy vector has EXACTLY the original ambient resolvent value. -/
theorem ambient_vector (f : Lp ℝ 2 μ) :
    (j (vector μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp hsym z R f) : Lp ℝ 2 μ) = AR f := by
  rw [show j (vector μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp hsym z R f) = R₁ (projection μ z R f) from
    ResolventEnergyBound.inclusion_vector R₁ inj rsym sign (projection μ z R f)]
  change (SourceBallKilledResolvent.operator μ p P ℱ B hadapt hsmp hc r dw c C
    hdw hcv hCv hlaw hlower hupper hp hsym z R (projection μ z R f) : Lp ℝ 2 μ) = AR f
  rw [← SourceInnerKilledResolvent.ambient_on_state μ p P ℱ B hadapt hsmp hc r dw c C
    hdw hcv hCv hlaw hlower hupper hp hsym z R (projection μ z R f)]
  exact ambient_projection μ p P ℱ B hadapt hsmp hc r dw c C
    hdw hcv hCv hlaw hlower hupper hp hsym z R f
end BCCK.SourceKilledResolventVector

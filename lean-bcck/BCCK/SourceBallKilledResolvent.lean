module

public import BCCK.SymmetricSemigroupResolvent
public import BCCK.SourceBallKilledState

/-! # Actual Laplace resolvent of the SAME original supported killed evolution

Every input of the generic vectorwise construction is discharged by the
already proved original supported family. The literal integral also retains
its original ambient killed-L² representative. Norm, selfadjointness,
positivity, strict quadratic positivity, injectivity and dense range concern
the actual supported state; no ambient-outside-ball injectivity, bounded
original generator or canonical Dirichlet part-form identity is asserted.
-/

@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal NNReal Classical InnerProductSpace
noncomputable section
namespace BCCK.SourceBallKilledResolvent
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

/-- Actual vectorwise Laplace resolvent of the SAME original killed family, on its supported state. -/
def operator : S →L[ℝ] S := SymmetricSemigroupResolvent.operator T ct con

local notation "R₁" => operator μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
  hlaw hlower hupper hp hsym z R

theorem operator_apply (u : S) : R₁ u =
    ∫ t in Ioi (0 : ℝ), Real.exp (-t) • T t.toNNReal u := rfl

theorem ambient_operator_apply (u : S) :
    (R₁ u : Lp ℝ 2 μ) = ∫ t in Ioi (0 : ℝ), Real.exp (-t) •
      SourceBallKilledEvolution.evolution μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
        hlaw hlower hupper hp hsym z R t.toNNReal (u : Lp ℝ 2 μ) := by
  let J : S →L[ℝ] Lp ℝ 2 μ := (SourceBallKilledState.space μ z R).toSubmodule.subtypeL
  have hi := SymmetricSemigroupResolvent.integrable_weighted T ct con u
  change J (R₁ u) = _
  change J (∫ t in Ioi (0 : ℝ), SymmetricSemigroupResolvent.weighted T u t) = _
  rw [← J.integral_comp_comm hi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only [SymmetricSemigroupResolvent.weighted, SourceSemigroupKernelSymmetry.extend]
  rw [map_smul]
  rfl

theorem norm_operator_le : ‖R₁‖ ≤ 1 := SymmetricSemigroupResolvent.norm_operator_le T ct con

theorem inner_operator (u v : S) : inner ℝ (R₁ u) v = inner ℝ u (R₁ v) :=
  SymmetricSemigroupResolvent.inner_operator T ct con sym u v

theorem isSelfAdjoint_operator : IsSelfAdjoint R₁ :=
  SymmetricSemigroupResolvent.isSelfAdjoint_operator T ct con sym

theorem isPositive_operator : (R₁).IsPositive :=
  SymmetricSemigroupResolvent.isPositive_operator T ct con sym add

theorem inner_operator_pos (u : S) (hu : u ≠ 0) : 0 < inner ℝ u (R₁ u) :=
  SymmetricSemigroupResolvent.inner_operator_pos T ct con sym add zero u hu

theorem injective_operator : Function.Injective R₁ :=
  SymmetricSemigroupResolvent.injective_operator T ct con sym add zero

theorem denseRange_operator : DenseRange R₁ :=
  SymmetricSemigroupResolvent.denseRange_operator T ct con sym add zero

theorem inner_operator_le (u : S) : inner ℝ u (R₁ u) ≤ ‖u‖ ^ 2 :=
  SymmetricSemigroupResolvent.inner_operator_le T ct con u

end BCCK.SourceBallKilledResolvent

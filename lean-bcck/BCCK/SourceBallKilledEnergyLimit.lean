module
public import BCCK.SourceBallKilledMarkovForm
public import BCCK.SemigroupEnergyLimit

/-! # Exact zero-time energy limit of the SAME original completed killed form

The original source time operators and actual completed energy satisfy the
proved finite-energy limit on the whole energy domain. This adds no canonical
regular-part/capacity identification and uses no target limit hypothesis.
-/

@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal NNReal Classical InnerProductSpace
noncomputable section
namespace BCCK.SourceBallKilledEnergyLimit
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
local notation "add" => SourceBallKilledState.evolution_comp μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R
local notation "zero" => SourceBallKilledState.evolution_zero μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R
local notation "R₁" => SourceBallKilledResolvent.operator μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R
local notation "inj" => SourceBallKilledResolvent.injective_operator
  μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp hsym z R
local notation "rsym" => SourceBallKilledResolvent.inner_operator μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R


local notation "sym" => SourceBallKilledState.inner_evolution
  μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R
local notation "A" => SourceBallKilledGenerator.operator
  μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R
local notation "F" => SourceBallKilledForm.space
  μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R
local notation "j" => SourceBallKilledForm.inclusion
  μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R

local notation "nonpos" => SourceBallKilledGenerator.inner_operator_nonpos
  μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R
local notation "V" => ResolventEnergySpace.Space R₁ inj rsym nonpos
local instance : NormedAddCommGroup V :=
  ResolventEnergySpace.instNormedAddCommGroupSpace R₁ inj rsym nonpos
local instance : InnerProductSpace ℝ V :=
  ResolventEnergySpace.instInnerProductSpaceRealSpace R₁ inj rsym nonpos
local instance : NormedAddCommGroup F :=
  inferInstanceAs (NormedAddCommGroup (UniformSpace.Completion V))
local instance : InnerProductSpace ℝ F :=
  inferInstanceAs (InnerProductSpace ℝ (UniformSpace.Completion V))

local notation "E" => SourceBallKilledForm.energy
  μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R
local notation "Et" => SemigroupEnergyEstimates.finiteEnergy T
local notation "N" => SourceBallKilledNormalContraction.normalMap μ z R


/-- Exact positive-time energy limit of the SAME original killed completed energy. -/
theorem tendsto_finiteEnergy (u : F) :
    Tendsto (fun t : ℝ ↦ Et t (j u)) (𝓝[>] 0) (𝓝 (E u u)) :=
  SemigroupEnergyLimit.tendsto_finiteEnergy T ct con sym add zero u
end BCCK.SourceBallKilledEnergyLimit

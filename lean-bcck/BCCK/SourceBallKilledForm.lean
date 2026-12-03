module

public import BCCK.SourceBallKilledEnergy
public import BCCK.ResolventEnergySpace

/-! # Genuine completed energy of the original supported killed process

The actual operator-domain energy is completed in its proved coercive norm.
The actual L² inclusion extends injectively with dense range, so no hidden
energy vector or assumed closability premise occurs. The completed energy is
nonnegative and its shifted inner product is complete. Identifying it with the
original regular Dirichlet part form remains a separate capacity/core problem.
-/

@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory UniformSpace
open scoped Topology ENNReal NNReal Classical InnerProductSpace
noncomputable section
namespace BCCK.SourceBallKilledForm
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


local notation "R₁" => SourceBallKilledResolvent.operator μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R
local notation "inj" =>
  SourceBallKilledResolvent.injective_operator μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R
local notation "rsym" => SourceBallKilledResolvent.inner_operator μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R
local notation "A" => SourceBallKilledGenerator.operator μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R

local notation "hn" => SourceBallKilledGenerator.inner_operator_nonpos
  μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp hsym z R

/-- Actual operator domain with its shifted-energy norm. -/
abbrev coreSpace := ResolventEnergySpace.Space R₁ inj rsym hn

local instance : NormedAddCommGroup (ResolventEnergySpace.Space R₁ inj rsym hn) :=
  ResolventEnergySpace.instNormedAddCommGroupSpace R₁ inj rsym hn
local instance : InnerProductSpace ℝ (ResolventEnergySpace.Space R₁ inj rsym hn) :=
  ResolventEnergySpace.instInnerProductSpaceRealSpace R₁ inj rsym hn

/-- Its genuine Hilbert completion, before any canonical part-form identification. -/
abbrev space := Completion (ResolventEnergySpace.Space R₁ inj rsym hn)

local notation "V" => coreSpace μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R
local notation "F" => space μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R
local notation "S" => SourceBallKilledState.space μ z R

def inclusion : F →L[ℝ] S := ResolventEnergySpace.completedInclusion R₁ inj rsym hn

local notation "j" => inclusion μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R

theorem injective_inclusion : Function.Injective j :=
  ResolventEnergySpace.injective_completedInclusion R₁ inj rsym hn

theorem denseRange_inclusion : DenseRange j :=
  ResolventEnergySpace.denseRange_completedInclusion R₁ inj rsym hn

theorem norm_inclusion_le (u : F) : ‖j u‖ ≤ ‖u‖ :=
  ResolventEnergySpace.norm_completedInclusion_le R₁ inj rsym hn u

def energy (u v : F) : ℝ := ResolventEnergySpace.completedEnergy R₁ inj rsym hn u v

local notation "E" => energy μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R

theorem energy_nonneg (u : F) : 0 ≤ E u u :=
  ResolventEnergySpace.completedEnergy_nonneg R₁ inj rsym hn u

/-- The shifted form norm is exactly the complete energy-space norm. -/
theorem shifted_energy (u v : F) : inner ℝ (j u) (j v) + E u v = inner ℝ u v :=
  ResolventEnergySpace.shifted_completedEnergy R₁ inj rsym hn u v

/-- Exact agreement with the already constructed original generator energy on its core. -/
theorem energy_coe (u v : V) : E (u : F) (v : F) =
    SourceBallKilledEnergy.energy μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R
      (ResolventEnergySpace.toDomain R₁ inj rsym hn u)
      (ResolventEnergySpace.toDomain R₁ inj rsym hn v) :=
  ResolventEnergySpace.completedEnergy_coe R₁ inj rsym hn u v

/-- The same original killed resolvent is the unique weak solution on the FULL energy completion. -/
theorem variational_iff (f : S) (u : F) :
    (∀ v : F, inner ℝ (j u) (j v) + E u v = inner ℝ f (j v)) ↔
      u = (ResolventEnergySpace.resolventVector R₁ inj rsym hn f : F) := by
  simp only [shifted_energy]
  exact ResolventEnergySpace.variational_completed_iff R₁ inj rsym hn f u

end BCCK.SourceBallKilledForm

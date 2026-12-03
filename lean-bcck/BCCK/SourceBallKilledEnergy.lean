module

public import BCCK.SourceBallKilledGenerator
public import BCCK.ResolventForm

/-! # Actual killed-generator energy and its variational resolvent

This is the operator-domain bilinear energy of the SAME original killed process.
The actual source contraction proves positivity and coercivity, and the actual
source resolvent solves the variational equation uniquely. This does not assert
closedness in the energy norm, identify a regular Dirichlet part form, or replace
capacity-sensitive boundary conditions by measure-almost-everywhere support.
-/

@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal NNReal Classical InnerProductSpace
noncomputable section
namespace BCCK.SourceBallKilledEnergy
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
  SourceBallKilledResolvent.injective_operator μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp hsym z R
local notation "rsym" => SourceBallKilledResolvent.inner_operator μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R
local notation "A" => SourceBallKilledGenerator.operator μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R

/-- Literal operator-domain energy, not a claimed canonical part-form completion. -/
def energy (u v : (A).domain) : ℝ := ResolventForm.energy R₁ inj u v

def shifted (u v : (A).domain) : ℝ := ResolventForm.shifted R₁ inj u v

local notation "E" => energy μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R
local notation "E₁" => shifted μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R

theorem energy_eq (u v : (A).domain) : E u v = -inner ℝ (A u) (v : _) := rfl

theorem energy_symm (u v : (A).domain) : E u v = E v u :=
  ResolventForm.energy_symm R₁ inj rsym u v

theorem energy_nonneg (u : (A).domain) : 0 ≤ E u u :=
  ResolventForm.energy_nonneg R₁ inj
    (SourceBallKilledGenerator.inner_operator_nonpos μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp hsym z R) u

theorem shifted_coercive (u : (A).domain) : ‖(u : SourceBallKilledState.space μ z R)‖ ^ 2 ≤
    E₁ u u :=
  ResolventForm.shifted_coercive R₁ inj
    (SourceBallKilledGenerator.inner_operator_nonpos μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp hsym z R) u

/-- Exact weak characterization of the actual path-killed resolvent on its true generator domain. -/
theorem variational_iff (f : SourceBallKilledState.space μ z R) (u : (A).domain) :
    (∀ v : (A).domain, E₁ u v = inner ℝ f (v : _)) ↔
      (u : SourceBallKilledState.space μ z R) = R₁ f :=
  ResolventForm.variational_iff R₁ inj rsym f u

end BCCK.SourceBallKilledEnergy

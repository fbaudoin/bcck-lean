module
public import BCCK.SourceBallKilledForm
public import BCCK.SemigroupAveragedEnergy
public import BCCK.HilbertImageBall

/-! # Actual original killed time-average core and complete-energy closed balls

All original L² vectors have genuine generator-domain time averages, exact
endpoint generator/energy pairings and strong zero-time approximation. The
actual completed energy inclusion has closed bounded-ball images, proved by
Hilbert duality, so bounded complete-energy approximations retain membership.
No finite-time energy characterization or Markov-domain stability is assumed.
-/

@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal NNReal Classical InnerProductSpace
noncomputable section
namespace BCCK.SourceBallKilledEnergyApproximation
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

def average (t : ℝ) (f : S) : S := SemigroupTimeAverage.average T t f

local notation "avg" => average μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R

theorem norm_average_le (t : ℝ) (ht : 0 < t) (f : S) : ‖avg t f‖ ≤ ‖f‖ :=
  SemigroupTimeAverage.norm_average_le T con t ht f

theorem tendsto_average (f : S) : Tendsto (fun t ↦ avg t f) (𝓝[>] 0) (𝓝 f) :=
  SemigroupTimeAverage.tendsto_average T ct zero f

/-- Actual domain membership, without a regularity assumption on the averaged input. -/
def core (t : ℝ) (ht : 0 ≤ t) (f : S) : (A).domain :=
  SemigroupAveragedEnergy.averagedCore T ct con add zero t ht f

local notation "vavg" => core μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R

theorem core_coe (t : ℝ) (ht : 0 ≤ t) (f : S) : (vavg t ht f : S) = avg t f := rfl

theorem operator_core (t : ℝ) (ht : 0 ≤ t) (f : S) :
    A (vavg t ht f) = t⁻¹ • (T t.toNNReal f-f) :=
  SemigroupAveragedEnergy.operator_averagedCore T ct con sym add zero t ht f

theorem energy_pairing (t : ℝ) (ht : 0 ≤ t) (f : S) (v : (A).domain) :
    SourceBallKilledEnergy.energy μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp hsym z R (vavg t ht f) v =
      t⁻¹ * inner ℝ (f-T t.toNNReal f) (v : S) :=
  SemigroupAveragedEnergy.energy_pairing T ct con sym add zero t ht f v

theorem resolvent_defect_nonneg (f : S) : 0 ≤ inner ℝ f (R₁ f-R₁ (R₁ f)) :=
  SemigroupAveragedEnergy.resolvent_defect_nonneg T ct con sym add zero f

theorem isPositive_resolventDefect : (R₁ - (R₁).comp R₁).IsPositive :=
  SemigroupAveragedEnergy.isPositive_resolventDefect T ct con sym add zero

set_option maxHeartbeats 800000 in
/-- Closed bounded-energy images: the actual quadratic lower-semicontinuity seam. -/
theorem isClosed_energyImageBall (M : ℝ) (hM : 0 ≤ M) :
    IsClosed {f : S | ∃ u : F, j u = f ∧ ‖u‖ ≤ M} :=
  HilbertImageBall.isClosed_imageBall («F» := F) (H := S) j
    (SourceBallKilledForm.denseRange_inclusion
      μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp hsym z R) M hM

set_option maxHeartbeats 800000 in
/-- Actual ambient limits with bounded complete energy retain complete energy membership. -/
theorem exists_energy_of_tendsto (M : ℝ) (hM : 0 ≤ M) (u : ℕ → F)
    (hb : ∀ n, ‖u n‖ ≤ M) {f : S} (hl : Tendsto (fun n ↦ j (u n)) atTop (𝓝 f)) :
    ∃ v : F, j v = f ∧ ‖v‖ ≤ M :=
  HilbertImageBall.exists_image_of_tendsto («F» := F) (H := S) j
    (SourceBallKilledForm.denseRange_inclusion
      μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp hsym z R) M hM u hb hl
end BCCK.SourceBallKilledEnergyApproximation

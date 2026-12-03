module
public import BCCK.SourceBallKilledEnergyApproximation
public import BCCK.SourceBallKilledNormalContraction
public import BCCK.SemigroupClosedEnergy

/-! # Actual completed killed-form Markov contractions and finite-energy domain

The proved actual kernel finite-time inequality and derived whole energy-domain
characterization yield genuine normal-contraction closure of the SAME completed
killed form. Its pointwise contraction has an actual lifted energy vector.
No stability of the unbounded generator domain, canonical part-form association
or capacity boundary condition is assumed.
-/

@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal NNReal Classical InnerProductSpace
noncomputable section
namespace BCCK.SourceBallKilledMarkovForm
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

/-- The literal actual complete-energy image, exactly characterized by finite-time energy bounds. -/
theorem mem_range_iff_bounded (f : S) :
    f ∈ Set.range j ↔ ∃ M : ℝ, ∀ t : ℝ, 0 < t → Et t f ≤ M :=
  SemigroupClosedEnergy.mem_range_iff_bounded T ct con sym add zero f

/-- Exact supremum identity for the SAME original killed completed energy. -/
theorem energy_eq_sup (u : F) :
    E u u = sSup (Set.range (fun t : {t : ℝ // 0 < t} ↦ Et t (j u))) :=
  SemigroupClosedEnergy.energy_eq_sup T ct con sym add zero u

/-- Actual normal-contraction closure and energy contraction of the completed killed form. -/
theorem normal_contraction (φ : ℝ → ℝ) (hφ : LipschitzWith 1 φ) (hφ0 : φ 0 = 0)
    (u : F) : ∃ v : F, j v = N φ hφ hφ0 (j u) ∧ E v v ≤ E u u := by
  apply SemigroupClosedEnergy.transfer_contraction T ct con sym add zero u (N φ hφ hφ0 (j u))
  intro t ht
  have he := SourceBallKilledNormalContraction.state_energy_le
    μ p P ℱ B hadapt hsmp hc r dw c C
    hdw hcv hCv hlaw hlower hupper hp hsym z R
    t.toNNReal (Real.toNNReal_pos.mpr ht) φ hφ hφ0 (j u)
  apply div_le_div_of_nonneg_right he ht.le

def liftNormal (φ : ℝ → ℝ) (hφ : LipschitzWith 1 φ) (hφ0 : φ 0 = 0) (u : F) : F :=
  Classical.choose (normal_contraction μ p P ℱ B hadapt hsmp hc r dw c C
    hdw hcv hCv hlaw hlower hupper hp hsym z R φ hφ hφ0 u)

local notation "NF" => liftNormal μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R

theorem inclusion_liftNormal (φ : ℝ → ℝ) (hφ : LipschitzWith 1 φ) (hφ0 : φ 0 = 0) (u : F) :
    j (NF φ hφ hφ0 u) = N φ hφ hφ0 (j u) :=
  (Classical.choose_spec (normal_contraction
    μ p P ℱ B hadapt hsmp hc r dw c C
    hdw hcv hCv hlaw hlower hupper hp hsym z R φ hφ hφ0 u)).1

theorem energy_liftNormal_le (φ : ℝ → ℝ) (hφ : LipschitzWith 1 φ) (hφ0 : φ 0 = 0) (u : F) :
    E (NF φ hφ hφ0 u) (NF φ hφ hφ0 u) ≤ E u u :=
  (Classical.choose_spec (normal_contraction
    μ p P ℱ B hadapt hsmp hc r dw c C
    hdw hcv hCv hlaw hlower hupper hp hsym z R φ hφ hφ0 u)).2
end BCCK.SourceBallKilledMarkovForm

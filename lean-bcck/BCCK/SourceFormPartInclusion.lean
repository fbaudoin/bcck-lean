module
public import BCCK.SourceFormCompactCore
public import BCCK.SourceCompactCoreCompletion
/-! # One-sided original named-form part closure lies in actual killed energy

The original form is given through its genuine complete shifted Hilbert space,
inclusion and weak association with the SAME original generator. Its actual
continuous compact interior core is characterized by `SourceFormCompactCore`.
Every vector in its form-norm closure has an actual killed finite-energy vector
with exactly the same original L² value and exactly the same unshifted energy.

This composes honest form association with the original Hunt collar energy
transfer. It does not assume or assert the reverse inclusion, quasi-continuous
boundary vanishing, a capacity characterization or a canonical part-form theorem.
-/

@[expose] public section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter UniformSpace
open scoped Topology NNReal ENNReal InnerProductSpace
noncomputable section
namespace BCCK.SourceFormPartInclusion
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

local notation "hn" => SourceBallKilledSemigroup.nonneg p r dw c C hcv hlower
local notation "mass" => InteriorEnergyTransfer.row_mass_positive μ p P B hlaw
local notation "hu" => SubGaussianKernelBounds.uniform_upper p r dw c C hcv.le hCv.le hupper
local notation "F" => OriginalHeatEnergy.Space μ p hp hn mass hsym r C hu s
local notation "j" => OriginalHeatEnergy.inclusion μ p hp hn mass hsym r C hu s
local notation "E" => OriginalHeatEnergy.energy μ p hp hn mass hsym r C hu s
local notation "T" => SourceBallKilledState.evolution μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym
local notation "ct" => SourceBallKilledState.continuous_orbit μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym
local notation "kc" => SourceBallKilledState.norm_apply_le μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym
local notation "ks" => SourceBallKilledState.inner_evolution μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym
local notation "ka" => SourceBallKilledState.evolution_comp μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym
local notation "kz" => SourceBallKilledState.evolution_zero μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym
local notation "KF" => fun z R ↦ SemigroupClosedEnergy.Space (T z R) (ct z R) (kc z R)
  (ks z R) (ka z R) (kz z R)
local notation "kj" => fun z R ↦ SemigroupClosedEnergy.inclusion (T z R) (ct z R) (kc z R)
  (ks z R) (ka z R) (kz z R)
local notation "KE" => fun z R ↦ SemigroupClosedEnergy.energy (T z R) (ct z R) (kc z R)
  (ks z R) (ka z R) (kz z R)


variable (dh CV : ℝ)
  (hvol : ∀ x : X, ∀ a > 0, μ (Metric.ball x a) ≤ ENNReal.ofReal (CV*a^dh))
  (z : X) (R : ℝ)
local notation "D" => OriginalCompactCore.core μ p hp hn mass hsym r C hu s z R
local notation "J" => ContinuousLinearMap.comp
  (Submodule.subtypeL (ClosedSubmodule.toSubmodule (SourceBallKilledState.space μ z R))) (kj z R)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (ι : V →L[ℝ] Lp ℝ 2 μ) (hι : Function.Injective ι)
  (hassoc : ∀ f a : Lp ℝ 2 μ, (f,a) ∈ s.generator.graph ↔
    ClosedFormAssociation.WeakGraph ι f a)
local notation "Lform" => SourceClosedFormAssociation.identification
  μ p hp hn mass hsym r C hu s ι hassoc
local notation "Dform" => SourceFormCompactCore.core
  μ p hp hn mass hsym r C hu s ι hassoc z R

include hvol hι in
/-- Honest original compact-interior form closure has the same-vector, same-energy killed lift. -/
theorem closure_inclusion (v : V) (hmem : v ∈ (Dform).topologicalClosure) :
    ∃ w : KF z R, J w = ι v ∧ KE z R w w = ClosedFormAssociation.energy ι v v := by
  obtain ⟨u,huf⟩ := SourceClosedFormAssociation.surjective_identification
    μ p hp hn mass hsym r C hu s ι hι hassoc v
  have hcl : u ∈ (D).topologicalClosure :=
    (SourceFormCompactCore.closure_iff μ p hp hn mass hsym r C hu s ι hassoc z R u).mp
      (huf.symm ▸ hmem)
  obtain ⟨w,hw,he⟩ := SourceCompactCoreCompletion.closure_inclusion
    μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp hsym
    s dh CV hvol z R u hcl
  refine ⟨w,?_,?_⟩
  · rw [hw,← SourceClosedFormAssociation.identification_ambient
      μ p hp hn mass hsym r C hu s ι hassoc u,huf]
  · rw [he,← SourceClosedFormAssociation.identification_energy
      μ p hp hn mass hsym r C hu s ι hassoc u u,huf]
end BCCK.SourceFormPartInclusion

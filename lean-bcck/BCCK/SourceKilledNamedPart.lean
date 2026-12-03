module
public import BCCK.SourceNamedCoreCompletion
public import BCCK.SourceKilledCoreSurjectivity

/-! # Actual named original part form and SAME killed energy are equivalent

Honest original weak association transfers both genuine regularity halves.
The derived onto core completions give an actual linear isometry equivalence
from the original compact-interior part, preserving its exact original L²
representatives and FULL unshifted bilinear form. No part-domain criterion,
part association or quasi-everywhere boundary conclusion is assumed.
-/
@[expose] public section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter UniformSpace
open scoped Topology NNReal ENNReal InnerProductSpace
noncomputable section
namespace BCCK.SourceKilledNamedPart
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


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (ι : V →L[ℝ] Lp ℝ 2 μ) (hj : Function.Injective ι)
  (hassoc : ∀ f a : Lp ℝ 2 μ, (f,a) ∈ s.generator.graph ↔
    ClosedFormAssociation.WeakGraph ι f a)
  [ProperSpace X]
  (hD : Dense {a : V | ∃ f : X → ℝ, Continuous f ∧ (ι a : X → ℝ) =ᵐ[μ] f})
  (hUniform : ∀ ψ : X → ℝ, Continuous ψ → HasCompactSupport ψ → ∀ ε : ℝ, 0 < ε →
    ∃ (w : V) (f : X → ℝ), Continuous f ∧ HasCompactSupport f ∧
      (ι w : X → ℝ) =ᵐ[μ] f ∧ ∀ x, |f x-ψ x| ≤ ε)
  (dh CV : ℝ)
  (hvol : ∀ x : X, ∀ a > 0, μ (Metric.ball x a) ≤ ENNReal.ofReal (CV*a^dh))
  (z : X) (R : ℝ)
local notation "Part" => SourceNamedCoreCompletion.part μ p P B r dw c C hcv hCv
  hlaw hlower hupper hp hsym s ι hassoc z R
local notation "G" => SourceNamedCoreCompletion.equivalence μ p P B r dw c C hcv hCv
  hlaw hlower hupper hp hsym s ι hj hassoc z R
local notation "CL" => SourceCompactCoreCompletion.completedEmbedding μ p P ℱ B hadapt hsmp hc
  r dw c C hdw hcv hCv hlaw hlower hupper hp hsym s dh CV hvol z R
local notation "D" => OriginalCompactCore.core μ p hp hn mass hsym r C hu s z R
local notation "O" => LinearIsometry.fromCompletion (Submodule.subtypeₗᵢ D)

/-- The actual given-form compact-interior part maps isometrically ONTO killed energy. -/
def equivalence : Part ≃ₗᵢ[ℝ] KF z R :=
  let hreg := SourceNamedCoreCompletion.transferred_regularity μ p P B r dw c C hcv hCv
    hlaw hlower hupper hp hsym s ι hj hassoc hD hUniform
  (G).symm.trans (LinearIsometryEquiv.ofSurjective CL
    (SourceKilledCoreSurjectivity.completedEmbedding_surjective μ p P ℱ B hadapt hsmp hc
      r dw c C hdw hcv hCv hlaw hlower hupper hp hsym s hreg.1 hreg.2 dh CV hvol z R))
local notation "e" => equivalence μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
  hlaw hlower hupper hp hsym s ι hj hassoc hD hUniform dh CV hvol z R

/-- The true named-part equivalence retains the SAME original spatial L² class. -/
theorem ambient (u : Part) : ι (u : V) = (kj z R (e u) : Lp ℝ 2 μ) := by
  let t := (G).symm u
  have ht : G t = u := (G).apply_symm_apply u
  have hv := congrArg (fun v : Part ↦ ι (v : V)) ht
  have hg := SourceNamedCoreCompletion.equivalence_ambient μ p P B r dw c C hcv hCv
    hlaw hlower hupper hp hsym s ι hj hassoc z R t
  have hk := SourceCompactCoreCompletion.completed_ambient μ p P ℱ B hadapt hsmp hc
    r dw c C hdw hcv hCv hlaw hlower hupper hp hsym s dh CV hvol z R t
  change ι (u : V) = (kj z R (CL t) : Lp ℝ 2 μ)
  exact hv.symm.trans (hg.trans hk.symm)

/-- The FULL original unshifted bilinear form equals the actual killed energy. -/
theorem energy (u v : Part) :
    ClosedFormAssociation.energy ι (u : V) (v : V) = KE z R (e u) (e v) := by
  change inner ℝ u v-inner ℝ (ι (u : V)) (ι (v : V)) =
    inner ℝ (e u) (e v)-inner ℝ (kj z R (e u) : Lp ℝ 2 μ) (kj z R (e v) : Lp ℝ 2 μ)
  rw [(e).inner_map_map,← ambient μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp hsym s ι hj hassoc hD hUniform dh CV hvol z R u,
    ← ambient μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp hsym s ι hj hassoc hD hUniform dh CV hvol z R v]
end BCCK.SourceKilledNamedPart

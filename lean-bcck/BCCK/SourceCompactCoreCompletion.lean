module
public import BCCK.InteriorCoreEmbedding
public import BCCK.OriginalCompactCore
/-! # Actual original compact-core energy closure lies in genuine killed energy

The compact-continuous original core is CONSTRUCTED, not supplied. Its actual
source transfer yields an isometry into killed energy; its completion keeps
exact original L² values and unshifted energies. The original completion image
is proved to be precisely its energy-topological closure, giving a genuine
one-sided inclusion and derived supported-state conclusion. No μ-AE support
criterion, reverse capacity density or canonical regular-part identification
is assumed or asserted.
-/

@[expose] public section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter UniformSpace
open scoped Topology NNReal ENNReal InnerProductSpace
noncomputable section
namespace BCCK.SourceCompactCoreCompletion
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

/-- The actual constructed compact interior core embeds isometrically in killed energy. -/
def embedding : D →ₗᵢ[ℝ] KF z R :=
  InteriorCoreEmbedding.embedding μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
    hlaw hlower hupper hp hsym s dh CV hvol z R D (fun u ↦ u.property)
local notation "L" => embedding μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
  hlaw hlower hupper hp hsym s dh CV hvol z R

/-- The whole original compact-core energy completion maps isometrically to killed energy. -/
def completedEmbedding : Completion D →ₗᵢ[ℝ] KF z R := (L).fromCompletion
local notation "CL" => completedEmbedding μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
  hlaw hlower hupper hp hsym s dh CV hvol z R

/-- The two true energy-completion maps retain exactly the same original spatial L² class. -/
theorem completed_ambient (u : Completion D) :
    J (CL u) = j ((Submodule.subtypeₗᵢ D).fromCompletion u) :=
  InteriorCoreEmbedding.completed_ambient μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
    hlaw hlower hupper hp hsym s dh CV hvol z R D (fun u ↦ u.property) u

/-- The exact unshifted original and killed energies agree on this entire completion. -/
theorem completed_energy (u : Completion D) :
    KE z R (CL u) (CL u) = E ((Submodule.subtypeₗᵢ D).fromCompletion u)
      ((Submodule.subtypeₗᵢ D).fromCompletion u) :=
  InteriorCoreEmbedding.completed_energy μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
    hlaw hlower hupper hp hsym s dh CV hvol z R D (fun u ↦ u.property) u

/-- The actual original completion image is precisely the genuine energy-core closure. -/
theorem original_completion_range :
    Set.range (LinearIsometry.fromCompletion (Submodule.subtypeₗᵢ D)) = closure (D : Set F) := by
  let O : Completion D →ₗᵢ[ℝ] F := LinearIsometry.fromCompletion (Submodule.subtypeₗᵢ D)
  apply Set.Subset.antisymm
  · rintro _ ⟨w,rfl⟩
    change O w ∈ closure (D : Set F)
    refine Completion.induction_on w (isClosed_closure.preimage O.continuous) ?_
    intro v
    have he : O (v : Completion D) = (v : F) :=
      LinearIsometry.fromCompletion_apply_coe (Submodule.subtypeₗᵢ D) v
    rw [he]
    exact subset_closure v.property
  · have hs : IsClosed (Set.range O) := O.isometry.antilipschitzWith.isClosed_range
      O.isometry.uniformContinuous
    apply closure_minimal _ hs
    intro v hv
    exact ⟨((⟨v,hv⟩ : D) : Completion D),
      LinearIsometry.fromCompletion_apply_coe (Submodule.subtypeₗᵢ D) ⟨v,hv⟩⟩

include hvol in
/-- Actual original energy-core closure gives genuine killed-domain membership and exact energy. -/
theorem closure_inclusion (u : F) (hmem : u ∈ (D).topologicalClosure) :
    ∃ v : KF z R, J v = j u ∧ KE z R v v = E u u := by
  let O : Completion D →ₗᵢ[ℝ] F := LinearIsometry.fromCompletion (Submodule.subtypeₗᵢ D)
  have hs : IsClosed (Set.range O) := O.isometry.antilipschitzWith.isClosed_range
    O.isometry.uniformContinuous
  have hDsub : (D : Set F) ⊆ Set.range O := by
    intro v hv
    refine ⟨((⟨v,hv⟩ : D) : Completion D),?_⟩
    exact LinearIsometry.fromCompletion_apply_coe (Submodule.subtypeₗᵢ D) ⟨v,hv⟩
  have hsub : closure (D : Set F) ⊆ Set.range O := closure_minimal hDsub hs
  change u ∈ closure (D : Set F) at hmem
  obtain ⟨w,hw⟩ := hsub hmem
  refine ⟨CL w,?_,?_⟩
  · rw [completed_ambient]
    exact congrArg j hw
  · rw [completed_energy]
    change E (O w) (O w) = E u u
    rw [hw]

include hadapt hsmp hc hdw hvol in
/-- Support is a consequence of this true energy-core inclusion, never a domain premise. -/
theorem closure_supported (u : F) (hmem : u ∈ (D).topologicalClosure) :
    j u ∈ SourceBallKilledState.space μ z R := by
  obtain ⟨v,hv,_⟩ := closure_inclusion μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
    hlaw hlower hupper hp hsym s dh CV hvol z R u hmem
  rw [← hv]
  exact (kj z R v).property
end BCCK.SourceCompactCoreCompletion

module
public import BCCK.SourceKilledCoreResolvent
public import BCCK.SourceCompactCoreCompletion

/-! # Actual original interior-core completion is onto genuine killed energy

The true killed resolvent core is contained in the original core completion
by the proved inner-law limits. Its energy density and the closed isometric
image then give onto equality, with the same original ambient representatives.
Properness, genuine regularity and actual upper volume remain explicit.
-/

@[expose] public section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter UniformSpace
open scoped Topology NNReal ENNReal InnerProductSpace
noncomputable section
namespace BCCK.SourceKilledCoreSurjectivity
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

variable [ProperSpace X]

/-- The actual original interior-core completion exhausts genuine killed energy. -/
theorem completedEmbedding_surjective
    (hD : Dense {a : F | ∃ f : X → ℝ, Continuous f ∧ (j a : X → ℝ) =ᵐ[μ] f})
    (hUniform : ∀ ψ : X → ℝ, Continuous ψ → HasCompactSupport ψ → ∀ ε : ℝ, 0 < ε →
      ∃ (w : F) (f : X → ℝ), Continuous f ∧ HasCompactSupport f ∧
        (j w : X → ℝ) =ᵐ[μ] f ∧ ∀ x, |f x-ψ x| ≤ ε)
    (dh CV : ℝ)
    (hvol : ∀ x : X, ∀ a > 0, μ (Metric.ball x a) ≤ ENNReal.ofReal (CV*a^dh))
    (z : X) (R : ℝ) :
    Function.Surjective (SourceCompactCoreCompletion.completedEmbedding μ p P ℱ B hadapt hsmp hc
      r dw c C hdw hcv hCv hlaw hlower hupper hp hsym s dh CV hvol z R) := by
  let D := OriginalCompactCore.core μ p hp hn mass hsym r C hu s z R
  let L : Completion D →ₗᵢ[ℝ] KF z R := SourceCompactCoreCompletion.completedEmbedding
    μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp hsym s
      dh CV hvol z R
  let O : Completion D →ₗᵢ[ℝ] F := (Submodule.subtypeₗᵢ D).fromCompletion
  let R₀ := SymmetricSemigroupResolvent.operator (T z R) (ct z R) (kc z R)
  let hI := SymmetricSemigroupResolvent.injective_operator (T z R) (ct z R) (kc z R)
    (ks z R) (ka z R) (kz z R)
  let hS := SymmetricSemigroupResolvent.inner_operator (T z R) (ct z R) (kc z R) (ks z R)
  let hN := SemigroupClosedEnergy.coreSign (T z R) (ct z R) (kc z R) (ks z R) (ka z R) (kz z R)
  intro w
  change w ∈ Set.range L
  refine Completion.induction_on w
    (L.isometry.antilipschitzWith.isClosed_range L.isometry.uniformContinuous) ?_
  intro a
  obtain ⟨f,hf⟩ := (ResolventEnergySpace.toDomain R₀ hI hS hN a).property
  obtain ⟨u,huf,hmem,_⟩ := SourceKilledCoreResolvent.exists_core_resolvent μ p P ℱ B hadapt hsmp hc
    r dw c C hdw hcv hCv hlaw hlower hupper hp hsym s hD hUniform z R (f : Lp ℝ 2 μ)
  have hOU : u ∈ Set.range O := by
    rw [show Set.range O = closure (D : Set F) from
      SourceCompactCoreCompletion.original_completion_range μ p P B r dw c C hcv hCv
        hlaw hlower hupper hp hsym s z R]
    exact hmem
  obtain ⟨v,hv⟩ := hOU
  refine ⟨v,?_⟩
  apply ResolventEnergySpace.injective_completedInclusion R₀ hI hS hN
  apply Subtype.ext
  change (kj z R (L v) : Lp ℝ 2 μ) = (kj z R (a : KF z R) : Lp ℝ 2 μ)
  rw [show (kj z R (L v) : Lp ℝ 2 μ) = j (O v) from
    SourceCompactCoreCompletion.completed_ambient μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp hsym s dh CV hvol z R v,hv,huf]
  have hca := ResolventEnergySpace.completedInclusion_coe R₀ hI hS hN a
  have hca' : (kj z R (a : KF z R) : Lp ℝ 2 μ) = (R₀ f : Lp ℝ 2 μ) := by
    exact congrArg (fun v : SourceBallKilledState.space μ z R ↦ (v : Lp ℝ 2 μ))
      (hca.trans hf.symm)
  rw [hca']
  exact SourceInnerKilledResolvent.ambient_on_state μ p P ℱ B hadapt hsmp hc r dw c C
    hdw hcv hCv hlaw hlower hupper hp hsym z R f

end BCCK.SourceKilledCoreSurjectivity

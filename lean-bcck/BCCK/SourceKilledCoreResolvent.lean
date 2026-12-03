module
public import BCCK.SourceKilledResolventVector
public import BCCK.SourceInnerEnergyCore
public import BCCK.HilbertImageBallClosure

/-! # Every true original killed resolvent lies in the original interior-core closure

Actual inner killed resolvent energy vectors have uniform original-energy
lifts in the outer compact-interior core. Their SAME ambient resolvents
converge strongly; honest bounded-image closure supplies an actual outer lift.
No target core-membership or globally dense interior support is assumed.
-/

@[expose] public section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter UniformSpace
open scoped Topology NNReal ENNReal InnerProductSpace
noncomputable section
namespace BCCK.SourceKilledCoreResolvent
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

theorem exists_core_resolvent
    (hD : Dense {a : F | ∃ f : X → ℝ, Continuous f ∧ (j a : X → ℝ) =ᵐ[μ] f})
    (hUniform : ∀ ψ : X → ℝ, Continuous ψ → HasCompactSupport ψ → ∀ ε : ℝ, 0 < ε →
      ∃ (w : F) (f : X → ℝ), Continuous f ∧ HasCompactSupport f ∧
        (j w : X → ℝ) =ᵐ[μ] f ∧ ∀ x, |f x-ψ x| ≤ ε)
    (z : X) (R : ℝ) (f : Lp ℝ 2 μ) :
    ∃ u : F, j u = SourceInnerKilledResolvent.ambient μ p P ℱ B hadapt hsmp hc r dw c C
        hdw hcv hCv hlaw hlower hupper hp hsym z R f ∧
      u ∈ (OriginalCompactCore.core μ p hp hn mass hsym r C hu s z R).topologicalClosure ∧
      ‖u‖ ≤ 2*‖f‖ := by
  let AR := fun R ↦ SourceInnerKilledResolvent.ambient μ p P ℱ B hadapt hsmp hc r dw c C
    hdw hcv hCv hlaw hlower hupper hp hsym z R
  let D := (OriginalCompactCore.core μ p hp hn mass hsym r C hu s z R).topologicalClosure
  have hex (n : ℕ) : ∃ u : F, j u = AR (InnerBallExhaustion.radius R n) f ∧
      u ∈ D ∧ ‖u‖ ≤ 2*‖f‖ := by
    let ρ := InnerBallExhaustion.radius R n
    let w := SourceKilledResolventVector.vector μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp hsym z ρ f
    obtain ⟨u,huf,hm,hb⟩ := SourceInnerEnergyCore.exists_original_core μ p P ℱ B hadapt hsmp hc
      r dw c C hdw hcv hCv hlaw hlower hupper hp hsym s hD hUniform z ρ R
      (InnerBallExhaustion.radius_lt R n) w
    refine ⟨u,?_,hm,hb.trans ?_⟩
    · rw [huf]
      exact SourceKilledResolventVector.ambient_vector μ p P ℱ B hadapt hsmp hc r dw c C
        hdw hcv hCv hlaw hlower hupper hp hsym z ρ f
    · exact mul_le_mul_of_nonneg_left
        (SourceKilledResolventVector.norm_vector_le μ p P ℱ B hadapt hsmp hc r dw c C
          hdw hcv hCv hlaw hlower hupper hp hsym z ρ f) (by norm_num)
  choose u huf hm hb using hex
  let C₀ : ClosedSubmodule ℝ F :=
    { toSubmodule := D, isClosed' := Submodule.isClosed_topologicalClosure _ }
  let J : C₀ →L[ℝ] Lp ℝ 2 μ := (j).comp C₀.toSubmodule.subtypeL
  let un : ℕ → C₀ := fun n ↦ ⟨u n,hm n⟩
  have hl : Tendsto (fun n ↦ J (un n)) atTop (𝓝 (AR R f)) := by
    change Tendsto (fun n ↦ j (u n)) atTop (𝓝 (AR R f))
    simp_rw [huf]
    exact SourceInnerKilledResolvent.tendsto μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp hsym z R f
  obtain ⟨v,hv,hvb⟩ := HilbertImageBallClosure.exists_image_of_tendsto J (2*‖f‖)
    (mul_nonneg (by norm_num) (norm_nonneg _)) un hb hl
  exact ⟨v,hv,v.property,hvb⟩

end BCCK.SourceKilledCoreResolvent

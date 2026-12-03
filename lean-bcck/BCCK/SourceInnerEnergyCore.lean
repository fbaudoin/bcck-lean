module
public import BCCK.SourceKilledOriginalEnergy
public import BCCK.OriginalFormCompactLocalization

/-! # Inner killed energy lifts into the original outer compact-interior core

Original heat domination supplies an actual full-energy preimage. Its true
inner-ball support, proper closed-ball compactness and both genuine regularity
halves yield outer compact-core membership, with a uniform norm bound.
No outer-ball support-only domain or reverse part equality is assumed.
-/
@[expose] public section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter UniformSpace
open scoped Topology NNReal ENNReal InnerProductSpace
noncomputable section
namespace BCCK.SourceInnerEnergyCore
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

/-- Every actual inner killed-energy vector has a uniformly bounded outer core-closure lift. -/
theorem exists_original_core
    (hD : Dense {a : F | ∃ f : X → ℝ, Continuous f ∧ (j a : X → ℝ) =ᵐ[μ] f})
    (hUniform : ∀ ψ : X → ℝ, Continuous ψ → HasCompactSupport ψ → ∀ ε : ℝ, 0 < ε →
      ∃ (w : F) (f : X → ℝ), Continuous f ∧ HasCompactSupport f ∧
        (j w : X → ℝ) =ᵐ[μ] f ∧ ∀ x, |f x-ψ x| ≤ ε)
    (z : X) (ρ R : ℝ) (hρ : ρ < R) (w : KF z ρ) :
    ∃ u : F, j u = (kj z ρ w : Lp ℝ 2 μ) ∧
      u ∈ (OriginalCompactCore.core μ p hp hn mass hsym r C hu s z R).topologicalClosure ∧
      ‖u‖ ≤ 2*‖w‖ := by
  obtain ⟨u,huf,he⟩ := SourceKilledOriginalEnergy.exists_original μ p P ℱ B hadapt hsmp hc
    r dw c C hdw hcv hCv hlaw hlower hupper hp hsym s z ρ w
  have hfix : L2SetProjection.operator μ (Metric.ball z ρ) measurableSet_ball
      (kj z ρ w : Lp ℝ 2 μ) = (kj z ρ w : Lp ℝ 2 μ) :=
    SupportedHilbertState.fixed _ (SourceBallKilledState.projection_idempotent μ z ρ) (kj z ρ w)
  have ha := L2SetProjection.operator_ae μ (Metric.ball z ρ) measurableSet_ball
    (kj z ρ w : Lp ℝ 2 μ)
  rw [hfix] at ha
  have hsupp : ∀ᵐ x ∂μ, x ∉ Metric.closedBall z ρ → j u x = 0 := by
    rw [huf]
    filter_upwards [ha] with x hx hout
    have hnb : x ∉ Metric.ball z ρ := fun h ↦ hout (Metric.ball_subset_closedBall h)
    exact hx.trans (indicator_of_notMem hnb _)
  have hKU : Metric.closedBall z ρ ⊆ Metric.ball z R := by
    intro x hx
    exact (Metric.mem_closedBall.mp hx).trans_lt hρ
  have hm := OriginalFormCompactLocalization.mem_closure μ p hp hn mass hsym r C hu s
    hD hUniform z R (Metric.closedBall z ρ) (isCompact_closedBall z ρ) hKU u hsupp
  have hnO := OriginalHeatEnergy.norm_sq μ p hp hn mass hsym r C hu s u
  have hnK := SemigroupClosedEnergy.norm_sq (T z ρ) (ct z ρ) (kc z ρ) (ks z ρ)
    (ka z ρ) (kz z ρ) w
  have hnorm : ‖u‖ ≤ 2*‖w‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).mp
    rw [huf] at hnO
    change ‖u‖^2 = ‖kj z ρ w‖^2 + E u u at hnO
    nlinarith [sq_nonneg ‖kj z ρ w‖,sq_nonneg ‖w‖]
  exact ⟨u,huf,hm,hnorm⟩
end BCCK.SourceInnerEnergyCore

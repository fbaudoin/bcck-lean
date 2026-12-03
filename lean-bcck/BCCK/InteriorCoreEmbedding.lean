module
public import BCCK.InteriorEnergyTransfer
public import BCCK.OriginalHeatEnergy
public import BCCK.HilbertCoreLift
/-! # Genuine original interior-core energy closure embeds into actual killed energy

For a real linear original heat-energy core whose members have continuous
compact interior representatives, the PROVED source compact transfer supplies
all actual equal-ambient/equal-norm lifts. Injectivity derives the isometry;
its genuine completion extension retains original L² values and exact energies.
No supplied target norm/energy agreement, capacity conclusion, or identification
of the source's separately named regular Dirichlet form is assumed.
-/

@[expose] public section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter UniformSpace
open scoped Topology NNReal ENNReal InnerProductSpace
noncomputable section
namespace BCCK.InteriorCoreEmbedding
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
  (z : X) (R : ℝ) (D : Submodule ℝ (OriginalHeatEnergy.Space μ p hp
    (SourceBallKilledSemigroup.nonneg p r dw c C hcv hlower)
    (InteriorEnergyTransfer.row_mass_positive μ p P B hlaw) hsym r C
    (SubGaussianKernelBounds.uniform_upper p r dw c C hcv.le hCv.le hupper) s))
  (hD : ∀ u : D, ∃ A : Set X, IsCompact A ∧ A ⊆ Metric.ball z R ∧
    ∃ f : X → ℝ, Continuous f ∧ ∃ hf : MemLp f 2 μ,
      (∀ v, v ∉ A → f v = 0) ∧ OriginalHeatEnergy.inclusion μ p hp
        (SourceBallKilledSemigroup.nonneg p r dw c C hcv hlower)
        (InteriorEnergyTransfer.row_mass_positive μ p P B hlaw) hsym r C
        (SubGaussianKernelBounds.uniform_upper p r dw c C hcv.le hCv.le hupper) s u.val = hf.toLp f)
local notation "J" => ContinuousLinearMap.comp
  (Submodule.subtypeL (ClosedSubmodule.toSubmodule (SourceBallKilledState.space μ z R))) (kj z R)
local notation "i" => ContinuousLinearMap.comp j (Submodule.subtypeL D)

/-- The actual killed-energy inclusion remains injective in original ambient L². -/
theorem ambient_injective : Function.Injective J := by
  intro u v huv
  apply SourceBallKilledForm.injective_inclusion μ p P ℱ B hadapt hsmp hc
    r dw c C hdw hcv hCv hlaw hlower hupper hp hsym z R
  exact Subtype.ext huv

include hD hvol in
/-- Actual source compact energy transfer derives every equal-norm ambient lift. -/
theorem exists_norm_lift (u : D) : ∃ v : KF z R, J v = i u ∧ ‖v‖ = ‖u‖ := by
  obtain ⟨A,hAc,hAb,f,hcont,hf,hz,hrep⟩ := hD u
  obtain ⟨v,hv,he⟩ := InteriorEnergyTransfer.compact_exists_killed_ahlfors
    μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp hsym s
    dh CV hvol z R A hAc hAb f hf hz (u : F) hrep
  have hamb : J v = i u := by
    change ((kj z R v : SourceBallKilledState.space μ z R) : Lp ℝ 2 μ) = j (u : F)
    rw [hv,hrep]
  change SemigroupClosedEnergy.energy (T z R) (ct z R) (kc z R) (ks z R)
    (ka z R) (kz z R) v v = E (u : F) (u : F) at he
  have hnormEq : ‖v‖^2 = ‖u‖^2 := by
    change ‖v‖^2 = ‖(u : F)‖^2
    rw [SemigroupClosedEnergy.norm_sq (T z R) (ct z R) (kc z R) (ks z R) (ka z R) (kz z R),
      OriginalHeatEnergy.norm_sq μ p hp hn mass hsym r C hu s,he]
    have hnorm : ‖kj z R v‖ = ‖j (u : F)‖ := by
      change ‖J v‖ = ‖i u‖
      rw [hamb]
    rw [hnorm]
  exact ⟨v,hamb,(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnormEq⟩

/-- The real linear isometry is derived from the actual original source transfer. -/
def embedding : D →ₗᵢ[ℝ] KF z R :=
  HilbertCoreLift.embedding i J
    (ambient_injective μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp hsym z R)
    (exists_norm_lift μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp hsym s dh CV hvol z R D hD)

local notation "L" => embedding μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
  hlaw hlower hupper hp hsym s dh CV hvol z R D hD

/-- The actual core isometry retains the original ambient L² value. -/
theorem embedding_ambient (u : D) : J (L u) = i u :=
  HilbertCoreLift.lift_ambient _ _ _ u

/-- The genuine original energy-core completion maps isometrically into killed energy. -/
def completedEmbedding : Completion D →ₗᵢ[ℝ] KF z R := (L).fromCompletion
local notation "CL" => completedEmbedding μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
  hlaw hlower hupper hp hsym s dh CV hvol z R D hD

/-- The same energy-core completion maps isometrically into original full energy. -/
def originalCompletion : Completion D →ₗᵢ[ℝ] F := D.subtypeₗᵢ.fromCompletion


/-- Both actual completion maps represent exactly the same original L² vector. -/
theorem completed_ambient (u : Completion D) : J (CL u) = j (D.subtypeₗᵢ.fromCompletion u) := by
  refine Completion.induction_on u (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro v
  rw [completedEmbedding,LinearIsometry.fromCompletion_apply_coe,
    LinearIsometry.fromCompletion_apply_coe]
  exact embedding_ambient μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
    hlaw hlower hupper hp hsym s dh CV hvol z R D hD v

/-- Actual energy, not only shifted norm, is preserved on the entire core completion. -/
theorem completed_energy (u : Completion D) :
    KE z R (CL u) (CL u) = E (D.subtypeₗᵢ.fromCompletion u) (D.subtypeₗᵢ.fromCompletion u) := by
  have hv := SemigroupClosedEnergy.norm_sq (T z R) (ct z R) (kc z R) (ks z R) (ka z R)
    (kz z R) (CL u)
  have hfullSpec := OriginalHeatEnergy.norm_sq μ p hp hn mass hsym r C hu s
    (D.subtypeₗᵢ.fromCompletion u)
  have hnormEq : ‖CL u‖ = ‖D.subtypeₗᵢ.fromCompletion u‖ := by
    rw [LinearIsometry.norm_map,LinearIsometry.norm_map]
  have ha : ‖kj z R (CL u)‖ = ‖j (D.subtypeₗᵢ.fromCompletion u)‖ := by
    change ‖J (CL u)‖ = _
    rw [completed_ambient]
  rw [hnormEq,ha] at hv
  linarith
end BCCK.InteriorCoreEmbedding

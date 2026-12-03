module
public import BCCK.HeatRowKernel
public import BCCK.SourceClosedFormAssociation
public import BCCK.SourceCompactCoreCompletion
/-! # Every actual killed-energy vector belongs to original full energy

The genuine original heat transition dominates the SAME killed transition.
The derived signed finite-time comparison controls full energy by twice killed
energy on the actual supported Hilbert state. The actual finite-energy domain
characterization then constructs an original complete-energy preimage of EVERY
killed-energy vector. Honest weak association further gives membership in the
original named form. No capacity or reverse compact-core closure is assumed.
-/

@[expose] public section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter UniformSpace
open scoped Topology NNReal ENNReal InnerProductSpace
noncomputable section
namespace BCCK.SourceKilledOriginalEnergy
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


variable (z : X) (R : ℝ)
local notation "κ" => SourceBallKilledSemigroup.kernel
  μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp z R
local notation "A" => SourceBallKilledL2.operator
  μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp hsym z R
local notation "S" => SourceBallKilledState.space μ z R
local notation "oc" => OriginalHeatContraction.norm_apply_le μ p hp hn mass hsym r C hu s
local notation "os" => OriginalHeatContraction.inner_operator μ p hp hn mass hsym r C hu s

/-- Actual original heat minus killed transition yields the signed quadratic comparison. -/
theorem quadratic_le (t : ℝ≥0) (ht : 0 < t) (f : Lp ℝ 2 μ) :
    inner ℝ f f - inner ℝ f (s.operator t f) ≤
      2 * (inner ℝ f f - inner ℝ f (A t ht f)) := by
  rw [OriginalHeatContraction.operator_eq_heat μ p hp hn mass hsym r C hu s t ht]
  exact HeatRowKernel.signed_operator_energy_le μ (p t)
    (OriginalHeatContraction.measurable_slice p hp t ht) (hn t ht) (mass t ht)
    (hsym t ht) (C*(t:ℝ)^(-r)) (hu t ht) (κ t)
    (SourceBallKilledSemigroup.domination μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp z R t ht)
    (SourceBallKilledSemigroup.mass_le_one μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp z R t) f

/-- Full finite-time energy is at most twice killed finite-time energy on the SAME state. -/
theorem finiteEnergy_le (t : ℝ) (ht : 0 < t) (f : S) :
    SemigroupEnergyEstimates.finiteEnergy s.operator t (f : Lp ℝ 2 μ) ≤
      2 * SemigroupEnergyEstimates.finiteEnergy (T z R) t f := by
  unfold SemigroupEnergyEstimates.finiteEnergy
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ ht.le
  change inner ℝ (f : Lp ℝ 2 μ) f - inner ℝ (f : Lp ℝ 2 μ)
      (s.operator t.toNNReal f) ≤
    2 * (inner ℝ (f : Lp ℝ 2 μ) f - inner ℝ (f : Lp ℝ 2 μ)
      (SourceBallKilledEvolution.evolution μ p P ℱ B hadapt hsmp hc r dw c C
        hdw hcv hCv hlaw hlower hupper hp hsym z R t.toNNReal f))
  rw [SourceBallKilledEvolution.evolution_of_pos μ p P ℱ B hadapt hsmp hc r dw c C
    hdw hcv hCv hlaw hlower hupper hp hsym z R (Real.toNNReal_pos.mpr ht)]
  exact quadratic_le μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
    hlaw hlower hupper hp hsym s z R t.toNNReal (Real.toNNReal_pos.mpr ht) f

/-- Every killed-energy vector has the same ambient original-energy vector with energy ≤ twice. -/
theorem exists_original (w : KF z R) :
    ∃ u : F, j u = (kj z R w : Lp ℝ 2 μ) ∧ E u u ≤ 2 * KE z R w w := by
  apply SemigroupClosedEnergy.exists_of_finiteEnergy_bound s.operator s.continuous oc os
    s.comp s.zero (kj z R w : Lp ℝ 2 μ) (2 * KE z R w w)
  · exact mul_nonneg (by norm_num) (SemigroupClosedEnergy.energy_nonneg
      (T z R) (ct z R) (kc z R) (ks z R) (ka z R) (kz z R) w)
  · intro t ht
    exact (finiteEnergy_le μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
      hlaw hlower hupper hp hsym s z R t ht (kj z R w)).trans
      (mul_le_mul_of_nonneg_left (SemigroupClosedEnergy.finiteEnergy_le
        (T z R) (ct z R) (kc z R) (ks z R) (ka z R) (kz z R) t ht w) (by norm_num))

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (ι : V →L[ℝ] Lp ℝ 2 μ)
  (hassoc : ∀ f a : Lp ℝ 2 μ, (f,a) ∈ s.generator.graph ↔
    ClosedFormAssociation.WeakGraph ι f a)

include s hassoc in
/-- Honest original weak association gives actual named-form membership, with the energy bound. -/
theorem exists_given_form (w : KF z R) :
    ∃ v : V, ι v = (kj z R w : Lp ℝ 2 μ) ∧
      ClosedFormAssociation.energy ι v v ≤ 2 * KE z R w w := by
  obtain ⟨u,huf,he⟩ := exists_original μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv
    hlaw hlower hupper hp hsym s z R w
  refine ⟨SourceClosedFormAssociation.identification μ p hp hn mass hsym r C hu s ι hassoc u,?_,?_⟩
  · rw [SourceClosedFormAssociation.identification_ambient]
    exact huf
  · rw [SourceClosedFormAssociation.identification_energy]
    exact he
end BCCK.SourceKilledOriginalEnergy

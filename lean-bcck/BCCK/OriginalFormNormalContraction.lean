module
public import BCCK.HeatRowKernel
public import BCCK.SourceClosedFormAssociation
/-! # Actual original form normal contractions, derived from genuine heat transitions

The actual original heat joint measure gives the finite-time energy contraction
for every zero-preserving real 1-Lipschitz map. The completed finite-energy
characterization constructs the corresponding original form vector; both its
unshifted energy and genuine shifted-form norm decrease. Honest weak association
transports the same property to the original named form, with exact spatial
values. No generator-domain truncation stability or Markov-form conclusion is
assumed. Capacity, quasi-continuity and canonical killed-part claims remain
separate.
-/

@[expose] public section
open MeasureTheory Set Filter UniformSpace ProbabilityTheory
open scoped Topology NNReal ENNReal InnerProductSpace
noncomputable section
namespace BCCK.OriginalFormNormalContraction
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t > 0, ∀ x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  (s : SourceHeatKernelProperties.SemigroupData μ p)
local notation "con" => OriginalHeatContraction.norm_apply_le μ p hp hn hmass hsym r C hu s
local notation "sym" => OriginalHeatContraction.inner_operator μ p hp hn hmass hsym r C hu s
local notation "F" => OriginalHeatEnergy.Space μ p hp hn hmass hsym r C hu s
local notation "j" => OriginalHeatEnergy.inclusion μ p hp hn hmass hsym r C hu s
local notation "E" => OriginalHeatEnergy.energy μ p hp hn hmass hsym r C hu s
local notation "N" => DominatedKernelNormalContraction.normalMap μ
variable (φ : ℝ → ℝ) (hφ : LipschitzWith 1 φ) (hφ0 : φ 0 = 0)

include hp hn hmass hsym hu in
/-- Actual original positive-time heat energy decreases under every normal contraction. -/
theorem quadratic_le (t : ℝ≥0) (ht : 0 < t) (f : Lp ℝ 2 μ) :
    inner ℝ (N φ hφ hφ0 f) (N φ hφ hφ0 f) -
      inner ℝ (N φ hφ hφ0 f) (s.operator t (N φ hφ hφ0 f)) ≤
    inner ℝ f f - inner ℝ f (s.operator t f) := by
  rw [OriginalHeatContraction.operator_eq_heat μ p hp hn hmass hsym r C hu s t ht]
  rw [HeatRowKernel.energy_eq,HeatRowKernel.energy_eq]
  let η := HeatRowKernel.kernel μ (p t)
  have hm := OriginalHeatContraction.measurable_slice p hp t ht
  have hfst := DominatedKernelMarginals.fst_le μ η
    (HeatRowKernel.mass_le μ (p t) hm (hn t ht) (hmass t ht))
  have hsnd := DominatedKernelMarginals.snd_le μ η (p t) hm (hn t ht) (hmass t ht)
    (hsym t ht) (fun x ↦ le_of_eq (HeatRowKernel.kernel_apply μ (p t) hm x))
  calc
    _ = NormalContractionEnergy.energy μ (μ ⊗ₘ η) (φ ∘ (f : X → ℝ)) :=
      NormalContractionEnergy.energy_congr μ (μ ⊗ₘ η) hfst hsnd
        (DominatedKernelNormalContraction.normalMap_ae μ φ hφ hφ0 f)
    _ ≤ _ := NormalContractionEnergy.energy_comp_le μ (μ ⊗ₘ η) hfst hsnd φ hφ hφ0 (Lp.memLp f)

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [SFinite μ] in
/-- The actual spatial L² realization of the scalar contraction decreases its norm. -/
theorem norm_normalMap_le (f : Lp ℝ 2 μ) : ‖N φ hφ hφ0 f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [DominatedKernelNormalContraction.normalMap_ae μ φ hφ hφ0 f] with x hx
  rw [hx]
  exact NormalContractionEnergy.abs_apply_le φ hφ hφ0 (f x)

/-- Actual finite-time comparison derives complete original-energy membership and contraction. -/
theorem normal_contraction (u : F) :
    ∃ v : F, j v = N φ hφ hφ0 (j u) ∧ E v v ≤ E u u := by
  apply SemigroupClosedEnergy.transfer_contraction s.operator s.continuous con sym s.comp s.zero
    u (N φ hφ hφ0 (j u))
  intro t ht
  exact div_le_div_of_nonneg_right
    (quadratic_le μ p hp hn hmass hsym r C hu s φ hφ hφ0 t.toNNReal
      (Real.toNNReal_pos.mpr ht) (j u)) ht.le

/-- The actual complete-energy vector of the literal pointwise normal contraction. -/
def contract (u : F) : F := Classical.choose
  (normal_contraction μ p hp hn hmass hsym r C hu s φ hφ hφ0 u)
local notation "Q" => contract μ p hp hn hmass hsym r C hu s φ hφ hφ0

/-- The genuine normal-contraction lift has exactly its original spatial L² class. -/
theorem inclusion_contract (u : F) : j (Q u) = N φ hφ hφ0 (j u) :=
  (Classical.choose_spec (normal_contraction μ p hp hn hmass hsym r C hu s φ hφ hφ0 u)).1

/-- Unshifted energy decreases for the actual completed normal-contraction vector. -/
theorem energy_contract_le (u : F) : E (Q u) (Q u) ≤ E u u :=
  (Classical.choose_spec (normal_contraction μ p hp hn hmass hsym r C hu s φ hφ hφ0 u)).2

/-- The full genuine shifted-form norm decreases for the completed normal contraction. -/
theorem norm_contract_le (u : F) : ‖Q u‖ ≤ ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [OriginalHeatEnergy.norm_sq,OriginalHeatEnergy.norm_sq,inclusion_contract]
  exact add_le_add ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (norm_normalMap_le μ φ hφ hφ0 (j u))) (energy_contract_le μ p hp hn hmass hsym r C hu s φ hφ hφ0 u)
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (ι : V →L[ℝ] Lp ℝ 2 μ) (hι : Function.Injective ι)
  (hassoc : ∀ f a : Lp ℝ 2 μ, (f,a) ∈ s.generator.graph ↔
    ClosedFormAssociation.WeakGraph ι f a)
local notation "L" => SourceClosedFormAssociation.identification μ p hp hn hmass hsym r C hu s ι hassoc

include hp hn hmass hsym hu hι hassoc in
/-- The SAME named original weakly associated form has the derived normal-contraction vector. -/
theorem given_normal_contraction (u : V) :
    ∃ v : V, ι v = N φ hφ hφ0 (ι u) ∧
      ClosedFormAssociation.energy ι v v ≤ ClosedFormAssociation.energy ι u u ∧ ‖v‖ ≤ ‖u‖ := by
  obtain ⟨w,hw⟩ := SourceClosedFormAssociation.surjective_identification
    μ p hp hn hmass hsym r C hu s ι hι hassoc u
  refine ⟨L (Q w),?_,?_,?_⟩
  · rw [SourceClosedFormAssociation.identification_ambient,inclusion_contract,
      ← SourceClosedFormAssociation.identification_ambient μ p hp hn hmass hsym r C hu s ι hassoc w,hw]
  · rw [SourceClosedFormAssociation.identification_energy]
    have h := energy_contract_le μ p hp hn hmass hsym r C hu s φ hφ hφ0 w
    rwa [← SourceClosedFormAssociation.identification_energy μ p hp hn hmass hsym r C hu s ι hassoc w w,hw] at h
  · rw [(L).norm_map]
    have h := norm_contract_le μ p hp hn hmass hsym r C hu s φ hφ hφ0 w
    have he : ‖w‖ = ‖u‖ := ((L).norm_map w).symm.trans (congrArg norm hw)
    exact h.trans_eq he
end BCCK.OriginalFormNormalContraction

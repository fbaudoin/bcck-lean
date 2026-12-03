module
public import BCCK.L2Indicator
public import BCCK.TemporalTensorRealization
public import PAM.OrderedWienerPure

/-! # Actual completed temporal tensors with every slot in a given deterministic set -/

@[expose] public section
open MeasureTheory UniformSpace Set Filter
open scoped ENNReal TensorProduct
noncomputable section
namespace BCCK.TemporalWindowTensor
open PAM.OrderedWienerTensor

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (A : Set ℝ) (hA : MeasurableSet A)
local notation "V" => TemporalNoise.Space H
local notation "U" => TemporalNoise.supported (H := H) A
local notation "J" => Submodule.subtypeₗᵢ U
local notation "F" => TemporalTensorRealization.equivalence H
local notation "TM" => PositiveTimePiL2Equivalence.realMeasure

/-- The actual finite product window, including the zero-slot measure. -/
def window (n : ℕ) : Set (Fin n → ℝ) := {a | ∀ i, a i ∈ A}

include hA in
theorem measurableSet_window (n : ℕ) : MeasurableSet (window A n) := by
  have he : window A n = ⋂ i : Fin n, (fun a : Fin n → ℝ ↦ a i) ⁻¹' A := by
    ext a
    simp [window]
  rw [he]
  exact MeasurableSet.iInter (fun i ↦ hA.preimage (measurable_pi_apply i))

local notation "Q" => L2Indicator.contraction A hA (μ := TemporalNoise.timeMeasure)
local notation "B" => fun n ↦ L2Indicator.contraction (window A n) (measurableSet_window A hA n)
  (μ := TM n)

include hA in
theorem supported_mask (f : V) : Q f ∈ U := by
  apply (TemporalNoise.mem_supported_iff A hA _).mpr
  filter_upwards [L2Indicator.contraction_ae A hA f] with a ha hz
  rw [ha,indicator_of_notMem hz]

omit A in
/-- A zero pure factor makes the genuine completed tensor vanish. -/
theorem pure_zero_at (n : ℕ) (f : Fin n → H) (i : Fin n) (h : f i = 0) :
    pureHilbert H f = 0 := by
  apply norm_eq_zero.mp
  change ‖(PAM.OrderedWienerTensor.pure H f : HilbertPower H n)‖ = 0
  rw [Completion.norm_coe,norm_pure]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h,norm_zero])

/-- On every pure tensor, the full window indicator equals masking its actual factors. -/
theorem mask_pure (n : ℕ) (f : Fin n → V) :
    B n (F n (pureHilbert V f)) = F n (pureHilbert V (fun i ↦ Q (f i))) := by
  have h₁ := TemporalTensorRealization.equivalence_pure_ae H n f
  have h₂ := TemporalTensorRealization.equivalence_pure_ae H n (fun i ↦ Q (f i))
  have h₃ := L2Indicator.contraction_ae (window A n) (measurableSet_window A hA n)
    (F n (pureHilbert V f))
  have hcoord (i : Fin n) := (Measure.quasiMeasurePreserving_eval
    (fun _ : Fin n ↦ TemporalNoise.timeMeasure) i).ae (L2Indicator.contraction_ae A hA (f i))
  apply Lp.ext
  filter_upwards [h₁,h₂,h₃,ae_all_iff.mpr hcoord] with a h₁ h₂ h₃ ha
  rw [h₃,h₂]
  classical
  by_cases hs : a ∈ window A n
  · rw [indicator_of_mem hs,h₁]
    congr 1
    funext i
    simp only [ha i,indicator_of_mem (hs i)]
  · rw [indicator_of_notMem hs]
    change ¬ (∀ i : Fin n, a i ∈ A) at hs
    push Not at hs
    obtain ⟨i,hi⟩ := hs
    exact (pure_zero_at H n _ i ((ha i).trans (indicator_of_notMem hi (f i)))).symm

/-- Actual Hilbert realization of completed tensors from the supported temporal subspace. -/
def image (n : ℕ) : HilbertPower U n →ₗᵢ[ℝ] Lp (HilbertPower H n) 2 (TM n) :=
  (F n).toLinearIsometry.comp (HilbertTensorTransport.completedMap J n)

theorem mask_mem_range (n : ℕ) (f : HilbertPower V n) : B n (F n f) ∈ range (image H A n) := by
  let M := LinearMap.range (image H A n).toLinearMap
  let L := (B n).comp (F n).toLinearIsometry.toContinuousLinearMap
  have hc : IsClosed (M : Set (Lp (HilbertPower H n) 2 (TM n))) :=
    (image H A n).isometry.isUniformInducing.isComplete_range.isClosed
  change L f ∈ M
  refine Completion.induction_on f (hc.preimage L.continuous) ?_
  intro a
  have ha := mem_span_pure V n a
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨g,rfl⟩ := ha
    let g' : Fin n → U := fun i ↦ ⟨Q (g i),supported_mask H A hA (g i)⟩
    refine ⟨pureHilbert U g',?_⟩
    change F n (HilbertTensorTransport.completedMap J n (pureHilbert U g')) =
      B n (F n (pureHilbert V g))
    rw [HilbertTensorTransport.completedMap_pure]
    exact (mask_pure H A hA n g).symm
  | zero => simpa only [Completion.coe_zero,map_zero] using M.zero_mem
  | add a b _ _ ha hb =>
    simpa only [Completion.coe_add,map_add] using M.add_mem ha hb
  | smul r a _ ha =>
    simpa only [Completion.coe_smul,map_smul] using M.smul_mem r ha

include hA in
/-- Full original tuple support determines membership in the actual completed supported tensor power. -/
theorem exists_supported (n : ℕ) (f : HilbertPower V n)
    (h : ∀ᵐ a ∂TM n, a ∉ window A n → F n f a = 0) :
    ∃ g : HilbertPower U n, HilbertTensorTransport.completedMap J n g = f := by
  have hmask : B n (F n f) = F n f := by
    apply Lp.ext
    filter_upwards [h,L2Indicator.contraction_ae (window A n) (measurableSet_window A hA n)
      (F n f)] with a h ha
    by_cases ha' : a ∈ window A n
    · rw [ha,indicator_of_mem ha']
    · rw [ha,indicator_of_notMem ha',h ha']
  obtain ⟨g,hg⟩ := mask_mem_range H A hA n f
  exact ⟨g,(F n).injective (hg.trans hmask)⟩

include hA in
/-- Every supported original symmetric tensor comes from the actual symmetric support subspace. -/
theorem exists_symmetric (n : ℕ) (f : SymmetricPower V n)
    (h : ∀ᵐ a ∂TM n, a ∉ window A n → F n f.val a = 0) :
    ∃ g : SymmetricPower U n, HilbertTensorTransport.symmetricMap J n g = f := by
  obtain ⟨g,hg⟩ := exists_supported H A hA n f.val h
  have hs : g ∈ symmetricSubmodule U n := by
    intro p
    apply (HilbertTensorTransport.completedMap J n).injective
    rw [HilbertTensorTransport.completedMap_permute, hg]
    exact f.property p
  exact ⟨⟨g,hs⟩,Subtype.ext hg⟩

end BCCK.TemporalWindowTensor

module
public import BCCK.WhiteHeatRowSupport
public import BCCK.GivenRandomizeSections
/-! # Actual original predictable heat rows have genuine finite-horizon support

Genuine original time/sample coefficient sections and proved deterministic-row
support give support of the SAME original predictable heat-row class. Equality
measurability uses the real norm of a difference, so no global separability of
the Hilbert target is needed. The SAME actual Itô integral is then measurable
in the original completed terminal past. No adaptedness or support is assumed.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhitePredictableSupport

/-- Actual coefficient sections preserve genuine original vector temporal support. -/
theorem supported_of_sections {V H Ω : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Q : Measure Ω) [SFinite Q]
    (C : V →L[ℝ] Lp H 2 Q) (r : ℝ≥0 → V)
    (u : Lp H 2 (PAM.HilbertStepEnergy.timeMeasure.prod Q)) (T : ℝ≥0)
    (hs : ∀ᵐ s ∂PAM.HilbertStepEnergy.timeMeasure,
      (fun ω ↦ u (s,ω)) =ᵐ[Q] (C (r s) : Ω → H))
    (hr : ∀ᵐ s ∂PAM.HilbertStepEnergy.timeMeasure, s ∉ Ioc (0 : ℝ≥0) T → r s = 0) :
    (Ioc (0 : ℝ≥0) T ×ˢ (univ : Set Ω)).indicator u =ᵐ[
      PAM.HilbertStepEnergy.timeMeasure.prod Q] u := by
  have hdiff : StronglyMeasurable (fun q : ℝ≥0 × Ω ↦
      (Ioc (0 : ℝ≥0) T ×ˢ (univ : Set Ω)).indicator u q - u q) :=
    ((Lp.stronglyMeasurable u).indicator
    (measurableSet_Ioc.prod MeasurableSet.univ)).sub (Lp.stronglyMeasurable u)
  have hm : MeasurableSet {q : ℝ≥0 × Ω |
      (Ioc (0 : ℝ≥0) T ×ˢ (univ : Set Ω)).indicator u q = u q} := by
    have he : {q : ℝ≥0 × Ω |
        (Ioc (0 : ℝ≥0) T ×ˢ (univ : Set Ω)).indicator u q = u q} =
        (fun q ↦ ‖(Ioc (0 : ℝ≥0) T ×ˢ (univ : Set Ω)).indicator u q - u q‖) ⁻¹' {0} := by
      ext q
      simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, norm_eq_zero, sub_eq_zero]
    rw [he]
    exact hdiff.norm.measurable (measurableSet_singleton (0 : ℝ))
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  filter_upwards [hs,hr] with s hs hr
  by_cases ht : s ∈ Ioc (0 : ℝ≥0) T
  · exact Filter.Eventually.of_forall (fun ω ↦ by
      exact indicator_of_mem
        (show (s,ω) ∈ Ioc (0 : ℝ≥0) T ×ˢ (univ : Set Ω) from ⟨ht,mem_univ _⟩) _)
  · have hz := hr ht
    rw [hz, map_zero] at hs
    filter_upwards [hs,Lp.coeFn_zero H 2 Q] with ω hs hzero
    rw [indicator_of_notMem (show (s,ω) ∉ Ioc (0 : ℝ≥0) T ×ˢ (univ : Set Ω) from
      fun h ↦ ht h.1)]
    exact hzero.symm.trans hs.symm
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x, p t x x ≤ C * t ^ (-r))
  (hr : r < 1) (hC : 0 ≤ C) (β : ℝ)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ)
local notation "O" => WhiteHeatKernelSource.orderedTensor μ p hp hn hmass hsym hCK
  r C hu hr hC β u₀ h₀ hb
local notation "S" => WhiteHeatKernelSource.kernelTensor μ p hp hn hmass hsym hCK
  r C hu hr hC β u₀ h₀ hb
local notation "v₀" => HeatInitialProfile.value μ p u₀
local notation "P" => WhiteHeatChainMeasure.tuple μ

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω Q) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space (Lp ℝ 2 μ)))


variable [Q.IsComplete]
local notation "OK" => WhiteHeatChronologicalRows.orderedKernel μ p hp hn hmass hsym hCK
  r C hu hr hC β u₀ h₀ hb D basis


/-- The SAME original source predictable heat row is genuinely horizon-supported. -/
theorem lift_supported (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X) :
    (Ioc (0 : ℝ≥0) t.toNNReal ×ˢ (univ : Set Ω)).indicator
      (GivenChronologicalCreation.lift D basis n (OK n t ht x)).val =ᵐ[
        PAM.HilbertStepEnergy.timeMeasure.prod Q]
      (GivenChronologicalCreation.lift D basis n (OK n t ht x)).val := by
  let : IsProbabilityMeasure Q := D.gaussian.isProbabilityMeasure
  apply supported_of_sections Q (GivenChronologicalRows.coefficient D basis n).toContinuousLinearMap
    (fun s ↦ GivenChronologicalRows.row D basis n (OK n t ht x) s)
  · exact (GivenRandomizeSections.lift_sections D basis n (OK n t ht x)).mono
      (fun s hs ↦ hs.symm)
  · have hr := WhiteHeatRowSupport.row_zero_outside_nn μ p hp hn hmass hsym hCK
      r C hu hr hC β u₀ h₀ hb D basis n t ht x
    filter_upwards [hr] with s hs hn
    apply hs
    intro hc
    apply hn
    have he : (s : ℝ) ≤ (t.toNNReal : ℝ) := by
      rw [Real.coe_toNNReal t ht.le]
      exact hc.2.le
    exact ⟨hc.1, by exact_mod_cast he⟩

/-- Each actual original source heat-chaos row integral is measurable in its terminal past. -/
theorem integral_measurable (n : ℕ) (t : ℝ) (ht : 0 < t) (x : X) :
    Measurable[D.filtration t.toNNReal]
      (GivenChronologicalCreation.integral D basis
        (GivenChronologicalCreation.lift D basis n (OK n t ht x))) :=
  PredictableIntegralSupport.measurable_integral D basis t.toNNReal _
    (lift_supported μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis n t ht x)

end BCCK.WhitePredictableSupport

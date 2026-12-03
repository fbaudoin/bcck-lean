module

public import BCCK.ChronologicalRegularizedCreation
public import BCCK.ColoredChaosAdapted
public import BCCK.PredictableIntegralSupport

/-! # The original terminal Itô operator applied to the spatially smoothed predictable input -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.ChronologicalRegularizedCreation

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
  (S : H →L[ℝ] H)
local notation "K" => GivenChronologicalCreation.Kernel D basis
local notation "Time" => PAM.HilbertStepEnergy.timeMeasure
local notation "ν" => Measure.prod Time P
local notation "G" => HilbertNoisePresentation.unitMass (H := H)
local notation "N" => D.indexedNoise
local notation "E" => GivenChronologicalCreation.predictableEquivalence D basis
local notation "Target" => GivenChronologicalCreation.Target D
local notation "SComp" => ChronologicalPrefixSmoothing.predictable S D

/-- Actual source terminal integration with the spatial map inside the original Itô operator. -/
def atTime (t : ℝ≥0) (u : Target) : Lp ℝ 2 P :=
  PAM.HorizonStochasticIntegral.atTime G N t ((E).symm (SComp u))

/-- The regularized terminal integral lies in the very same original noise past. -/
theorem atTime_past (t : ℝ≥0) (u : Target) :
    AEStronglyMeasurable[D.filtration t] (atTime D basis S t u) P := by
  have h := PAM.HorizonAdapted.aestronglyMeasurable_atTime G N t ((E).symm (SComp u))
  rw [← IsonormalFiltration.filtration_eq D basis] at h
  exact h

omit [CompleteSpace H] in
/-- The deterministic spatial map preserves the genuine original temporal cutoff. -/
theorem predictable_supported (t : ℝ≥0) (u : Target)
    (hu : (Ioc (0 : ℝ≥0) t ×ˢ (univ : Set Ω)).indicator u.val =ᵐ[ν] u.val) :
    (Ioc (0 : ℝ≥0) t ×ˢ (univ : Set Ω)).indicator (SComp u).val =ᵐ[ν] (SComp u).val := by
  filter_upwards [hu, ChronologicalPrefixSmoothing.predictable_ae S D u] with q hu hq
  by_cases h : q ∈ Ioc (0 : ℝ≥0) t ×ˢ (univ : Set Ω)
  · exact indicator_of_mem h _
  · rw [indicator_of_notMem h, hq, ← hu, indicator_of_notMem h, map_zero]

theorem atTime_eq_integral_of_supported (t : ℝ≥0) (u : Target)
    (hu : (Ioc (0 : ℝ≥0) t ×ˢ (univ : Set Ω)).indicator u.val =ᵐ[ν] u.val) :
    atTime D basis S t u = integral D basis S u := by
  unfold atTime PAM.HorizonStochasticIntegral.atTime
  rw [ContinuousLinearMap.comp_apply, PredictableIntegralSupport.generic_horizon_eq D basis t _
    (predictable_supported D S t u hu)]
  rfl

/-- Genuine original terminal Itô integration of a represented predictable coefficient
uses the spatially smoothed coefficient on that same process. -/
theorem atTime_fieldClass (t : ℝ≥0) (f : ℝ≥0 × Ω → H)
    (hf : StronglyMeasurable[D.filtration.predictable] f) (hm : MemLp f 2 ν) :
    atTime D basis S t (GivenChronologicalCreation.fieldClass D f hf hm) =
      PAM.HorizonStochasticIntegral.atTime G N t
        (GivenPredictableIntegral.integrand D basis (S ∘ f)
          (S.continuous.comp_stronglyMeasurable hf) (S.comp_memLp' hm)) := by
  have he : SComp (GivenChronologicalCreation.fieldClass D f hf hm) =
      GivenChronologicalCreation.fieldClass D (S ∘ f)
        (S.continuous.comp_stronglyMeasurable hf) (S.comp_memLp' hm) := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [ChronologicalPrefixSmoothing.predictable_ae S D
        (GivenChronologicalCreation.fieldClass D f hf hm),
      hm.coeFn_toLp, (S.comp_memLp' hm).coeFn_toLp] with q hq hfa hSa
    exact hq.trans ((congrArg S hfa).trans hSa.symm)
  unfold atTime
  rw [he, ← GivenChronologicalCreation.predictableEquivalence_integrand]
  rw [(E).symm_apply_apply]

/-- The original predictable coefficient detects vanishing of its deterministic last row. -/
theorem row_zero_of_lift_supported (t : ℝ≥0) (n : ℕ) (h : K (n + 1))
    (hsup : (Ioc (0 : ℝ≥0) t ×ˢ (univ : Set Ω)).indicator
        (GivenChronologicalCreation.lift D basis n h).val =ᵐ[ν]
      (GivenChronologicalCreation.lift D basis n h).val) :
    ∀ᵐ s ∂Time, s ∉ Ioc (0 : ℝ≥0) t → GivenChronologicalRows.row D basis n h s = 0 := by
  let _ : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  filter_upwards [Measure.ae_ae_of_ae_prod hsup, GivenRandomizeSections.lift_sections D basis n h]
    with s hsup hs hout
  apply (GivenChronologicalRows.coefficient D basis n).injective
  rw [map_zero]
  apply Lp.ext
  filter_upwards [hsup,hs,Lp.coeFn_zero H 2 P] with ω hsup hs hzero
  have hc : (s,ω) ∉ Ioc (0 : ℝ≥0) t ×ˢ (univ : Set Ω) := fun h ↦ hout h.1
  have hz : 0 = (GivenChronologicalCreation.lift D basis n h).val (s,ω) := by
    simpa only [indicator_of_notMem hc] using hsup
  exact hs.trans (hz.symm.trans hzero.symm)

/-- The real terminal cutoff has the same support as its half-closed interval class. -/
theorem row_zero_strict_of_lift_supported (t : ℝ) (ht : 0 < t) (n : ℕ) (h : K (n + 1))
    (hsup : (Ioc (0 : ℝ≥0) t.toNNReal ×ˢ (univ : Set Ω)).indicator
        (GivenChronologicalCreation.lift D basis n h).val =ᵐ[ν]
      (GivenChronologicalCreation.lift D basis n h).val) :
    ∀ᵐ s : ℝ≥0 ∂Time, ¬(0 < s ∧ (s:ℝ) < t) → GivenChronologicalRows.row D basis n h s = 0 := by
  have hne : ∀ᵐ s : ℝ ∂TemporalNoise.timeMeasure, s ≠ t := by
    exact Measure.ae_ne (volume.restrict (Ioi (0 : ℝ))) t
  have hb := PositiveTimeL2Equivalence.measurePreserving_coe.quasiMeasurePreserving.ae hne
  filter_upwards [row_zero_of_lift_supported D basis t.toNNReal n h hsup, hb] with s hrow hne hout
  apply hrow
  intro hs
  apply hout
  have hs' : (s:ℝ) ≤ (t.toNNReal:ℝ) := by exact_mod_cast hs.2
  rw [Real.coe_toNNReal t ht.le] at hs'
  exact ⟨hs.1,lt_of_le_of_ne hs' hne⟩

/-- The genuine prior-smoothed sum inherits its original chronological finite time support. -/
theorem coefficient_supported (hS : ‖S‖ ≤ 1) (t : ℝ) (ht : 0 < t)
    (h : (n : ℕ) → K (n + 1)) (hh : Summable (fun n ↦ ‖h n‖ ^ 2))
    (hz : ∀ n, ∀ᵐ s : ℝ≥0 ∂Time, ¬(0 < s ∧ (s:ℝ) < t) →
      GivenChronologicalRows.row D basis n (h n) s = 0) :
    (Ioc (0 : ℝ≥0) t.toNNReal ×ˢ (univ : Set Ω)).indicator
      (coefficient D basis S h).val =ᵐ[ν] (coefficient D basis S h).val := by
  let R : Target →L[ℝ] Target := PAM.PredictableRestriction.horizon D.filtration P t.toNNReal
  let u := fun n ↦ GivenChronologicalCreation.lift D basis n
    (ChronologicalPrefixSmoothing.kernel S D basis n (h n))
  have hterm (n : ℕ) : R (u n) = u n := by
    apply Subtype.ext
    apply Lp.ext
    refine (PAM.PredictableRestriction.horizon_ae_eq D.filtration P t.toNNReal (u n)).trans ?_
    apply ColoredChaosAdapted.lift_supported_of_row D basis n t ht
    have hrow := ContinuousLinearMap.coeFn_compLpL (ChronologicalPrefixSmoothing.priorValue S D basis n)
      (GivenChronologicalRows.row D basis n (h n))
    rw [ChronologicalPrefixSmoothing.row_kernel S D basis n (h n)]
    filter_upwards [hrow, hz n] with a hr hz ha
    rw [hr, hz ha, map_zero]
  have hsum : HasSum u (coefficient D basis S h) :=
    (summable_coefficient D basis S hS h hh).hasSum
  have hR := (R.hasSum hsum).congr_fun (fun n ↦ (hterm n).symm)
  have he := (hR.unique hsum : R (coefficient D basis S h) = coefficient D basis S h)
  exact (PAM.PredictableRestriction.horizon_ae_eq D.filtration P t.toNNReal
    (coefficient D basis S h)).symm.trans (Filter.EventuallyEq.of_eq (congrArg (fun u : Target ↦ (u.val : ℝ≥0 × Ω → H)) he))

end BCCK.ChronologicalRegularizedCreation

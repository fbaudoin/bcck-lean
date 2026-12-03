module

public import BCCK.RegularizedWeightedPrior
public import BCCK.ChronologicalPrefixSections
public import BCCK.ChronologicalRegularizedHorizon

/-! # Actual signed weighted sections for original regularized predictable lifts -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section

namespace BCCK.RegularizedWeightedReader

variable {X H Ω : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (J : H →ₗᵢ[ℝ] Lp ℝ 2 μ) [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H)) (S : H →L[ℝ] H)

local notation "T" => PAM.HilbertStepEnergy.timeMeasure
local notation "K" => GivenChronologicalCreation.Kernel D basis
local notation "L" => GivenSpatialTimeSections.lift μ J D basis
local notation "F" => ChronologicalSpatialContraction.kernel S D basis
local notation "G" => ChronologicalPrefixSmoothing.kernel S D basis
local notation "I" => HilbertWienerTransport.integral D basis
local notation "O" => GivenChronologicalCreation.orderedIntegral D basis
local notation "Q" => TensorContractionPower.symmetric (TemporalContractionLift.operator S)

/-- The finite-window reader is the genuine weighted regularized stochastic prior. -/
theorem lift_eq (n : ℕ) (h : K (n+1)) (t : ℝ)
    (g : (s : ℝ≥0) → 0 < (s:ℝ) → X → K n)
    (k : (s : ℝ≥0) → 0 < (s:ℝ) → X → HilbertWienerTransport.Kernel H n)
    (w : ℝ≥0 → X → X → ℝ)
    (hO : ∀ s hs y, O n (g s hs y) = I n (k s hs y))
    (hI : ∀ (s : ℝ≥0) (hs : 0 < (s:ℝ)) z, (s:ℝ) < t → Integrable (fun y ↦ w s z y • g s hs y) μ)
    (h_old : ∀ᵐ q : ℝ≥0 × X ∂Measure.prod T μ, ∀ hs : 0 < (q.1:ℝ), (q.1:ℝ) < t →
      L n h q = ∫ y, w q.1 q.2 y • I n (k q.1 hs y) ∂μ)
    (h_zero : ∀ᵐ s : ℝ≥0 ∂T, ¬(0 < s ∧ (s:ℝ) < t) →
      GivenChronologicalRows.row D basis n h s = 0)
    (hm : StronglyMeasurable (fun q : ℝ≥0 × X ↦
      if hs : 0 < (q.1:ℝ) ∧ (q.1:ℝ) < t then ∫ y, w q.1 q.2 y • I n (Q n (k q.1 hs.1 y)) ∂μ
      else 0)) :
    ∀ᵐ q : ℝ≥0 × X ∂Measure.prod T μ,
      L n (G n h) q =
        if hs : 0 < (q.1:ℝ) ∧ (q.1:ℝ) < t then ∫ y, w q.1 q.2 y • I n (Q n (k q.1 hs.1 y)) ∂μ
        else 0 := by
  apply (Measure.ae_prod_iff_ae_ae ((Lp.stronglyMeasurable (L n (G n h))).measurableSet_eq_fun hm)).2
  filter_upwards [ChronologicalPrefixSections.lift_sections μ J D basis S n h,
    ChronologicalPrefixSections.original_sections μ J D basis n h,
    Measure.ae_ae_of_ae_prod h_old, h_zero] with s hnew hrow hold hz
  by_cases hs : 0 < (s:ℝ) ∧ (s:ℝ) < t
  · filter_upwards [hnew,hrow,hold] with z hnew hrow hold
    have hInt := (O n).integral_comp_comm (μ := μ) (fun y ↦ w s z y • g s hs.1 y)
    have hh : O n (∫ y, w s z y • g s hs.1 y ∂μ) =
        ∫ y, w s z y • I n (k s hs.1 y) ∂μ := by
      simpa only [map_smul, hO] using hInt.symm
    have hr := (O n).injective (hrow.symm.trans ((hold hs.1 hs.2).trans hh.symm))
    let M := (O n).toContinuousLinearMap.comp (F n)
    refine hnew.trans ((congrArg M hr).trans ?_)
    simp only [dite_eq_left hs]
    exact RegularizedWeightedPrior.orderedIntegral_weighted D basis S n μ
      (g s hs.1) (k s hs.1) (w s z) (hI s hs.1 z hs.2) (hO s hs.1)
  · have zero := hz (by simpa only [NNReal.coe_pos] using hs)
    filter_upwards [hnew, Lp.coeFn_zero (K n) 2 μ] with z hnew hzero
    have hr : IsometricSpatialPriorRows.sections μ J (GivenChronologicalRows.row D basis n h s) z = 0 :=
      (congrArg (fun e : GivenChronologicalRows.Value D basis n ↦ IsometricSpatialPriorRows.sections μ J e z)
        zero).trans ((congrArg (fun e : Lp (K n) 2 μ ↦ e z)
          (IsometricSpatialPriorRows.sections μ J).map_zero).trans hzero)
    let M := (O n).toContinuousLinearMap.comp (F n)
    refine hnew.trans ((congrArg M hr).trans (M.map_zero.trans ?_))
    simp only [dite_eq_right hs]

end BCCK.RegularizedWeightedReader

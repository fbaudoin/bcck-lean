module

public import BCCK.RegularizedWeightedLift
public import BCCK.RegularizedMildSeriesReader

/-! # Signed smoothed sections in the supplied original noise's Hilbert structure -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section

namespace BCCK.RegularizedWeightedTargetSections
variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H)) (S : H →L[ℝ] H)
local notation "T" => PAM.HilbertStepEnergy.timeMeasure
local notation "K" => GivenChronologicalCreation.Kernel D basis
local notation "I" => HilbertWienerTransport.integral D basis
local notation "O" => GivenChronologicalCreation.orderedIntegral D basis
local notation "Q" => TensorContractionPower.symmetric (TemporalContractionLift.operator S)

/-- The finite-window reader is the genuine weighted regularized stochastic prior. -/
theorem target_sections (h : (n : ℕ) → K (n+1)) (n : ℕ)
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (J : H →ₗᵢ[ℝ] Lp ℝ 2 μ) (t : ℝ)
    (g : (s : ℝ≥0) → 0 < (s:ℝ) → X → K n)
    (k : (s : ℝ≥0) → 0 < (s:ℝ) → X → HilbertWienerTransport.Kernel H n)
    (w : ℝ≥0 → X → X → ℝ)
    (hO : ∀ s hs y, O n (g s hs y) = I n (k s hs y))
    (hI : ∀ (s : ℝ≥0) (hs : 0 < (s:ℝ)) z, (s:ℝ) < t → Integrable (fun y ↦ w s z y • g s hs y) μ)
    (ht : 0 < t)
    (raw : Lp (Lp ℝ 2 P) 2 (Measure.prod T μ))
    (h_lift : GivenSpatialReaderSeries.targetReader μ J D
      (GivenChronologicalCreation.lift D basis n (h n)) = raw)
    (h_old : ∀ᵐ q : ℝ≥0 × X ∂Measure.prod T μ, ∀ hs : 0 < (q.1:ℝ), (q.1:ℝ) < t →
      raw q = ∫ y, w q.1 q.2 y • I n (k q.1 hs y) ∂μ)
    (h_support : (Ioc (0 : ℝ≥0) t.toNNReal ×ˢ (univ : Set Ω)).indicator
        (GivenChronologicalCreation.lift D basis n (h n)).val =ᵐ[Measure.prod T P]
      (GivenChronologicalCreation.lift D basis n (h n)).val)
    (hm : StronglyMeasurable (fun q : ℝ≥0 × X ↦
      if hs : 0 < (q.1:ℝ) ∧ (q.1:ℝ) < t then ∫ y, w q.1 q.2 y • I n (Q n (k q.1 hs.1 y)) ∂μ
      else 0)) :
    ∀ᵐ q : ℝ≥0 × X ∂Measure.prod T μ,
      RegularizedWeightedLift.readTarget D basis S h n μ J q =
        if hs : 0 < (q.1:ℝ) ∧ (q.1:ℝ) < t then ∫ y, w q.1 q.2 y • I n (Q n (k q.1 hs.1 y)) ∂μ
        else 0 := by
  rw [RegularizedWeightedLift.readTarget_eq]
  exact RegularizedWeightedLift.value_eq_from_original μ J D basis S h n t
    g k w hO hI ht raw h_lift h_old h_support hm

/-- The genuine predictable sum has the same limit in its original spatial reader. -/
theorem coefficient_sections (h : (n : ℕ) → K (n+1)) (hS : ‖S‖ ≤ 1)
    (hh : Summable (fun n ↦ ‖h n‖ ^ 2))
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (J : H →ₗᵢ[ℝ] Lp ℝ 2 μ) (v : ℝ≥0 × X → Lp ℝ 2 P)
    (hv : ∀ᵐ q ∂Measure.prod T μ,
      HasSum (fun n ↦ RegularizedWeightedLift.readTarget D basis S h n μ J q) (v q)) :
    GivenSpatialTimeSections.read μ J D (ChronologicalRegularizedCreation.coefficient D basis S h).val
      =ᵐ[Measure.prod T μ] v := by
  apply RegularizedMildSeriesReader.read_ae_of_hasSum μ J D basis S hS h hh
  filter_upwards [hv] with q hq
  simp only [RegularizedWeightedLift.readTarget_eq, RegularizedWeightedLift.value] at hq
  exact hq

end BCCK.RegularizedWeightedTargetSections

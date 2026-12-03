module

public import BCCK.RegularizedWeightedReader
public import BCCK.ColoredSourceSectionSeries

/-! # Exact original reader of a fixed prior-smoothed kernel family -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section

namespace BCCK.RegularizedWeightedLift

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

/-- Reader of the original lift on the canonical prior-smoothed family. -/
def value (h : (n : ℕ) → K (n+1)) (n : ℕ) : Lp (Lp ℝ 2 P) 2 (Measure.prod T μ) :=
  L n (G n (h n))

/-- The finite-window reader is the genuine weighted regularized stochastic prior. -/
theorem value_eq (h : (n : ℕ) → K (n+1)) (n : ℕ) (t : ℝ)
    (g : (s : ℝ≥0) → 0 < (s:ℝ) → X → K n)
    (k : (s : ℝ≥0) → 0 < (s:ℝ) → X → HilbertWienerTransport.Kernel H n)
    (w : ℝ≥0 → X → X → ℝ)
    (hO : ∀ s hs y, O n (g s hs y) = I n (k s hs y))
    (hI : ∀ (s : ℝ≥0) (hs : 0 < (s:ℝ)) z, (s:ℝ) < t → Integrable (fun y ↦ w s z y • g s hs y) μ)
    (h_old : ∀ᵐ q : ℝ≥0 × X ∂Measure.prod T μ, ∀ hs : 0 < (q.1:ℝ), (q.1:ℝ) < t →
      L n (h n) q = ∫ y, w q.1 q.2 y • I n (k q.1 hs y) ∂μ)
    (h_zero : ∀ᵐ s : ℝ≥0 ∂T, ¬(0 < s ∧ (s:ℝ) < t) →
      GivenChronologicalRows.row D basis n (h n) s = 0)
    (hm : StronglyMeasurable (fun q : ℝ≥0 × X ↦
      if hs : 0 < (q.1:ℝ) ∧ (q.1:ℝ) < t then ∫ y, w q.1 q.2 y • I n (Q n (k q.1 hs.1 y)) ∂μ
      else 0)) :
    ∀ᵐ q : ℝ≥0 × X ∂Measure.prod T μ,
      value μ J D basis S h n q =
        if hs : 0 < (q.1:ℝ) ∧ (q.1:ℝ) < t then ∫ y, w q.1 q.2 y • I n (Q n (k q.1 hs.1 y)) ∂μ
        else 0 :=
  RegularizedWeightedReader.lift_eq μ J D basis S n (h n) t g k w hO hI h_old h_zero hm

/-- The finite-window reader is the genuine weighted regularized stochastic prior. -/
theorem value_eq_from_original (h : (n : ℕ) → K (n+1)) (n : ℕ) (t : ℝ)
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
      value μ J D basis S h n q =
        if hs : 0 < (q.1:ℝ) ∧ (q.1:ℝ) < t then ∫ y, w q.1 q.2 y • I n (Q n (k q.1 hs.1 y)) ∂μ
        else 0 := by
  apply value_eq μ J D basis S h n t g k w hO hI _ _ hm
  · have h_raw := (GivenSpatialReaderSeries.lift_eq μ J D basis n (h n)).symm.trans h_lift
    simpa only [h_raw] using h_old
  · exact ChronologicalRegularizedCreation.row_zero_strict_of_lift_supported D basis t ht n (h n) h_support

end BCCK.RegularizedWeightedLift

namespace BCCK.RegularizedWeightedLift
section NoiseFirst
variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H)) (S : H →L[ℝ] H)

local notation "Space" => GivenChronologicalCreation.Kernel D basis

/-- The original predictable lift at one order after only its earlier slots are smoothed. -/
def target (h : (n : ℕ) → Space (n+1)) (n : ℕ) : GivenChronologicalCreation.Target D :=
  GivenChronologicalCreation.lift D basis n (ChronologicalPrefixSmoothing.kernel S D basis n (h n))

/-- The original spatial realization of a prior-smoothed predictable lift. -/
def readTarget (h : (n : ℕ) → Space (n+1)) (n : ℕ)
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (J : H →ₗᵢ[ℝ] Lp ℝ 2 μ) :
    Lp (Lp ℝ 2 P) 2 (Measure.prod PAM.HilbertStepEnergy.timeMeasure μ) :=
  GivenSpatialReaderSeries.targetReader μ J D (target D basis S h n)

theorem readTarget_eq (h : (n : ℕ) → Space (n+1)) (n : ℕ)
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (J : H →ₗᵢ[ℝ] Lp ℝ 2 μ) :
    readTarget D basis S h n μ J = value μ J D basis S h n := rfl

end NoiseFirst
end BCCK.RegularizedWeightedLift

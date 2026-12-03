module

public import BCCK.WienerSmoothingLimit
public import BCCK.ColoredCoefficientSeries

/-! # The original weighted stochastic sum after deterministic spatial regularization -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace BCCK.RegularizedWeightedSummation

variable {H X Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace X] [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
  (S : (n : ℕ) → HilbertWienerTransport.Kernel H n →L[ℝ] HilbertWienerTransport.Kernel H n)

local notation "K" => HilbertWienerTransport.Kernel H
local notation "I" => HilbertWienerTransport.integral D basis
local notation "Q" => fun (_ : Unit) ↦ S

/-- The summable original uniform majorant controls the regularized signed spatial sum. -/
theorem hasSum_weighted (μ : Measure X) (f : X → (n : ℕ) → K n)
    (w : X → ℝ) (hw : Integrable w μ) (b : ℕ → ℝ) (hb : Summable b)
    (hs : ∀ n, ‖S n‖ ≤ 1) (h : ∀ n y, ‖I n (f y n)‖ ≤ b n)
    (hm : ∀ n, StronglyMeasurable (fun y ↦ I n (S n (f y n)))) :
    HasSum (fun n ↦ ∫ y, w y • I n (S n (f y n)) ∂μ)
      (∫ y, w y • WienerSmoothingLimit.value D basis Q (f y) () ∂μ) := by
  have hnorm (n : ℕ) (y : X) : ‖I n (S n (f y n))‖ ≤ b n :=
    (WienerSmoothingLimit.norm_integral_le D basis Q (f y) (fun _ n ↦ hs n) () n).trans (h n y)
  have hI (n : ℕ) : Integrable (fun y ↦ w y • I n (S n (f y n))) μ :=
    hw.smul_bdd (b n) (hm n).aestronglyMeasurable (ae_of_all μ (hnorm n))
  have hV (y : X) : HasSum (fun n ↦ I n (S n (f y n)))
      (WienerSmoothingLimit.value D basis Q (f y) ()) :=
    WienerSmoothingLimit.hasSum_value D basis Q (f y) (fun _ n ↦ hs n)
      (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ h n y) hb) ()
  exact WeightedCoefficientSeries.hasSum_integral μ _ _ w b hw hb hI hnorm hV

end BCCK.RegularizedWeightedSummation

module

public import BCCK.WienerSmoothingLimit

/-! # Exact total energy contraction on the original given-noise chaos expansion -/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace BCCK.WienerSmoothingLimit

variable {H A Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
  (M : A → (n : ℕ) → HilbertWienerTransport.Kernel H n →L[ℝ] HilbertWienerTransport.Kernel H n)
  (f : (n : ℕ) → HilbertWienerTransport.Kernel H n)
  (hnorm : ∀ a n, ‖M a n‖ ≤ 1)
  (hf : Summable (fun n ↦ ‖HilbertWienerTransport.integral D basis n (f n)‖))

include hnorm hf in
/-- The actual smoothed value is a contraction in the original probability L² norm. -/
theorem norm_value_le (a : A) (v : Lp ℝ 2 P)
    (hv : HasSum (fun n ↦ HilbertWienerTransport.integral D basis n (f n)) v) :
    ‖value D basis M f a‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hS := HilbertWienerTransport.hasSum_energy D basis (fun n ↦ M a n (f n)) _
    (hasSum_value D basis M f hnorm hf a)
  have hV := HilbertWienerTransport.hasSum_energy D basis f v hv
  rw [← hS.tsum_eq, ← hV.tsum_eq]
  apply hS.summable.tsum_le_tsum _ hV.summable
  intro n
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa only [one_mul] using (M a n).le_of_opNorm_le (hnorm a n) (f n)

end BCCK.WienerSmoothingLimit

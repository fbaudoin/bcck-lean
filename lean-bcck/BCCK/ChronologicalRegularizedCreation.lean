module

public import BCCK.ChronologicalPrefixSmoothing
public import BCCK.ChronologicalDivergenceSeries
public import BCCK.WienerSmoothingLimit

/-! # Actual predictable creation series for a spatially regularized noise -/

@[expose] public section
open MeasureTheory
open scoped ENNReal NNReal
noncomputable section

namespace BCCK.ChronologicalRegularizedCreation
open PAM.OrderedWienerTensor
variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
  (S : H →L[ℝ] H)

local notation "T" => TemporalNoise.Space H
local notation "K" => GivenChronologicalCreation.Kernel D basis
local notation "L" => GivenChronologicalCreation.lift D basis
local notation "I" => GivenChronologicalCreation.integral D basis
local notation "J" => HilbertWienerTransport.integral D basis
local notation "F" => ChronologicalSpatialContraction.kernel S D basis
local notation "G" => ChronologicalPrefixSmoothing.kernel S D basis
local notation "Q" => TensorContractionPower.symmetric (TemporalContractionLift.operator S)
local notation "M" => ChronologicalPrefixSmoothing.predictable S D

/-- The actual integral against the smoothed noise is the original integral after the
fixed deterministic spatial operator is applied to the predictable coefficient. -/
def integral : GivenChronologicalCreation.Target D →L[ℝ] Lp ℝ 2 P :=
  (I).toContinuousLinearMap.comp M

/-- The predictable coefficient is genuinely built as the sum with every prior slot smoothed. -/
def coefficient (h : (n : ℕ) → K (n + 1)) : GivenChronologicalCreation.Target D :=
  ∑' n, L n (G n (h n))

theorem summable_coefficient (hS : ‖S‖ ≤ 1) (h : (n : ℕ) → K (n + 1))
    (hh : Summable (fun n ↦ ‖h n‖ ^ 2)) : Summable (fun n ↦ L n (G n (h n))) := by
  apply ChronologicalDivergenceSeries.summable_lift
  apply Summable.of_nonneg_of_le (fun n ↦ sq_nonneg _)
    (fun n ↦ pow_le_pow_left₀ (norm_nonneg _)
      (by simpa only [one_mul] using
        (G n).le_of_opNorm_le (ChronologicalPrefixSmoothing.norm_kernel_le S D basis hS n) (h n)) 2) hh

/-- A genuine chronological last-slot integral against the regularized noise. -/
theorem integral_coefficient (hS : ‖S‖ ≤ 1) (h : (n : ℕ) → K (n + 1))
    (hh : Summable (fun n ↦ ‖h n‖ ^ 2)) :
    HasSum (fun n ↦ J (n + 1) (Q (n + 1)
      (HilbertSymmetrization.projection T (n + 1) (h n).val)))
      (integral D basis S (coefficient D basis S h)) := by
  have hv := (integral D basis S).hasSum (summable_coefficient D basis S hS h hh).hasSum
  apply hv.congr_fun
  intro n
  symm
  change I (M (L n (G n (h n)))) = _
  rw [← ChronologicalPrefixSmoothing.lift_kernel S D basis n (h n),
    GivenChronologicalCreation.integral_lift_multiple]
  change J (n + 1) (HilbertSymmetrization.projection T (n + 1) (F (n + 1) (h n)).val) = _
  rw [ChronologicalSpatialContraction.projection_kernel]

/-- In each original homogeneous degree, equality of stochastic integrals determines
the same symmetric Hilbert kernel. -/
theorem integral_injective (n : ℕ) : Function.Injective (J n) := by
  intro f g h
  have hz : J n (f - g) = 0 := by rw [map_sub, h, sub_self]
  have he := HilbertWienerTransport.norm_integral_sq D basis n (f - g)
  rw [hz, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), eq_comm, mul_eq_zero] at he
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  exact sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero (he.resolve_left hn)))

omit [CompleteSpace H] in
/-- A zero-degree tensor has no factor for the spatial map to act on. -/
theorem operator_zero : TensorContractionPower.operator (TemporalContractionLift.operator S) 0 =
    ContinuousLinearMap.id ℝ (HilbertPower T 0) := by
  apply continuousLinearMap_ext_pure T
  intro x
  rw [TensorContractionPower.operator_pure, ContinuousLinearMap.id_apply]
  rfl

omit [CompleteSpace H] in
/-- In degree zero the genuine smoothed kernel is unchanged. -/
theorem symmetric_zero (k : HilbertWienerTransport.Kernel H 0) : Q 0 k = k := by
  apply Subtype.ext
  change TensorContractionPower.operator (TemporalContractionLift.operator S) 0 k.val = k.val
  rw [operator_zero S]
  rfl

/-- Exact original ordered stochastic integral after smoothing in all of its own slots. -/
theorem orderedIntegral_smoothed (n : ℕ) (h : K n)
    (k : HilbertWienerTransport.Kernel H n)
    (hk : GivenChronologicalCreation.orderedIntegral D basis n h = J n k) :
    GivenChronologicalCreation.orderedIntegral D basis n (F n h) = J n (Q n k) := by
  cases n with
  | zero =>
    have he : F 0 h = h := by
      apply Subtype.ext
      change TensorContractionPower.operator (TemporalContractionLift.operator S) 0 h.val = h.val
      rw [operator_zero S]
      rfl
    rw [he, symmetric_zero S]
    exact hk
  | succ n =>
    have hproj : HilbertSymmetrization.projection T (n+1) h.val = k := by
      apply integral_injective D basis (n+1)
      exact (GivenChronologicalCreation.multiple_integral D basis (n+1) (Nat.succ_pos n) h).trans hk
    rw [← GivenChronologicalCreation.multiple_integral D basis _ (Nat.succ_pos n)]
    change J (n+1) (HilbertSymmetrization.projection T (n+1) (F (n+1) h).val) = _
    rw [ChronologicalSpatialContraction.projection_kernel, hproj]

/-- When original chronological kernels are recognized by their original source stochastic
integrals, the regularized solution coefficients use the exact same source tensor powers. -/
theorem integral_eq_sub_mean (hS : ‖S‖ ≤ 1) (h : (n : ℕ) → K (n + 1))
    (hh : Summable (fun n ↦ ‖h n‖ ^ 2))
    (k : (n : ℕ) → HilbertWienerTransport.Kernel H n)
    (hk : ∀ n, I (L n (h n)) = J (n+1) (k (n+1)))
    (v : Lp ℝ 2 P) (hv : HasSum (fun n ↦ J n (Q n (k n))) v) :
    integral D basis S (coefficient D basis S h) = v - J 0 (Q 0 (k 0)) := by
  have ht (n : ℕ) : HilbertSymmetrization.projection T (n + 1) (h n).val = k (n+1) := by
    apply integral_injective D basis (n+1)
    exact (GivenChronologicalCreation.integral_lift_multiple D basis n (h n)).symm.trans (hk n)
  have hs := integral_coefficient D basis S hS h hh
  simp only [ht] at hs
  have htail := (hasSum_nat_add_iff' 1).mpr hv
  simp only [Finset.sum_range_one] at htail
  exact hs.unique htail

end BCCK.ChronologicalRegularizedCreation

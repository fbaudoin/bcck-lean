module
public import BCCK.WhiteTensorChronology

/-! # Exact factorial energy of genuine chronological white tensors

The physical original chamber cut and the genuine completed tensor average
prove the normalization without assuming membership in an abstract ordered
range or equality with a stochastic integral.
-/

@[expose] public section
open MeasureTheory UniformSpace
open scoped ENNReal TensorProduct
noncomputable section
namespace BCCK.WhiteChronologicalEnergy
open PAM.OrderedWienerTensor
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
local notation "T" => WhiteNoiseSpace.Space μ
local notation "P" => WhiteHeatChainMeasure.tuple μ
local notation "E" => WhiteHeatTensor.equivalence μ

omit [SigmaFinite μ] in
/-- Averaging preserves pairings against actual fixed-point symmetric tensors. -/
theorem inner_average_fixed (k : ℕ) (f g : HilbertPower T k)
    (hg : g ∈ symmetricSubmodule T k) :
    inner ℝ (average T k f) g = inner ℝ f g := by
  classical
  have hi (q : Equiv.Perm (Fin k)) : inner ℝ (permute T q f) g = inner ℝ f g := by
    calc
      _ = inner ℝ (permute T q f) (permute T q g) := by rw [hg q]
      _ = _ := (permute T q).inner_map_map f g
  simp only [PAM.OrderedWienerTensor.average, smul_apply, sum_apply, LinearIsometry.coe_toContinuousLinearMap,
    real_inner_smul_left, sum_inner, hi, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hn : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp

/-- Original chronological representatives make the physical chamber cut invisible in pairings. -/
theorem inner_cut_right (k : ℕ) (f g : HilbertPower T k)
    (hf : f ∈ WhiteTensorChronology.supported μ k) :
    inner ℝ (E k f) (WhiteTensorChronology.cut μ k (E k g)) = inner ℝ (E k f) (E k g) := by
  rw [PAM.L2Pairing.inner_eq_integral_mul, PAM.L2Pairing.inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [(WhiteTensorChronology.mem_supported_iff μ k f).mp hf,
    PAM.TensorTimeChronological.restrict_ae_eq (P k) (WhiteTensorChronology.chamber k)
      (WhiteTensorChronology.measurableSet_chamber k) (E k g)] with w hw hcut
  change WhiteTensorChronology.cut μ k (E k g) w = _ at hcut
  rw [hcut]
  by_cases hc : w ∈ WhiteTensorChronology.chamber k
  · rw [Set.indicator_of_mem hc]
  · rw [hw hc, zero_mul, zero_mul]

/-- Exact original factorial normalization holds for every actual physical chronological tensor. -/
theorem factorial_norm_average_sq (k : ℕ) (f : HilbertPower T k)
    (hf : f ∈ WhiteTensorChronology.supported μ k) :
    (k.factorial : ℝ) * ‖average T k f‖ ^ 2 = ‖f‖ ^ 2 := by
  have h : ‖average T k f‖ ^ 2 = (k.factorial : ℝ)⁻¹ * ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_average_fixed μ k f _ (average_mem T f)]
    rw [← (E k).inner_map_map, ← inner_cut_right μ k f _ hf,
      WhiteTensorChronology.cut_average μ k f hf, real_inner_smul_right,
      real_inner_self_eq_norm_sq, (E k).norm_map]
  rw [h]
  have hn : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp

end BCCK.WhiteChronologicalEnergy

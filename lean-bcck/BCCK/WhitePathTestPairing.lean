module
public import BCCK.WhiteChronologicalRange
public import BCCK.WhiteSmoothedPath
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # The original white test pairs with each genuine regularized diffusion path -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section
namespace BCCK.WhitePathTestPairing

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × X × X ↦ p q.1 q.2.1 q.2.2))
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y, Integrable (fun z ↦ p s x z*p t z y) μ ∧
    (∫ z, p s x z*p t z y ∂μ) = p (s+t) x y)
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (r C : ℝ) (hC : 0 ≤ C) (hu : ∀ s > 0, ∀ x, p s x x ≤ C*s^(-r))
  (T : ℝ≥0) (hT : 0 < (T : ℝ)) (ε : ℝ) (hε : 0 < ε)
  (ψ : X → ℝ) (hψ : MemLp ψ 2 μ)

local notation "V" => WhiteSmoothedPath.direction μ p hp hsym hCK B hB r C hC hu
  (T : ℝ) ε hT hε
local notation "H" => ElementaryTemporalIntegral.interval 0 T (hψ.toLp ψ)
local notation "W" => WhiteProductNoise.equivalence μ
local notation "time" => TemporalNoise.timeMeasure

omit [SigmaFinite μ] in
/-- The exact squared Hilbert cost is the original time length times the spatial test norm squared. -/
theorem norm_test_sq :
    ‖H‖^2 = (T : ℝ)*‖hψ.toLp ψ‖^2 := by
  rw [← real_inner_self_eq_norm_sq, ElementaryTemporalIntegral.inner_interval 0 T zero_le,
    NNReal.coe_zero, sub_zero, real_inner_self_eq_norm_sq]

include hB hT hε in
/-- The original pairing equals the occupation of the genuine heat-smoothed test. -/
theorem inner_path (a : A) :
    inner ℝ H (V a) =
      ∫ s in Ioo (0 : ℝ) T, HeatInitialProfile.value μ p ψ ε (B s.toNNReal a) := by
  have hleft := WhiteChronologicalRange.interval_physical μ 0 T (hψ.toLp ψ)
  have hright := WhiteSmoothedPath.direction_ae μ p hp hsym hCK B hB r C hC hu
    (T : ℝ) ε hT hε a
  have hψ' : (fun z : ℝ × X ↦ (hψ.toLp ψ) z.2) =ᵐ[(time).prod μ] fun z ↦ ψ z.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := time) (ν := μ)).ae_eq_comp (MemLp.coeFn_toLp hψ)
  have hEq : (fun z : ℝ × X ↦ W H z*W (V a) z) =ᵐ[(time).prod μ]
      fun z ↦ (Ioo (0:ℝ) T).indicator
        (fun s ↦ p ε (B ((T:ℝ)-s).toNNReal a) z.2*ψ z.2) z.1 := by
    filter_upwards [hleft,hright,hψ'] with z hL hR hz
    change W H z = (Ioc (0:ℝ) T).indicator (fun _ ↦ (hψ.toLp ψ) z.2) z.1 at hL
    rw [hL,hR]
    by_cases ht : z.1 ∈ Ioo (0:ℝ) T
    · have ht' := Ioo_subset_Ioc_self ht
      simp only [WhiteSmoothedPath.raw, indicator_of_mem ht, indicator_of_mem ht', hz, mul_comm]
    · simp only [WhiteSmoothedPath.raw, indicator_of_notMem ht, mul_zero]
  rw [← (W).inner_map_map, PAM.L2Pairing.inner_eq_integral_mul, integral_congr_ae hEq]
  have hi : Integrable (fun z : ℝ × X ↦ W H z*W (V a) z) ((time).prod μ) :=
    (Lp.memLp (W H)).integrable_mul (Lp.memLp (W (V a)))
  rw [integral_prod _ (hi.congr hEq)]
  have he (s : ℝ) :
      (∫ y, (Ioo (0:ℝ) T).indicator (fun t ↦ p ε (B ((T:ℝ)-t).toNNReal a) y*ψ y) s ∂μ) =
        (Ioo (0:ℝ) T).indicator
          (fun t ↦ HeatInitialProfile.value μ p ψ ε (B ((T:ℝ)-t).toNNReal a)) s := by
    by_cases hs : s ∈ Ioo (0:ℝ) T
    · simp only [indicator_of_mem hs, HeatInitialProfile.value,ite_eq_left hε,HeatSpatialSmoothing.average]
    · simp only [indicator_of_notMem hs,integral_zero]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioo,TemporalNoise.timeMeasure,
    Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (show Ioo (0:ℝ) T ⊆ Ioi 0 from fun _ hs ↦ hs.1)]
  let g (s : ℝ) := HeatInitialProfile.value μ p ψ ε (B s.toNNReal a)
  change (∫ s in Ioo (0:ℝ) T, g (T-s)) = ∫ s in Ioo (0:ℝ) T, g s
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le T.coe_nonneg, ← intervalIntegral.integral_of_le T.coe_nonneg]
  simpa only [sub_self,sub_zero] using intervalIntegral.integral_comp_sub_left g (T:ℝ)
    (a := 0) (b := (T:ℝ))
end BCCK.WhitePathTestPairing

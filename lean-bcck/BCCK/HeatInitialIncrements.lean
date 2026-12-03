module

public import BCCK.HeatInitialProfile
public import BCCK.HeatWeightedTimeIncrement

/-! # Increment bounds for the actual heat evolution of bounded initial data

The estimates use the original essential norm and original heat integrals.
Spatial smoothing follows from the stated bounded-observable wBE hypothesis.
For time, weighted kernel increments keep both dilated time rows until
conservativeness has been used.
-/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace BCCK.HeatInitialIncrements

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] (μ : Measure X)
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (f : X → ℝ) (hf : MemLp f ∞ μ)
local notation "m" => HeatInitialProfile.value μ p f
local notation "M" => lpNorm f ∞ μ

include k hf in
theorem space_bound (T κ dw W ξ : ℝ) (hT : 0 < T) (hdw : 0 < dw)
    (hξ : 0 < ξ) (hξκ : ξ ≤ κ) (hW : 0 ≤ W)
    (hw : HeatSpatialSmoothing.WeakBakryEmery μ p κ dw W) :
    ∀ t ≥ T, ∀ x y, |m t x - m t y| ≤ (W * T ^ (-κ / dw) + 2) * M * dist x y ^ ξ := by
  intro t ht x y
  have ht' : 0 < t := hT.trans_le ht
  have hpower := Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) ξ
  have hC : 0 ≤ W * T ^ (-κ / dw) := mul_nonneg hW (Real.rpow_nonneg hT.le _)
  by_cases hxy : dist x y ≤ 1
  · have hdist := Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hxy hξ.le hξκ
    have htime := Real.rpow_le_rpow_of_nonpos hT ht
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hξ.le.trans hξκ)) hdw.le)
    have hv := hw t ht' f hf x y
    simp only [HeatInitialProfile.value, ite_eq_left ht']
    calc
      _ ≤ W * dist x y ^ κ * t ^ (-κ / dw) * M := hv
      _ ≤ W * dist x y ^ ξ * T ^ (-κ / dw) * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul
          (mul_le_mul_of_nonneg_left hdist hW) htime (Real.rpow_nonneg ht'.le _)
          (mul_nonneg hW hpower)) lpNorm_nonneg
      _ = (W * T ^ (-κ / dw)) * M * dist x y ^ ξ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_two) lpNorm_nonneg) hpower
  · have hdist := Real.one_le_rpow (le_of_lt (lt_of_not_ge hxy)) hξ.le
    calc
      _ ≤ |m t x| + |m t y| := abs_sub _ _
      _ ≤ M + M := add_le_add
        (HeatInitialProfile.abs_value_le μ p k.nonneg k.mass f hf t ht' x)
        (HeatInitialProfile.abs_value_le μ p k.nonneg k.mass f hf t ht' y)
      _ = 2 * M * 1 := by ring
      _ ≤ _ := mul_le_mul
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) lpNorm_nonneg)
        hdist zero_le_one (mul_nonneg (add_nonneg hC zero_le_two) lpNorm_nonneg)

include k hf in
omit [MetricSpace X] in
theorem time_bound (T θ K d : ℝ) (hT : 0 < T) (hθ : 0 ≤ θ) (hK : 0 ≤ K) (hd : 1 ≤ d)
    (hweighted : ∀ s t, 0 < s → s ≤ t → t ≤ 2 * s → ∀ x z,
      |p t x z - p s x z| ≤ K * ((t - s) / s) ^ θ *
        (p (d * t) x z + p (d * s) x z)) :
    ∀ s t, T ≤ s → s ≤ t → ∀ x,
      |m t x - m s x| ≤ (2 * K + 2) * M * T ^ (-θ) * (t - s) ^ θ := by
  intro s t hTs hst x
  have hs : 0 < s := hT.trans_le hTs
  have ht : 0 < t := hs.trans_le hst
  have hdt : 0 < d * t := mul_pos (zero_lt_one.trans_le hd) ht
  have hds : 0 < d * s := mul_pos (zero_lt_one.trans_le hd) hs
  have hδ : 0 ≤ t - s := sub_nonneg.mpr hst
  have hpow := Real.rpow_nonneg hδ θ
  have hTp := Real.rpow_nonneg hT.le (-θ)
  by_cases hts : t ≤ 2 * s
  · let A := K * ((t - s) / s) ^ θ
    have hA : 0 ≤ A := mul_nonneg hK (Real.rpow_nonneg (div_nonneg hδ hs.le) _)
    have hi_t := HeatInitialProfile.integrable μ p k.mass f hf t ht x
    have hi_s := HeatInitialProfile.integrable μ p k.mass f hf s hs x
    have hrow_t := HeatL2Operator.integrable_kernel_row μ (p (d * t)) (k.mass _ hdt) x
    have hrow_s := HeatL2Operator.integrable_kernel_row μ (p (d * s)) (k.mass _ hds) x
    have hn : |m t x - m s x| ≤ 2 * A * M := by
      simp only [HeatInitialProfile.value, ite_eq_left ht, ite_eq_left hs, HeatSpatialSmoothing.average]
      rw [← integral_sub hi_t hi_s, ← Real.norm_eq_abs]
      calc
        _ ≤ ∫ z, (p (d * t) x z + p (d * s) x z) * (A * M) ∂μ := by
          apply norm_integral_le_of_norm_le ((hrow_t.add hrow_s).mul_const _)
          filter_upwards [ae_le_lpNorm_exponent_top hf] with z hz
          rw [← sub_mul, norm_mul, Real.norm_eq_abs (p t x z - p s x z)]
          calc
            _ ≤ (A * (p (d * t) x z + p (d * s) x z)) * M :=
              mul_le_mul (hweighted s t hs hst hts x z) hz (norm_nonneg _)
                (mul_nonneg hA (add_nonneg (k.nonneg _ hdt _ _) (k.nonneg _ hds _ _)))
            _ = _ := by simp only [Pi.add_apply]; ring
        _ = 2 * A * M := by
          rw [integral_mul_const, integral_add hrow_t hrow_s, k.mass _ hdt, k.mass _ hds]
          ring
    have hs' := Real.rpow_le_rpow_of_nonpos hT hTs (neg_nonpos.mpr hθ)
    calc
      _ ≤ 2 * A * M := hn
      _ = (2 * K * M * s ^ (-θ)) * (t - s) ^ θ := by
        dsimp only [A]
        rw [Real.div_rpow hδ hs.le, div_eq_mul_inv, Real.rpow_neg hs.le]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hpow
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_two) lpNorm_nonneg)
          hs' (Real.rpow_nonneg hs.le _)
          (mul_nonneg (add_nonneg (mul_nonneg zero_le_two hK) zero_le_two) lpNorm_nonneg)
  · have hδT : T ≤ t - s := by linarith
    have hprod : 1 ≤ T ^ (-θ) * (t - s) ^ θ := by
      calc
        1 = T ^ (-θ) * T ^ θ := by rw [← Real.rpow_add hT, neg_add_cancel, Real.rpow_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT.le hδT hθ) hTp
    calc
      _ ≤ |m t x| + |m s x| := abs_sub _ _
      _ ≤ M + M := add_le_add
        (HeatInitialProfile.abs_value_le μ p k.nonneg k.mass f hf t ht x)
        (HeatInitialProfile.abs_value_le μ p k.nonneg k.mass f hf s hs x)
      _ = 2 * M * 1 := by ring
      _ ≤ ((2 * K + 2) * M) * (T ^ (-θ) * (t - s) ^ θ) := mul_le_mul
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg zero_le_two hK))
          lpNorm_nonneg) hprod zero_le_one
        (mul_nonneg (add_nonneg (mul_nonneg zero_le_two hK) zero_le_two) lpNorm_nonneg)
      _ = _ := by ring

variable [SFinite μ] (r dw q c C : ℝ) (hr : 0 ≤ r) (hdw : 0 < dw)
  (hq : 0 < q) (hc : 0 < c) (hC : 0 < C)
  (hlower : ∀ t > 0, ∀ x z,
    c * t ^ (-r) * Real.exp (-(C * (dist x z ^ dw / t) ^ q)) ≤ p t x z)
  (hupper : ∀ t > 0, ∀ x z,
    p t x z ≤ C * t ^ (-r) * Real.exp (-(c * (dist x z ^ dw / t) ^ q)))
  (S : SourceHeatKernelProperties.SemigroupData μ p)

include k hf hr hdw hq hc hC hlower hupper S in
/-- The deterministic term in the source joint time-space increment estimate. -/
theorem source_bound (T κ W θ ξ : ℝ) (hT : 0 < T)
    (hξ : 0 < ξ) (hξκ : ξ ≤ κ) (hθ : 0 < θ) (hθ1 : θ < 1) (hW : 0 ≤ W)
    (hw : HeatSpatialSmoothing.WeakBakryEmery μ p κ dw W) :
    ∃ A > 0, ∀ s t, T ≤ s → T ≤ t → ∀ x y,
      |m t x - m s y| ≤ A * (|t - s| ^ θ + dist x y ^ ξ) := by
  obtain ⟨K, hK, d, hd, hweighted⟩ := SourceHeatWeightedTimeIncrement.bound
    μ p k r dw q c C hr hq hc hC hlower hupper S θ hθ hθ1
  let Aₓ := (W * T ^ (-κ / dw) + 2) * M
  let Aₜ := (2 * K + 2) * M * T ^ (-θ)
  have hx : 0 ≤ Aₓ := by
    dsimp only [Aₓ]
    exact mul_nonneg (add_nonneg (mul_nonneg hW (Real.rpow_nonneg hT.le _)) zero_le_two)
      lpNorm_nonneg
  have ht : 0 ≤ Aₜ := by
    dsimp only [Aₜ]
    exact mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg zero_le_two hK.le) zero_le_two)
      lpNorm_nonneg) (Real.rpow_nonneg hT.le _)
  refine ⟨1 + Aₓ + Aₜ, by linarith, ?_⟩
  intro s t hTs hTt x y
  have hspace := space_bound μ p k f hf T κ dw W ξ hT hdw hξ hξκ hW hw t hTt x y
  have htime : |m t y - m s y| ≤ Aₜ * |t - s| ^ θ := by
    rcases le_total s t with hst | hts
    · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
      exact time_bound μ p k f hf T θ K d hT hθ.le hK.le hd hweighted s t hTs hst y
    · rw [abs_sub_comm (m t y), abs_sub_comm t, abs_of_nonneg (sub_nonneg.mpr hts)]
      exact time_bound μ p k f hf T θ K d hT hθ.le hK.le hd hweighted t s hTt hts y
  calc
    _ ≤ |m t x - m t y| + |m t y - m s y| := abs_sub_le _ _ _
    _ ≤ Aₓ * dist x y ^ ξ + Aₜ * |t - s| ^ θ := add_le_add hspace htime
    _ ≤ (1 + Aₓ + Aₜ) * dist x y ^ ξ + (1 + Aₓ + Aₜ) * |t - s| ^ θ :=
      add_le_add (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg dist_nonneg _))
        (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (abs_nonneg _) _))
    _ = _ := by ring

end BCCK.HeatInitialIncrements

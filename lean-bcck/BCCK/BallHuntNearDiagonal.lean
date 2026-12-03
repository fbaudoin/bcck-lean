module

public import BCCK.BallExitInteriorBound
public import BCCK.BallHuntDensity

/-! # Actual killed-law density near the diagonal at structural small time

A structural time ratio is chosen before every law, process, ball, horizon,
interior gap and endpoint. The original heat lower bound dominates the PROVED
extended exit error. The conclusion concerns the genuine killed-law density
representative, without assuming a canonical continuous killed kernel.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.BallHuntNearDiagonal
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [mΩ : MeasurableSpace Ω] (p : ℝ → X → X → ℝ)
  (r dw c C : ℝ) (hr : 0 ≤ r) (hdw : 1 < dw) (hcv : 0 < c) (hCv : 0 < C)
  (hlower : ∀ s > 0, ∀ x y,
    c * s ^ (-r) * Real.exp (-(C * (dist x y ^ dw / s) ^ (1 / (dw - 1)))) ≤ p s x y)
  (hupper : ∀ s > 0, ∀ x y,
    p s x y ≤ C * s ^ (-r) * Real.exp (-(c * (dist x y ^ dw / s) ^ (1 / (dw - 1)))))

include hr hdw hcv hCv hlower hupper in
/-- One structural time ratio yields an all-point near-diagonal lower density. -/
theorem lower_bound :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∀ (Q : Measure Ω), IsProbabilityMeasure Q →
      ∀ (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X), Adapted ℱ B →
      ∀ (x z : X) (R : ℝ) (t : ℝ≥0), 0 < t →
      (∀ᵐ ω ∂Q, Continuous (fun s : ℝ≥0 ↦ B s ω)) →
      (∀ᵐ ω ∂Q, dist (B 0 ω) z < R) → ∀ δ > 0, ∀ v,
      δ ≤ R - dist v z → (t : ℝ) ≤ θ * δ ^ dw → dist x v ^ dw ≤ (t : ℝ) →
        ENNReal.ofReal ((c / 2) * Real.exp (-C) * (t : ℝ) ^ (-r)) ≤
          BallHuntDensity.lawDensity Q p B x z R t v := by
  have hq : 0 < 1 / (dw - 1) := one_div_pos.mpr (sub_pos.mpr hdw)
  obtain ⟨K, hK, herror⟩ := BallExitInteriorBound.small_time_bound (Ω := Ω)
    p r dw (1 / (dw - 1)) c C (zero_lt_one.trans hdw) hq hcv hCv hupper
  have htarget : 0 < (c / 2) * Real.exp (-C) := mul_pos (half_pos hcv) (Real.exp_pos _)
  have hsmall := Filter.Tendsto.eventually
    (HeatTailDilation.envelope_tendsto_zero K c 1 dw hcv (by norm_num) hdw)
    (gt_mem_nhds htarget)
  have hexists : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ s ≤ 1 ∧
      K * Real.exp (-((c / 2) * (1 / s) ^ (1 / (dw - 1)))) ≤
        (c / 2) * Real.exp (-C) := by
    filter_upwards [self_mem_nhdsWithin,
      ((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds), hsmall]
      with s hs hs1 hss
    exact ⟨hs, hs1.le, by simpa only [Real.one_rpow] using hss.le⟩
  obtain ⟨θ, hθ, hθ1, hθsmall⟩ := hexists.exists
  refine ⟨θ, hθ, hθ1, ?_⟩
  intro Q hQ ℱ B hadapt x z R t ht hc hstart δ hδ v hsep htime hnear
  have htR : 0 < (t : ℝ) := ht
  have hδpow : 0 < δ ^ dw := Real.rpow_pos_of_pos hδ _
  have htime1 : (t : ℝ) ≤ δ ^ dw :=
    htime.trans (mul_le_of_le_one_left hδpow.le hθ1)
  have hratio : 1 / θ ≤ δ ^ dw / (t : ℝ) := by
    apply (div_le_div_iff₀ hθ htR).mpr
    simpa only [one_mul, mul_one, mul_comm] using htime
  have hpow := Real.rpow_le_rpow (one_div_pos.mpr hθ).le hratio hq.le
  have hexp := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hpow (neg_nonpos.mpr (half_pos hcv).le))
  have hcoef : K * Real.exp (-(c / 2) * (δ ^ dw / t) ^ (1 / (dw - 1))) ≤
      (c / 2) * Real.exp (-C) := by
    exact (mul_le_mul_of_nonneg_left hexp hK.le).trans
      (by simpa only [neg_mul] using hθsmall)
  have hpower : δ ^ (-(dw * r)) ≤ (t : ℝ) ^ (-r) := by
    have hh := Real.rpow_le_rpow_of_nonpos htR htime1 (neg_nonpos.mpr hr)
    simpa only [← Real.rpow_mul hδ.le, mul_neg] using hh
  have herr := herror Q hQ ℱ B hadapt z R t ht hc hstart δ hδ v hsep htime1
  have herr' : BallExitKernel.density Q p B z R t v ≤
      ENNReal.ofReal ((c / 2) * Real.exp (-C) * (t : ℝ) ^ (-r)) := by
    apply herr.trans
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (K * Real.exp (-(c / 2) * (δ ^ dw / t) ^ (1 / (dw - 1)))) *
          δ ^ (-(dw * r)) := by ring
      _ ≤ ((c / 2) * Real.exp (-C)) * (t : ℝ) ^ (-r) :=
        mul_le_mul hcoef hpower (Real.rpow_nonneg hδ.le _) htarget.le
  have hnearRatio : (dist x v ^ dw / (t : ℝ)) ^ (1 / (dw - 1)) ≤ 1 :=
    Real.rpow_le_one (div_nonneg (Real.rpow_nonneg dist_nonneg _) htR.le)
      ((div_le_one htR).mpr hnear) hq.le
  have hlo : c * Real.exp (-C) * (t : ℝ) ^ (-r) ≤ p t x v := by
    have he := Real.exp_le_exp.mpr
      (show -C ≤ -(C * (dist x v ^ dw / (t : ℝ)) ^ (1 / (dw - 1))) by nlinarith)
    have hh := mul_le_mul_of_nonneg_left he
      (mul_nonneg hcv.le (Real.rpow_nonneg htR.le (-r)))
    calc
      _ = c * (t : ℝ) ^ (-r) * Real.exp (-C) := by ring
      _ ≤ c * (t : ℝ) ^ (-r) *
          Real.exp (-(C * (dist x v ^ dw / (t : ℝ)) ^ (1 / (dw - 1)))) := hh
      _ ≤ _ := hlower _ htR x v
  have hnonneg : 0 ≤ (c / 2) * Real.exp (-C) * (t : ℝ) ^ (-r) :=
    mul_nonneg htarget.le (Real.rpow_nonneg htR.le _)
  calc
    _ = ENNReal.ofReal (c * Real.exp (-C) * (t : ℝ) ^ (-r) -
        (c / 2) * Real.exp (-C) * (t : ℝ) ^ (-r)) := by congr 1; ring
    _ = ENNReal.ofReal (c * Real.exp (-C) * (t : ℝ) ^ (-r)) -
        ENNReal.ofReal ((c / 2) * Real.exp (-C) * (t : ℝ) ^ (-r)) :=
      ENNReal.ofReal_sub _ hnonneg
    _ ≤ _ := tsub_le_tsub (ENNReal.ofReal_le_ofReal hlo) herr'

end BCCK.BallHuntNearDiagonal

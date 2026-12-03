module

public import BCCK.BallExitSeparation
public import BCCK.SubGaussianOffDiagonalHeat

/-! # Genuine structural bounds for the original extended exit density

The constant is chosen BEFORE all probability laws, adapted processes, balls,
horizons, gaps and endpoints. Boundary separation and the original upper heat
profile bound the actual NONNEGATIVE EXTENDED exit integral; no pointwise
exit-finiteness, real-integral or killed-kernel conclusion is input.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.BallExitInteriorBound
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [mΩ : MeasurableSpace Ω] (p : ℝ → X → X → ℝ)
  (r dw q c C : ℝ) (hdw : 0 < dw) (hq : 0 < q) (hcv : 0 < c) (hCv : 0 < C)
  (hupper : ∀ s > 0, ∀ x y,
    p s x y ≤ C * s ^ (-r) * Real.exp (-(c * (dist x y ^ dw / s) ^ q)))

include hdw hq hcv hCv hupper in
/-- Actual exit density is bounded for every interior gap, with one structural constant first. -/
theorem uniform_bound (hr : 0 ≤ r) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Q : Measure Ω), IsProbabilityMeasure Q →
      ∀ (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X), Adapted ℱ B →
      ∀ (z : X) (R : ℝ) (t : ℝ≥0),
      (∀ᵐ ω ∂Q, Continuous (fun s : ℝ≥0 ↦ B s ω)) →
      (∀ᵐ ω ∂Q, dist (B 0 ω) z < R) → ∀ δ > 0, ∀ v, δ ≤ R - dist v z →
        BallExitKernel.density Q p B z R t v ≤ ENNReal.ofReal (K * δ ^ (-(dw * r))) := by
  obtain ⟨K, hK, hbound⟩ :=
    SubGaussianOffDiagonalHeat.uniform_bound p r dw q c C hdw hq hcv hCv hupper hr
  refine ⟨K, hK, ?_⟩
  intro Q hQ
  let : IsProbabilityMeasure Q := hQ
  intro ℱ B hadapt z R t hc hstart δ hδ v hsep
  have hE := BallExitKernel.measurable_before Q ℱ B hadapt z R t hc
  have hw : ∀ᵐ ω ∂Q.completion.restrict (BallExitKernel.before Q B z R t),
      BallExitKernel.weight Q p B z R t (ω, v) ≤
        ENNReal.ofReal (K * δ ^ (-(dw * r))) := by
    filter_upwards [BallExitSeparation.boundary_before Q ℱ B hadapt z R t hc hstart,
      ae_restrict_mem hE]
      with ω hb he
    have hu := BallExitSeparation.residual_pos Q B z R t ω he
    rw [BallExitKernel.weight, PositiveTimeHeat.zeroExtend_of_pos p
      (show 0 < (BallExitKernel.residual Q B z R t ω : ℝ) from hu)]
    exact ENNReal.ofReal_le_ofReal
      (hbound _ hδ _ hu (BallExitKernel.state Q B z R t ω) v
        (hsep.trans (BallExitSeparation.gap _ v z R hb)))
  calc
    _ ≤ ∫⁻ _ in BallExitKernel.before Q B z R t,
        ENNReal.ofReal (K * δ ^ (-(dw * r))) ∂Q.completion := lintegral_mono_ae hw
    _ = ENNReal.ofReal (K * δ ^ (-(dw * r))) *
        Q.completion (BallExitKernel.before Q B z R t) := by
      rw [lintegral_const, Measure.restrict_apply_univ]
    _ ≤ _ := by
      calc
        _ ≤ ENNReal.ofReal (K * δ ^ (-(dw * r))) * 1 :=
          mul_le_mul' le_rfl prob_le_one
        _ = _ := mul_one _

include hdw hq hcv hCv hupper in
/-- Actual small-time exit error retains the exponential gap factor and source constant order. -/
theorem small_time_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ (Q : Measure Ω), IsProbabilityMeasure Q →
      ∀ (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X), Adapted ℱ B →
      ∀ (z : X) (R : ℝ) (t : ℝ≥0), 0 < t →
      (∀ᵐ ω ∂Q, Continuous (fun s : ℝ≥0 ↦ B s ω)) →
      (∀ᵐ ω ∂Q, dist (B 0 ω) z < R) → ∀ δ > 0, ∀ v,
      δ ≤ R - dist v z → (t : ℝ) ≤ δ ^ dw →
        BallExitKernel.density Q p B z R t v ≤ ENNReal.ofReal
          (K * δ ^ (-(dw * r)) * Real.exp (-(c / 2) * (δ ^ dw / t) ^ q)) := by
  obtain ⟨K, hK, hbound⟩ :=
    SubGaussianOffDiagonalHeat.small_time_bound p r dw q c C hdw hq hcv hCv hupper
  refine ⟨K, hK, ?_⟩
  intro Q hQ
  let : IsProbabilityMeasure Q := hQ
  intro ℱ B hadapt z R t ht hc hstart δ hδ v hsep htime
  have hE := BallExitKernel.measurable_before Q ℱ B hadapt z R t hc
  have hw : ∀ᵐ ω ∂Q.completion.restrict (BallExitKernel.before Q B z R t),
      BallExitKernel.weight Q p B z R t (ω, v) ≤ ENNReal.ofReal
        (K * δ ^ (-(dw * r)) *
          Real.exp (-(c / 2) * (δ ^ dw / t) ^ q)) := by
    filter_upwards [BallExitSeparation.boundary_before Q ℱ B hadapt z R t hc hstart,
      ae_restrict_mem hE]
      with ω hb he
    have hu := BallExitSeparation.residual_pos Q B z R t ω he
    have hut : (BallExitKernel.residual Q B z R t ω : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast (show BallExitKernel.residual Q B z R t ω ≤ t from tsub_le_self)
    have hrat : δ ^ dw / (t : ℝ) ≤
        δ ^ dw / BallExitKernel.residual Q B z R t ω :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg hδ.le _) hu hut
    have hpow := Real.rpow_le_rpow (div_nonneg (Real.rpow_nonneg hδ.le _) ht.le) hrat hq.le
    have hexp := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hpow (neg_nonpos.mpr (half_pos hcv).le))
    rw [BallExitKernel.weight, PositiveTimeHeat.zeroExtend_of_pos p
      (show 0 < (BallExitKernel.residual Q B z R t ω : ℝ) from hu)]
    apply ENNReal.ofReal_le_ofReal
    exact (hbound _ hδ _ hu (BallExitKernel.state Q B z R t ω) v (hut.trans htime)
      (hsep.trans (BallExitSeparation.gap _ v z R hb))).trans (mul_le_mul_of_nonneg_left hexp
        (mul_nonneg hK.le (Real.rpow_nonneg hδ.le _)))
  calc
    _ ≤ ∫⁻ _ in BallExitKernel.before Q B z R t, ENNReal.ofReal
        (K * δ ^ (-(dw * r)) *
          Real.exp (-(c / 2) * (δ ^ dw / t) ^ q)) ∂Q.completion := lintegral_mono_ae hw
    _ = ENNReal.ofReal (K * δ ^ (-(dw * r)) *
          Real.exp (-(c / 2) * (δ ^ dw / t) ^ q)) *
        Q.completion (BallExitKernel.before Q B z R t) := by
      rw [lintegral_const, Measure.restrict_apply_univ]
    _ ≤ _ := by
      calc
        _ ≤ ENNReal.ofReal (K * δ ^ (-(dw * r)) *
          Real.exp (-(c / 2) * (δ ^ dw / t) ^ q)) * 1 :=
            mul_le_mul' le_rfl prob_le_one
        _ = _ := mul_one _

end BCCK.BallExitInteriorBound

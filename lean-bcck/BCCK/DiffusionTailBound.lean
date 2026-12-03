module

public import BCCK.HeatTailDilation
public import BCCK.SourceHeatKernelProperties

/-! # Original diffusion one-time displacement tails

The actual transition-density identity transfers the already proved original
heat-tail bound to the given starting laws and state process. This is a
one-time displacement event, not a path-supremum or killed-ball survival event.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace BCCK.DiffusionTailBound

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [MeasurableSpace Ω] (μ : Measure X) (p : ℝ → X → X → ℝ)
  (d : SourceHeatKernelProperties.TransitionData μ p Ω)

/-- The exact original starting-law displacement probability is the actual heat-row tail. -/
theorem probability_eq_tail (s : ℝ≥0) (hs : 0 < s) (z : X) (R : ℝ) :
    (d.law z).real {ω | R ≤ dist (d.path s ω) z} = HeatTailDilation.tail p μ s z R := by
  have he : {ω | R ≤ dist (d.path s ω) z} = d.path s ⁻¹' (Metric.ball z R)ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, mem_compl_iff, Metric.mem_ball, not_lt]
  rw [he]
  exact d.density s hs z (Metric.ball z R)ᶜ measurableSet_ball.compl

variable (r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hlower : ∀ t > 0, ∀ x y,
    c * t ^ (-r) * Real.exp (-(C * (dist x y ^ dw / t) ^ (1 / (dw - 1)))) ≤ p t x y)
  (hupper : ∀ t > 0, ∀ x y,
    p t x y ≤ C * t ^ (-r) * Real.exp (-(c * (dist x y ^ dw / t) ^ (1 / (dw - 1)))))
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)

include hdw hc hC hlower hupper hmass in
/-- The actual given diffusion satisfies the fixed structural exponential displacement bound. -/
theorem bound (s : ℝ≥0) (hs : 0 < s) (z : X) (R : ℝ) (hR : 0 < R) :
    (d.law z).real {ω | R ≤ dist (d.path s ω) z} ≤
      HeatTailDilation.prefactor r (1 / (dw - 1)) c C *
        Real.exp (-((c / 2) * (R ^ dw / s) ^ (1 / (dw - 1)))) := by
  rw [probability_eq_tail μ p d s hs z R]
  exact HeatTailDilation.tail_le p r dw c C hdw hc hC hlower hupper μ hmass R s hR hs z

include hdw hc hC hlower hupper hmass in
/-- Constants precede all original starting points and positive real times. -/
theorem source_bound : ∃ A : ℝ, 0 < A ∧ ∃ b : ℝ, 0 < b ∧
    ∀ z : X, ∀ s : ℝ, 0 < s → ∀ R : ℝ, s ^ (1 / dw) ≤ R →
      (d.law z).real {ω | R ≤ dist (d.path s.toNNReal ω) z} ≤
        A * Real.exp (-(b * (R ^ dw / s) ^ (1 / (dw - 1)))) := by
  refine ⟨HeatTailDilation.prefactor r (1 / (dw - 1)) c C,
    HeatTailDilation.prefactor_pos r hc hC, c / 2, half_pos hc, ?_⟩
  intro z s hs R hR
  have hR0 : 0 < R := (Real.rpow_pos_of_pos hs _).trans_le hR
  have hb := bound μ p d r dw c C hdw hc hC hlower hupper hmass
    s.toNNReal (Real.toNNReal_pos.mpr hs) z R hR0
  simpa only [Real.coe_toNNReal s hs.le] using hb

end BCCK.DiffusionTailBound

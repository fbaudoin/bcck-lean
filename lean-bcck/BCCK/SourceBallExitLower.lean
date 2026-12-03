module
public import BCCK.SourceBallSurvivalIteration
public import Mathlib.Algebra.Order.Floor.Ring

/-! # Actual source ball-exit lower bound at EVERY positive time

The original heat/density/state-SMP, a.e. continuous paths and Ahlfors data
DERIVE one-step return, actual future-path transport, completed-past iteration
and the final ceiling/logarithm estimate. Structural constants precede ALL
centers, radii and positive times. The final probability uses the SAME original
starting law and original first exit; no survival lower bound, path SMP,
canonical killed kernel or external killed-kernel theorem is assumed.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.SourceBallExitLower

/-- Exact ceiling/logarithm estimate for every geometric success parameter and nonnegative time. -/
theorem geometric_ceil (b s : ℝ) (hb : 0 < b) (hb1 : b < 1) (hs : 0 ≤ s) :
    b * Real.exp (Real.log b * s) ≤ b ^ (Nat.ceil s) := by
  have hlog : Real.log b < 0 := Real.log_neg hb hb1
  have hn : (Nat.ceil s : ℝ) ≤ s + 1 := (Nat.ceil_lt_add_one hs).le
  have ha := mul_le_mul_of_nonpos_left hn hlog.le
  calc
    _ = Real.exp (Real.log b * (s + 1)) := by
      rw [mul_add, mul_one, Real.exp_add, Real.exp_log hb]
      ring
    _ ≤ Real.exp (Real.log b * (Nat.ceil s : ℝ)) := Real.exp_le_exp.mpr ha
    _ = _ := by rw [← Real.rpow_def_of_pos hb, Real.rpow_natCast]

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [mΩ : MeasurableSpace Ω]
  (μ : Measure X) (p : ℝ → X → X → ℝ) (P : X → Measure Ω)
  [∀ x, IsProbabilityMeasure (P x)] (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X)
  (hadapt : Adapted ℱ B) (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
  (hc : ∀ x, ∀ᵐ ω ∂P x, Continuous (fun s : ℝ≥0 ↦ B s ω))
  (r dw c C : ℝ) (hdw : 1 < dw) (hcv : 0 < c) (hCv : 0 < C)
  (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ x, ∀ A : Set X, MeasurableSet A →
    (P x).real (B s ⁻¹' A) = ∫ v in A, p s x v ∂μ)
  (hlower : ∀ s > 0, ∀ x y,
    c * s ^ (-r) * Real.exp (-(C * (dist x y ^ dw / s) ^ (1 / (dw - 1)))) ≤ p s x y)
  (hupper : ∀ s > 0, ∀ x y,
    p s x y ≤ C * s ^ (-r) * Real.exp (-(c * (dist x y ^ dw / s) ^ (1 / (dw - 1)))))

  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hn : ∀ s > 0, ∀ x y, 0 ≤ p s x y)
  (dh cV CV : ℝ) (hcV : 0 < cV) (hr : 0 ≤ r) (hdim : dw * r = dh)
  (hvolL : ∀ z : X, ∀ s > 0, ENNReal.ofReal (cV * s ^ dh) ≤ μ (Metric.ball z s))
  (hvolU : ∀ z : X, ∀ s > 0, μ (Metric.ball z s) ≤ ENNReal.ofReal (CV * s ^ dh))


include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hn hcV hr hdim hvolL hvolU in
/-- Exact source eq:exit-LB on original nonnegative time, with structural constants first. -/
theorem source_bound :
    ∃ δ Cexit : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < Cexit ∧
      ∀ (z : X) (R : ℝ), 0 < R → ∀ t : ℝ≥0, 0 < t →
        δ * Real.exp (-Cexit * (t : ℝ) / R ^ dw) ≤
          (P z).real {ω | (t : WithTop ℝ≥0) < ContinuousBallExitTime.firstHit B z R ω} := by
  obtain ⟨a, b, ha, _ha1, hb, hb1, hiterate⟩ := SourceBallSurvivalIteration.lower_bound
    μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp hn
    dh cV CV hcV hr hdim hvolL hvolU
  have hlog : 0 < -Real.log b := neg_pos.mpr (Real.log_neg hb hb1)
  let Cexit := (-Real.log b) * a ^ (-dw)
  have hCexit : 0 < Cexit := mul_pos hlog (Real.rpow_pos_of_pos ha _)
  refine ⟨b, Cexit, hb, hb1, hCexit, ?_⟩
  intro z R hR t ht
  have hpower : 0 < (a * R) ^ dw := Real.rpow_pos_of_pos (mul_pos ha hR) _
  let h : ℝ≥0 := Real.toNNReal ((a * R) ^ dw)
  have hreal : (h : ℝ) = (a * R) ^ dw := Real.coe_toNNReal _ hpower.le
  let n := Nat.ceil ((t : ℝ) / (a * R) ^ dw)
  have htn : t ≤ n • h := by
    have hh : (t : ℝ) ≤ (n : ℝ) * (h : ℝ) := by
      rw [hreal]
      exact (div_le_iff₀ hpower).mp (Nat.le_ceil ((t : ℝ) / (a * R) ^ dw))
    rw [nsmul_eq_mul]
    exact_mod_cast hh
  have hsubset : BallSurvivalEvents.event (P z) B z R (a ^ 2 * R) (n • h) ⊆
      BallKilledLaw.survives (P z) B z R t := by
    intro ω hω
    exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr htn) hω.1
  have hexponent : -Cexit * (t : ℝ) / R ^ dw =
      Real.log b * ((t : ℝ) / (a * R) ^ dw) := by
    dsimp [Cexit]
    rw [Real.mul_rpow ha.le hR.le, Real.rpow_neg ha.le]
    field_simp
  calc
    _ = b * Real.exp (Real.log b * ((t : ℝ) / (a * R) ^ dw)) := by rw [hexponent]
    _ ≤ b ^ n := geometric_ceil b _ hb hb1 (div_nonneg ht.le hpower.le)
    _ ≤ (P z).completion.real (BallSurvivalEvents.event (P z) B z R (a ^ 2 * R) (n • h)) :=
      hiterate z R hR n
    _ ≤ (P z).completion.real (BallKilledLaw.survives (P z) B z R t) :=
      measureReal_mono hsubset
    _ = _ := rfl

include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp hn hcV hr hdim hvolL hvolU in
/-- Positive REAL-time source eq:exit-LB, without any target exit or killed-kernel premise. -/
theorem source_bound_real :
    ∃ δ Cexit : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < Cexit ∧
      ∀ (z : X) (R : ℝ), 0 < R → ∀ t : ℝ, 0 < t →
        δ * Real.exp (-Cexit * t / R ^ dw) ≤
          (P z).real {ω | (Real.toNNReal t : WithTop ℝ≥0) <
            ContinuousBallExitTime.firstHit B z R ω} := by
  obtain ⟨δ, Cexit, hδ, hδ1, hCexit, hbound⟩ := source_bound
    μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp hn
    dh cV CV hcV hr hdim hvolL hvolU
  refine ⟨δ, Cexit, hδ, hδ1, hCexit, ?_⟩
  intro z R hR t ht
  simpa only [Real.coe_toNNReal t ht.le] using
    hbound z R hR (Real.toNNReal t) (Real.toNNReal_pos.mpr ht)

end BCCK.SourceBallExitLower



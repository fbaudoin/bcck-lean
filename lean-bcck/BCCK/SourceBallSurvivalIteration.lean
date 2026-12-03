module

public import BCCK.SourceBallSquaredCoreReturn
public import BCCK.BallSurvivalIteration
public import BCCK.AhlforsSeparability

/-! # Actual source squared-core survival iteration with ALL intermediate bounds derived

The original heat/density/state-SMP and Ahlfors data derive positive structural
constants before ALL centers, radii and integers. Actual initial state, one-step
return, future-path transport and completed-past concatenation are proved and
composed. No target survival/return lower bound or path-SMP premise is supplied.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.SourceBallSurvivalIteration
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
/-- Source data derive the ORIGINAL n-step strict-survival AND squared-core-return estimate. -/
theorem lower_bound :
    ∃ a b : ℝ, 0 < a ∧ a ≤ 1 / 2 ∧ 0 < b ∧ b < 1 ∧
      ∀ (z : X) (R : ℝ), 0 < R → ∀ n : ℕ,
        b ^ n ≤ (P z).completion.real (BallSurvivalEvents.event (P z) B z R (a ^ 2 * R)
          (n • Real.toNNReal ((a * R) ^ dw))) := by
  by_cases hX : Nonempty X
  · obtain ⟨o⟩ := hX
    have : SigmaFinite μ := AhlforsMeasure.sigmaFinite o dh CV hvolU
    have : SecondCountableTopology X :=
      AhlforsSeparability.secondCountable_of_ahlfors o dh cV CV hcV hvolL hvolU
    obtain ⟨a, b, ha, ha1, hb, hb1, hstep⟩ := SourceBallSquaredCoreReturn.lower_bound
      μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper
      hp hn dh cV hcV hr hdim hvolL
    refine ⟨a, b, ha, ha1, hb, hb1, ?_⟩
    intro z R hR n
    let h : ℝ≥0 := Real.toNNReal ((a * R) ^ dw)
    have hh : 0 < h := Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos (mul_pos ha hR) _)
    have hρ : 0 < a ^ 2 * R := mul_pos (sq_pos_of_pos ha) hR
    have hρR : a ^ 2 * R ≤ R := by
      have ha2 : a ^ 2 ≤ 1 := by nlinarith
      exact (mul_le_mul_of_nonneg_right ha2 hR.le).trans_eq (one_mul R)
    have hstart : ∀ᵐ ω ∂P z, dist (B 0 ω) z < a ^ 2 * R :=
      SourceBallExitInterior.starts_inside μ p P ℱ B hadapt hsmp hc
        r dw c C hdw hcv hCv hlaw hlower hupper z z (a ^ 2 * R) (by simpa using hρ)
    have hreturn : ∀ y, dist y z < a ^ 2 * R →
        b ≤ (BallKilledLaw.law (P y) B z R h).real (Metric.ball z (a ^ 2 * R)) := by
      intro y hy
      have he := hstep z R hR y hy
      have hfin : BallKilledLaw.law (P y) B z R h (Metric.ball z (a ^ 2 * R)) ≠ ∞ :=
        ne_top_of_le_ne_top (by simp) ((measure_mono (subset_univ _)).trans
          (BallKilledLaw.mass_le_one (P y) ℱ B hadapt z R h))
      simpa only [ENNReal.toReal_ofReal hb.le, measureReal_def] using
        ENNReal.toReal_mono hfin he
    exact BallSurvivalIteration.iterate μ p P B
      (fun u ↦ (hadapt u).mono (ℱ.le u) le_rfl) hp hn hlaw ℱ hadapt hsmp
      z R (a ^ 2 * R) h hh hc b hb.le hreturn z hρR hstart n
  · refine ⟨1 / 2, 1 / 2, by norm_num, le_rfl, by norm_num, by norm_num, ?_⟩
    intro z
    exact False.elim (hX ⟨z⟩)

end BCCK.SourceBallSurvivalIteration

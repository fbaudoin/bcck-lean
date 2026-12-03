module

public import BCCK.BallKilledKernel
public import BCCK.CompletedBorelSurvivalTransport
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! # Genuine Chapman–Kolmogorov for the actual killed path kernels

Strict survival splits on adjacent continuous-time intervals. The derived bounded
Borel future-survival identity on the actual completed past yields genuine killed
integral composition. Finite Borel measure uniqueness then gives literal kernel CK.
No killed Markov property or canonical Dirichlet association is assumed.
-/

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology NNReal ENNReal Classical BoundedContinuousFunction
noncomputable section
namespace BCCK.BallKilledChapmanKolmogorov
variable {X Ω : Type*} [MetricSpace X]

theorem survives_add_iff (B : ℝ≥0 → Ω → X) (ω : Ω)
    (hc : Continuous (fun u ↦ B u ω)) (z : X) (R : ℝ) (T h : ℝ≥0) :
    ((T + h : ℝ≥0) : WithTop ℝ≥0) < ContinuousBallExitTime.firstHit B z R ω ↔
      (T : WithTop ℝ≥0) < ContinuousBallExitTime.firstHit B z R ω ∧
        ∀ u ≤ h, dist (B (T + u) ω) z < R := by
  rw [BallSurvivalPathLimit.survives_iff B ω hc z R (T + h),
    BallSurvivalPathLimit.survives_iff B ω hc z R T]
  constructor
  · intro hs
    exact ⟨fun u hu ↦ hs u (hu.trans le_self_add),
      fun u hu ↦ hs (T + u) (add_le_add le_rfl hu)⟩
  · rintro ⟨hp, hf⟩ u hu
    by_cases huT : u ≤ T
    · exact hp u huT
    · have hTu : T ≤ u := (lt_of_not_ge huT).le
      have hd : u - T ≤ h := (tsub_le_iff_right).mpr (by simpa only [add_comm] using hu)
      simpa only [add_tsub_cancel_of_le hTu] using hf (u - T) hd

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [mΩ : MeasurableSpace Ω]
  (μ : Measure X) (p : ℝ → X → X → ℝ)
  (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
  (B : ℝ≥0 → Ω → X) (hB : ∀ u, Measurable (B u))
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hn : ∀ s > 0, ∀ x y, 0 ≤ p s x y)
  (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ x, ∀ A : Set X, MeasurableSet A →
    (P x).real (B s ⁻¹' A) = ∫ v in A, p s x v ∂μ)
  (ℱ : Filtration ℝ≥0 mΩ) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
  (hc : ∀ x, ∀ᵐ ω ∂P x, Continuous (fun u : ℝ≥0 ↦ B u ω))
  (z : X) (R : ℝ) (h : ℝ≥0) (hh : 0 < h)

include hB hp hn hlaw hadapt hsmp hc hh in
theorem integral (f : X → ℝ) (hf : Measurable f) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ y, ‖f y‖ ≤ C) (x : X) (T : ℝ≥0) :
    (∫ v, f v ∂BallKilledLaw.law (P x) B z R (T + h)) =
      ∫ v, (∫ w, f w ∂BallKilledLaw.law (P v) B z R h)
        ∂BallKilledLaw.law (P x) B z R T := by
  let S := BallKilledLaw.survives (P x) B z R T
  let ST := BallKilledLaw.survives (P x) B z R (T + h)
  have hS := BallKilledLaw.measurable_survives (P x) ℱ B hadapt z R T (hc x)
  have hST := BallKilledLaw.measurable_survives (P x) ℱ B hadapt z R (T + h) (hc x)
  have hSp : MeasurableSet[CompletedBallExitTime.filtration (P x) ℱ T] S :=
    (CompletedBallExitTime.isStoppingTime (P x) B ℱ hadapt z z R (hc x)).measurableSet_gt T
  have he := CompletedBorelSurvivalTransport.setIntegral μ p P B hB hp hn hlaw
    ℱ hadapt hsmp z R h hh f hf C hC hb hc x T S hSp
  have hL : (∫ ω in S, BorelSurvivalIntegral.target B z R h T f
      (PAM.ProbabilityCompletion.forget (P x) ω) ∂(P x).completion) =
      ∫ v, f v ∂BallKilledLaw.law (P x) B z R (T + h) := by
    rw [BallKilledLaw.integral_law (P x) ℱ B hadapt z R (T + h) f hf,
      ← integral_indicator hS, ← integral_indicator hST]
    apply integral_congr_ae
    have hgood : ∀ᵐ ω : NullMeasurableSpace Ω (P x) ∂(P x).completion,
        Continuous (fun u ↦ B u (PAM.ProbabilityCompletion.forget (P x) ω)) := by
      change ∀ᵐ ω ∂P x, Continuous (fun u ↦ B u ω)
      exact hc x
    filter_upwards [hgood] with ω hω
    have hs := survives_add_iff B (PAM.ProbabilityCompletion.forget (P x) ω) hω z R T h
    simp only [Set.indicator_apply, BallKilledLaw.survives,
      Set.mem_ofPred_eq, BorelSurvivalIntegral.target, WithTop.coe_add]
    simp only [WithTop.coe_add] at hs
    split_ifs <;> first | rfl | (exfalso; tauto)
  have hm := BorelSurvivalMarkov.measurable_targetAverage μ p P B hB hp hn hlaw
    ℱ hadapt hsmp z R h hh f hf C hC hb hc
  have hR : (∫ v, (∫ w, f w ∂BallKilledLaw.law (P v) B z R h)
        ∂BallKilledLaw.law (P x) B z R T) =
      ∫ ω in S, BorelSurvivalMarkov.targetAverage P B z R h f
        (B T (PAM.ProbabilityCompletion.forget (P x) ω)) ∂(P x).completion := by
    have hav : (fun v ↦ ∫ w, f w ∂BallKilledLaw.law (P v) B z R h) =
        BorelSurvivalMarkov.targetAverage P B z R h f := by
      funext v
      exact (BorelKilledExpectation.integral_target (P v) ℱ B hadapt (hc v)
        z R h hh f hf C hC hb).symm
    rw [hav, BallKilledLaw.integral_law (P x) ℱ B hadapt z R T _ hm]
  exact hL.symm.trans (he.trans hR.symm)

include hB hp hn hlaw hadapt hsmp hc hh in
theorem kernel_comp (T : ℝ≥0) (hT : 0 < T) :
    BallKilledKernel.kernel μ p P B hB hp hn hlaw ℱ hadapt hsmp hc z R (T + h)
        (add_pos hT hh) =
      (BallKilledKernel.kernel μ p P B hB hp hn hlaw ℱ hadapt hsmp hc z R h hh) ∘ₖ
        (BallKilledKernel.kernel μ p P B hB hp hn hlaw ℱ hadapt hsmp hc z R T hT) := by
  apply Kernel.ext
  intro x
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let Kh := BallKilledKernel.kernel μ p P B hB hp hn hlaw ℱ hadapt hsmp hc z R h hh
  let KT := BallKilledKernel.kernel μ p P B hB hp hn hlaw ℱ hadapt hsmp hc z R T hT
  have hi : Integrable (fun y ↦ f y) ((Kh ∘ₖ KT) x) :=
    BoundedContinuousFunction.integrable ((Kh ∘ₖ KT) x) f
  rw [Kernel.integral_comp hi]
  exact integral μ p P B hB hp hn hlaw ℱ hadapt hsmp hc z R h hh
    f f.continuous.measurable ‖f‖ (norm_nonneg _) f.norm_coe_le_norm x T

end BCCK.BallKilledChapmanKolmogorov

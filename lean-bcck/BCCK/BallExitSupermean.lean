module
public import BCCK.StoppedSupermean
public import BCCK.StoppedRemainingTime
public import BCCK.BallExitSeparation
public import BCCK.BallKilledLaw

/-! The original bounded stopping comparison yields actual killed-law supermeans.
Boundary bounds concern true starting-law expectations at positive remaining times.
No source caloric supermean or exit-at-horizon nullness is an input. -/
@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace BCCK.BallExitSupermean
variable {X Ω : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [mΩ : MeasurableSpace Ω]

/-- The literal killed law satisfies both signed supermean comparisons, from actual
finite-stopping SMP and bounds on the true lateral boundary, including the horizon. -/
theorem comparison (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X) (hadapt : Adapted ℱ B)
    (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B) (x z : X) (R : ℝ)
    (hc : ∀ᵐ ω ∂P x, Continuous (fun s : ℝ≥0 ↦ B s ω))
    (hstart : ∀ᵐ ω ∂P x, dist (B 0 ω) z < R) (h : ℝ≥0)
    (f : X → ℝ) (hf : Continuous f) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, ‖f y‖ ≤ C)
    (μ : Measure X) (p : ℝ → X → X → ℝ)
    (hp : ContinuousOn (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2) {q | 0 < q.1})
    (hn : ∀ s > 0, ∀ y v, 0 ≤ p s y v)
    (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ y, ∀ A : Set X, MeasurableSet A →
      (P y).real (B s ⁻¹' A) = ∫ v in A, p s y v ∂μ)
    (m M : ℝ) (hlateral : ∀ s : ℝ≥0, 0 < s → s ≤ h → ∀ y, dist y z = R →
      m ≤ (∫ η, f (B s η) ∂P y) ∧ (∫ η, f (B s η) ∂P y) ≤ M)
    (horizon : ∀ y, dist y z = R → m ≤ f y ∧ f y ≤ M) :
    (∫ y, (f y - m) ∂BallKilledLaw.law (P x) B z R h) ≤
        (∫ ω, f (B h ω) ∂P x) - m ∧
      (∫ y, (M - f y) ∂BallKilledLaw.law (P x) B z R h) ≤
        M - ∫ ω, f (B h ω) ∂P x := by
  let Ωc := NullMeasurableSpace Ω (P x)
  let forget := PAM.ProbabilityCompletion.forget (P x)
  let S := BallKilledLaw.survives (P x) B z R h
  let A := BallExitKernel.before (P x) B z R h
  let σ := ContinuousBallExitTime.bounded B z R h
  let F : Ωc → ℝ := fun ω ↦ f (B h (forget ω))
  let G : Ωc → ℝ := fun ω ↦
    ∫ η, f (B (h - σ (forget ω)) η) ∂P (B (σ (forget ω)) (forget ω))
  have hS := BallKilledLaw.measurable_survives (P x) ℱ B hadapt z R h hc
  have hA := BallExitKernel.measurable_before (P x) ℱ B hadapt z R h hc
  have hAS : A ⊆ Sᶜ := by
    intro ω hω hs
    change ContinuousBallExitTime.firstHit B z R (forget ω) < (h : WithTop ℝ≥0) at hω
    change (h : WithTop ℝ≥0) < ContinuousBallExitTime.firstHit B z R (forget ω) at hs
    exact lt_asymm hω hs
  have hm : Measurable F := hf.measurable.comp
    (BallKilledLaw.measurable_horizon (P x) ℱ B hadapt h)
  have hi : Integrable F (P x).completion :=
    Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ (fun ω ↦ hb _))
  have hσ := CompletedBallExitTime.isStoppingTime_bounded (P x) B ℱ hadapt z z R h hc
  have hstop := StoppedRemainingTime.test_identity P ℱ B hsmp x hc σ hσ h
    (ContinuousBallExitTime.bounded_le B z R h) h f hf C hC hb μ p
    (fun s ↦ (hadapt s).mono (ℱ.le s) le_rfl) hp hn hlaw
  have hevent : {ω : Ωc | σ (forget ω) < h} = A := by
    ext ω
    exact BallExitHorizon.bounded_lt_iff B z R h (forget ω)
  dsimp only at hstop
  rw [hevent] at hstop
  have hlat : ∀ᵐ ω ∂(P x).completion.restrict A, m ≤ G ω ∧ G ω ≤ M := by
    filter_upwards [BallExitSeparation.boundary_before (P x) ℱ B hadapt z R h hc hstart,
      ae_restrict_mem hA] with ω hboundary hω
    have hpos : 0 < h - σ (forget ω) :=
      tsub_pos_iff_lt.mpr ((BallExitHorizon.bounded_lt_iff B z R h (forget ω)).mpr hω)
    exact hlateral _ hpos tsub_le_self _ hboundary
  have hgood : ∀ᵐ ω : Ωc ∂(P x).completion,
      Continuous (fun s : ℝ≥0 ↦ B s (forget ω)) ∧ dist (B 0 (forget ω)) z < R := by
    change ∀ᵐ ω ∂P x, Continuous (fun s : ℝ≥0 ↦ B s ω) ∧ dist (B 0 ω) z < R
    exact hc.and hstart
  have hhor : ∀ᵐ ω ∂(P x).completion.restrict (Sᶜ\A), m ≤ F ω ∧ F ω ≤ M := by
    filter_upwards [ae_restrict_of_ae hgood,
      ae_restrict_mem (hS.compl.diff hA)] with ω hg hω
    have heq : ContinuousBallExitTime.firstHit B z R (forget ω) = (h : WithTop ℝ≥0) := by
      apply le_antisymm
      · exact le_of_not_gt hω.1
      · exact le_of_not_gt hω.2
    exact horizon _ (BallExitHorizon.boundary B z R h (forget ω) hg.1 hg.2 heq)
  have hs := StoppedSupermean.comparison (P x).completion S A hS hA hAS F G hi
    hstop.2.1 hstop.2.2 m M (hlat.mono (fun _ hω ↦ hω.1))
      (hlat.mono (fun _ hω ↦ hω.2)) (hhor.mono (fun _ hω ↦ hω.1))
      (hhor.mono (fun _ hω ↦ hω.2))
  have htotal : (∫ ω, F ω ∂(P x).completion) = ∫ ω, f (B h ω) ∂P x :=
    PAM.ProbabilityCompletion.integral_eq (P x)
      (hf.measurable.comp ((hadapt h).mono (ℱ.le h) le_rfl)).aestronglyMeasurable
  rw [htotal] at hs
  rw [BallKilledLaw.integral_law (P x) ℱ B hadapt z R h
    (fun y ↦ f y - m) (by fun_prop),
    BallKilledLaw.integral_law (P x) ℱ B hadapt z R h
      (fun y ↦ M - f y) (by fun_prop)]
  exact hs

end BCCK.BallExitSupermean

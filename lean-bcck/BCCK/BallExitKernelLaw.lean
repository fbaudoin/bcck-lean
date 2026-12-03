module

public import BCCK.BallExitKernelPairing
public import BCCK.BallKilledLaw
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! # The extended exit measure is the ACTUAL original pre-exit horizon law

The proved random remaining-time identity and genuine nonnegative Fubini
identify bounded continuous nonnegative pairings. Finite-measure uniqueness
then identifies the original-law restriction itself, not merely its formal
candidate density. No killed-law or Hunt conclusion is an input.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.BallExitKernelLaw
variable {X Ω : Type*} [MetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [mΩ : MeasurableSpace Ω]

/-- The actual SAME-law pre-exit horizon distribution, before any density identification. -/
def law (Q : Measure Ω) (B : ℝ≥0 → Ω → X) (z : X) (R : ℝ) (t : ℝ≥0) : Measure X :=
  (Q.completion.restrict (BallExitKernel.before Q B z R t)).map
    (fun ω ↦ B t (PAM.ProbabilityCompletion.forget Q ω))

omit [SecondCountableTopology X] [BorelSpace X] in
/-- Actual original horizon measurability gives literal nonnegative restricted-law pairings. -/
theorem lintegral_law (Q : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → X) (hadapt : Adapted ℱ B) (z : X) (R : ℝ) (t : ℝ≥0)
    (g : X → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ v, g v ∂law Q B z R t) = ∫⁻ ω in BallExitKernel.before Q B z R t,
      g (B t (PAM.ProbabilityCompletion.forget Q ω)) ∂Q.completion :=
  lintegral_map hg (BallKilledLaw.measurable_horizon Q ℱ B hadapt t)

variable (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
  (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B) (x z : X) (R : ℝ) (t : ℝ≥0)
  (hc : ∀ᵐ ω ∂P x, Continuous (fun s : ℝ≥0 ↦ B s ω))
  (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hn : ∀ s > 0, ∀ y v, 0 ≤ p s y v)
  (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ y, ∀ A : Set X, MeasurableSet A →
    (P y).real (B s ⁻¹' A) = ∫ v in A, p s y v ∂μ)

include hadapt hsmp hc hp hn hlaw in
/-- Actual source SMP and nonnegative Fubini identify ORIGINAL pre-exit continuous pairings. -/
theorem continuous_pairing (f : X → ℝ) (hf : Continuous f) (hfn : ∀ v, 0 ≤ f v)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ v, ‖f v‖ ≤ C) :
    (∫⁻ v, ENNReal.ofReal (f v) ∂BallExitKernel.measure μ (P x) p B z R t) =
      ∫⁻ ω in BallExitKernel.before (P x) B z R t,
        ENNReal.ofReal (f (B t (PAM.ProbabilityCompletion.forget (P x) ω))) ∂(P x).completion := by
  let Q := P x
  let E := BallExitKernel.before Q B z R t
  let I : NullMeasurableSpace Ω Q → ℝ := fun ω ↦
    ∫ v, p (BallExitKernel.residual Q B z R t ω) (BallExitKernel.state Q B z R t ω) v * f v ∂μ
  have hm := BallExitContribution.test_identity P ℱ B hadapt hsmp x z R hc t f hf C hC hb
    μ p hp hn hlaw
  have hiI : IntegrableOn I E Q.completion := hm.2.1
  have hE := BallExitKernel.measurable_before Q ℱ B hadapt z R t hc
  have hinner : (fun ω : NullMeasurableSpace Ω Q ↦ ∫⁻ v,
      BallExitKernel.weight Q p B z R t (ω, v) * ENNReal.ofReal (f v) ∂μ)
      =ᵐ[Q.completion.restrict E] (fun ω ↦ ENNReal.ofReal (I ω)) := by
    filter_upwards [ae_restrict_mem hE] with ω hω
    have hu : 0 < BallExitKernel.residual Q B z R t ω :=
      tsub_pos_iff_lt.mpr ((BallExitHorizon.bounded_lt_iff B z R t _).mpr hω)
    have hmass : (∫ v, p (BallExitKernel.residual Q B z R t ω)
        (BallExitKernel.state Q B z R t ω) v ∂μ) = 1 :=
      HeatTransitionExpectation.row_mass μ (P (BallExitKernel.state Q B z R t ω))
        (B (BallExitKernel.residual Q B z R t ω)) (p (BallExitKernel.residual Q B z R t ω))
        (BallExitKernel.state Q B z R t ω) (hlaw _ hu _)
    have hir : Integrable (p (BallExitKernel.residual Q B z R t ω)
        (BallExitKernel.state Q B z R t ω)) μ := by
      apply Integrable.of_integral_ne_zero
      rw [hmass]
      norm_num
    have hif := hir.mul_bdd hf.measurable.aestronglyMeasurable (Eventually.of_forall hb)
    have hconv := ofReal_integral_eq_lintegral_ofReal hif
      (Eventually.of_forall (fun v ↦ mul_nonneg (hn _ hu _ v) (hfn v)))
    calc
      _ = ∫⁻ v, ENNReal.ofReal (p (BallExitKernel.residual Q B z R t ω)
          (BallExitKernel.state Q B z R t ω) v * f v) ∂μ := by
        apply lintegral_congr
        intro v
        rw [BallExitKernel.weight, PositiveTimeHeat.zeroExtend_of_pos p
          (show 0 < (BallExitKernel.residual Q B z R t ω : ℝ) from hu)]
        exact (ENNReal.ofReal_mul (hn _ hu (BallExitKernel.state Q B z R t ω) v)).symm
      _ = _ := hconv.symm
  have hnI : ∀ᵐ ω ∂Q.completion.restrict E, 0 ≤ I ω := by
    filter_upwards [ae_restrict_mem hE] with ω hω
    have hu : 0 < BallExitKernel.residual Q B z R t ω :=
      tsub_pos_iff_lt.mpr ((BallExitHorizon.bounded_lt_iff B z R t _).mpr hω)
    exact integral_nonneg (fun v ↦ mul_nonneg (hn _ hu _ v) (hfn v))
  calc
    _ = ∫⁻ ω in E, (∫⁻ v, BallExitKernel.weight Q p B z R t (ω, v) *
        ENNReal.ofReal (f v) ∂μ) ∂Q.completion :=
      BallExitKernelPairing.lintegral μ Q ℱ B hadapt z R t hc p hp _ hf.measurable.ennreal_ofReal
    _ = ∫⁻ ω in E, ENNReal.ofReal (I ω) ∂Q.completion := lintegral_congr_ae hinner
    _ = ENNReal.ofReal (∫ ω in E, I ω ∂Q.completion) :=
      (ofReal_integral_eq_lintegral_ofReal hiI hnI).symm
    _ = ENNReal.ofReal (∫ ω in E, f (B t (PAM.ProbabilityCompletion.forget Q ω)) ∂Q.completion) :=
      congrArg ENNReal.ofReal hm.2.2.symm
    _ = _ := ofReal_integral_eq_lintegral_ofReal hm.1 (Eventually.of_forall (fun ω ↦ hfn _))

include hadapt hsmp hc hp hn hlaw in
/-- Finite-measure uniqueness identifies the original pre-exit law with its actual exit density. -/
theorem source_eq : BallExitKernel.measure μ (P x) p B z R t = law (P x) B z R t := by
  have hmass := BallExitKernel.source_mass_finite P ℱ B hadapt x z R t hc μ p hp hn hlaw
  let : IsFiniteMeasure (BallExitKernel.measure μ (P x) p B z R t) :=
    ⟨by rw [BallExitKernel.measure_univ]; exact hmass.2.1.trans_lt (by norm_num)⟩
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro f
  have hf : Continuous (fun v : X ↦ (f v : ℝ)) := NNReal.continuous_coe.comp f.continuous
  have hb : ∀ v, ‖(f v : ℝ)‖ ≤ (nndist f 0 : ℝ) := by
    intro v
    calc
      ‖(f v : ℝ)‖ = (f v : ℝ) := Real.norm_of_nonneg (f v).property
      _ ≤ _ := by exact_mod_cast BoundedContinuousFunction.NNReal.upper_bound f v
  have he := continuous_pairing P ℱ B hadapt hsmp x z R t hc μ p hp hn hlaw
    (fun v ↦ (f v : ℝ)) hf (fun v ↦ (f v).property) (nndist f 0) (nndist f 0).property hb
  have hL := lintegral_law (P x) ℱ B hadapt z R t (fun v ↦ (f v : ℝ≥0∞))
    (measurable_coe_nnreal_ennreal.comp f.continuous.measurable)
  calc
    _ = ∫⁻ ω in BallExitKernel.before (P x) B z R t,
        (f (B t (PAM.ProbabilityCompletion.forget (P x) ω)) : ℝ≥0∞) ∂(P x).completion := by
      simpa only [ENNReal.ofReal_coe_nnreal] using he
    _ = _ := hL.symm

end BCCK.BallExitKernelLaw

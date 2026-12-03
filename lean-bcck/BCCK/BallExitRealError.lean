module

public import BCCK.SourceBallExitInterior

/-! # Literal real exit error after genuine extended finiteness

The sample is the actual original heat kernel at the actual positive remaining
exit time. Its real integrability is proved from the actual extended density;
the original-source adapter derives that finiteness at every interior endpoint.
No exterior real-error assertion or canonical killed-kernel claim is made.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.BallExitRealError
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mΩ : MeasurableSpace Ω]
  (Q : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X)
  (hadapt : Adapted ℱ B) (z : X) (R : ℝ) (t : ℝ≥0)
  (hc : ∀ᵐ ω ∂Q, Continuous (fun s : ℝ≥0 ↦ B s ω))
  (p : ℝ → X → X → ℝ)
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hn : ∀ s > 0, ∀ x y, 0 ≤ p s x y)

/-- Actual original heat sample on the strict pre-horizon exit event. -/
def value (v : X) (ω : NullMeasurableSpace Ω Q) : ℝ :=
  p (BallExitKernel.residual Q B z R t ω) (BallExitKernel.state Q B z R t ω) v

include hadapt hc in
omit [SecondCountableTopology X] in
/-- The prescribed measurable zero extension agrees with the literal sample on the exit event. -/
theorem value_ae_eq (v : X) :
    (fun ω ↦ PositiveTimeHeat.zeroExtend p (BallExitKernel.residual Q B z R t ω)
      (BallExitKernel.state Q B z R t ω) v) =ᵐ[
        Q.completion.restrict (BallExitKernel.before Q B z R t)] value Q B z R t p v := by
  filter_upwards [ae_restrict_mem
    (BallExitKernel.measurable_before Q ℱ B hadapt z R t hc)] with ω hω
  exact PositiveTimeHeat.zeroExtend_of_pos p
    (show 0 < (BallExitKernel.residual Q B z R t ω : ℝ) from
      BallExitSeparation.residual_pos Q B z R t ω hω) _ _

include hadapt hc hn in
omit [SecondCountableTopology X] in
/-- The literal sample is nonnegative under the actual restricted completed law. -/
theorem value_nonneg (v : X) :
    0 ≤ᵐ[Q.completion.restrict (BallExitKernel.before Q B z R t)] value Q B z R t p v := by
  filter_upwards [ae_restrict_mem
    (BallExitKernel.measurable_before Q ℱ B hadapt z R t hc)] with ω hω
  exact hn _ (BallExitSeparation.residual_pos Q B z R t ω hω) _ _

include hadapt hc hp hn in
/-- Extended finiteness proves genuine integrability before any real error is used. -/
theorem integrable_of_finite (v : X)
    (hv : BallExitKernel.density Q p B z R t v < ∞) :
    Integrable (value Q B z R t p v)
      (Q.completion.restrict (BallExitKernel.before Q B z R t)) := by
  have hm : Measurable (fun ω : NullMeasurableSpace Ω Q ↦
      PositiveTimeHeat.zeroExtend p (BallExitKernel.residual Q B z R t ω)
        (BallExitKernel.state Q B z R t ω) v) :=
    (PositiveTimeHeat.measurable p hp).comp
    ((measurable_coe_nnreal_real.comp
      (BallExitKernel.measurable_residual Q ℱ B hadapt z R t hc)).prodMk
        ((BallExitKernel.measurable_state Q ℱ B hadapt z R t hc).prodMk measurable_const))
  have he := value_ae_eq Q ℱ B hadapt z R t hc p v
  refine ⟨hm.aestronglyMeasurable.restrict.congr he, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (value_nonneg Q ℱ B hadapt z R t hc p hn v)]
  exact (lintegral_congr_ae (he.fun_comp ENNReal.ofReal)).symm ▸ hv

include hadapt hc hp hn in
/-- The finite extended error equals the nonnegative real integral of the ORIGINAL heat sample. -/
theorem ofReal_integral (v : X) (hv : BallExitKernel.density Q p B z R t v < ∞) :
    ENNReal.ofReal (∫ ω in BallExitKernel.before Q B z R t,
      value Q B z R t p v ω ∂Q.completion) = BallExitKernel.density Q p B z R t v := by
  rw [ofReal_integral_eq_lintegral_ofReal
    (integrable_of_finite Q ℱ B hadapt z R t hc p hp hn v hv)
    (value_nonneg Q ℱ B hadapt z R t hc p hn v)]
  exact lintegral_congr_ae ((value_ae_eq Q ℱ B hadapt z R t hc p v).symm.fun_comp
    ENNReal.ofReal)

section OriginalSource
variable (μ : Measure X) (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
  (hpaths : ∀ x, ∀ᵐ ω ∂P x, Continuous (fun s : ℝ≥0 ↦ B s ω))
  (r dw c C : ℝ) (hr : 0 ≤ r) (hdw : 1 < dw) (hcv : 0 < c) (hCv : 0 < C)
  (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ x, ∀ A : Set X, MeasurableSet A →
    (P x).real (B s ⁻¹' A) = ∫ v in A, p s x v ∂μ)
  (hlower : ∀ s > 0, ∀ x y,
    c * s ^ (-r) * Real.exp (-(C * (dist x y ^ dw / s) ^ (1 / (dw - 1)))) ≤ p s x y)
  (hupper : ∀ s > 0, ∀ x y,
    p s x y ≤ C * s ^ (-r) * Real.exp (-(c * (dist x y ^ dw / s) ^ (1 / (dw - 1)))))

include hadapt hp hn hsmp hpaths hr hdw hcv hCv hlaw hlower hupper in
/-- Original-source interior real integrability is DERIVED, with no finite-error premise. -/
theorem source_integrable (x v : X) (hx : dist x z < R) (hv : dist v z < R) :
    Integrable (value (P x) B z R t p v)
      ((P x).completion.restrict (BallExitKernel.before (P x) B z R t)) := by
  have hf := SourceBallExitInterior.finite_inside μ p P ℱ B hadapt hsmp hpaths
    r dw c C hdw hcv hCv hlaw hlower hupper hr x z R t v hx hv
  exact integrable_of_finite (P x) ℱ B hadapt z R t (hpaths x) p hp hn v hf

include hadapt hp hn hsmp hpaths hr hdw hcv hCv hlaw hlower hupper in
/-- Literal original-source real error agrees with the genuine extended density inside the ball. -/
theorem source_ofReal_integral (x v : X) (hx : dist x z < R) (hv : dist v z < R) :
    ENNReal.ofReal (∫ ω in BallExitKernel.before (P x) B z R t,
      value (P x) B z R t p v ω ∂(P x).completion) =
        BallExitKernel.density (P x) p B z R t v := by
  have hf := SourceBallExitInterior.finite_inside μ p P ℱ B hadapt hsmp hpaths
    r dw c C hdw hcv hCv hlaw hlower hupper hr x z R t v hx hv
  exact ofReal_integral (P x) ℱ B hadapt z R t (hpaths x) p hp hn v hf

end OriginalSource
end BCCK.BallExitRealError

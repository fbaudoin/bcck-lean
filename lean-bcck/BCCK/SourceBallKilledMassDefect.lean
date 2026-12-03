module
public import BCCK.SourceBallHunt
public import BCCK.SourceBallExitInterior
/-!
# Actual killed mass defect controlled by the original interior Hunt error

The probability measure's mass outside an interior test set and the genuine
nonnegative exit measure bound the lost killed mass. The original-source
adapter derives the Hunt identity and the structural error bound; neither
conclusion is supplied. Exit at the exact horizon remains included in the lost
mass. No real integral is substituted for an extended exit density.
-/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace BCCK.KilledMassDefect
variable {X : Type*} [MeasurableSpace X]

/-- A genuine interior measure decomposition controls the entire lost mass. -/
theorem defect_le (H K D : Measure X) [IsProbabilityMeasure H]
    (U A : Set X) (hA : MeasurableSet A) (hAU : A ⊆ U)
    (hH : H.restrict U = K + D.restrict U) :
    1 - K univ ≤ H Aᶜ + D A := by
  have hid : H A = K A + D A := by
    have hh := congrArg (fun M : Measure X ↦ M A) hH
    simpa only [Measure.restrict_apply hA, inter_eq_left.mpr hAU,
      add_apply] using hh
  apply tsub_le_iff_right.mpr
  calc
    1 = H A + H Aᶜ := by rw [measure_add_measure_compl hA, measure_univ]
    _ = K A + D A + H Aᶜ := by rw [hid]
    _ ≤ K univ + D A + H Aᶜ :=
      add_le_add (add_le_add (measure_mono (μ := K) (subset_univ A)) le_rfl) le_rfl
    _ = H Aᶜ + D A + K univ := by ac_rfl

/-- An actual extended exit density bound controls its interior contribution. -/
theorem defect_le_density (H K μ : Measure X) [IsProbabilityMeasure H]
    (d : X → ℝ≥0∞) (U A : Set X) (hA : MeasurableSet A) (hAU : A ⊆ U)
    (hH : H.restrict U = K + (μ.withDensity d).restrict U)
    (M : ℝ≥0∞) (hM : ∀ v ∈ A, d v ≤ M) :
    1 - K univ ≤ H Aᶜ + M * μ A := by
  apply (defect_le H K (μ.withDensity d) U A hA hAU hH).trans
  refine add_le_add le_rfl ?_
  rw [withDensity_apply _ hA]
  calc
    _ ≤ ∫⁻ _ in A, M ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hA] with v hv
      exact hM v hv
    _ = M * μ A := by rw [lintegral_const, Measure.restrict_apply_univ]

end BCCK.KilledMassDefect

open Filter
open scoped NNReal Topology
noncomputable section
namespace BCCK.SourceBallKilledMassDefect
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

variable [SecondCountableTopology X] [SFinite μ]
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})

include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper hp in
/-- One structural constant precedes all original starts, balls, times and interior test sets. -/
theorem small_time_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ (x z : X) (R : ℝ) (t : ℝ≥0), 0 < t → ∀ δ > 0,
      ∀ A : Set X, MeasurableSet A → dist x z < R →
      (∀ v ∈ A, δ ≤ R - dist v z) → (t : ℝ) ≤ δ ^ dw →
      1 - BallKilledLaw.law (P x) B z R t univ ≤
        HeatL2Operator.rowMeasure μ (p t) x Aᶜ +
          ENNReal.ofReal (K * δ ^ (-(dw * r)) *
            Real.exp (-(c / 2) * (δ ^ dw / t) ^ (1 / (dw - 1)))) * μ A := by
  obtain ⟨K,hK,hbound⟩ := SourceBallExitInterior.small_time_bound μ p P ℱ B hadapt hsmp hc
    r dw c C hdw hcv hCv hlaw hlower hupper
  refine ⟨K,hK,?_⟩
  intro x z R t ht δ hδ A hA hx hgap htime
  have hinside : A ⊆ Metric.ball z R := by
    intro v hv
    change dist v z < R
    linarith [hgap v hv]
  have hn : ∀ s > 0, ∀ y v, 0 ≤ p s y v := by
    intro s hs y v
    exact (mul_nonneg (mul_nonneg hcv.le (Real.rpow_nonneg hs.le _))
      (Real.exp_pos _).le).trans (hlower s hs y v)
  have hm : ∀ y, ∫ v, p t y v ∂μ = 1 := by
    intro y
    exact HeatTransitionExpectation.row_mass μ (P y) (B t) (p t) y (hlaw t ht y)
  let : IsProbabilityMeasure (HeatL2Operator.rowMeasure μ (p t) x) :=
    HeatL2Operator.row_probability μ (p t) (hn t ht) hm x
  exact KilledMassDefect.defect_le_density (HeatL2Operator.rowMeasure μ (p t) x)
    (BallKilledLaw.law (P x) B z R t) μ (BallExitKernel.density (P x) p B z R t)
    (Metric.ball z R) A hA hinside
    (SourceBallHunt.source_measure_identity P ℱ B hadapt hsmp x z R t ht (hc x)
      μ p hp hn hlaw r dw c C hdw hcv hCv hlower hupper hx)
    _ (fun v hv ↦ hbound x z R t ht δ hδ v hx (hgap v hv) htime)
end BCCK.SourceBallKilledMassDefect

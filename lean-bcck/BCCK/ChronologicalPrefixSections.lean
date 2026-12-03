module

public import BCCK.ChronologicalPrefixSmoothing
public import BCCK.GivenSpatialTimeSections
public import BCCK.L2SectionLimit

/-! # Exact original spatial reader of prior-smoothed predictable coefficients -/

@[expose] public section
open MeasureTheory UniformSpace Set
open scoped ENNReal NNReal TensorProduct
noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.ChronologicalPrefixSections

variable {X H Ω : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (J : H →ₗᵢ[ℝ] Lp ℝ 2 μ) [MeasurableSpace Ω] {P : Measure Ω}
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H)) (S : H →L[ℝ] H)

local notation "K" => GivenChronologicalCreation.Kernel D basis
local notation "V" => GivenChronologicalRows.Value D basis
local notation "Time" => PAM.HilbertStepEnergy.timeMeasure
local notation "L" => GivenChronologicalRows.row D basis
local notation "F" => ChronologicalSpatialContraction.kernel S D basis
local notation "G" => ChronologicalPrefixSmoothing.kernel S D basis
local notation "C" => ChronologicalPrefixSmoothing.priorValue S D basis

omit [SigmaFinite μ] in
/-- The prior map acts sectionwise while the last spatial coordinate stays unchanged. -/
theorem sections_priorValue (n : ℕ) (w : V n) :
    IsometricSpatialPriorRows.sections μ J (C n w) =
      (F n).compLpL 2 μ (IsometricSpatialPriorRows.sections μ J w) := by
  refine Completion.induction_on w
    (isClosed_eq ((IsometricSpatialPriorRows.sections μ J).continuous.comp (C n).continuous)
      (((F n).compLpL 2 μ).continuous.comp (IsometricSpatialPriorRows.sections μ J).continuous)) ?_
  intro a
  induction a using TensorProduct.inductionOn with
  | tmul v h =>
    change IsometricSpatialPriorRows.sections μ J (C n ((v ⊗ₜ[ℝ] h : H ⊗[ℝ] K n) : V n)) =
        (F n).compLpL 2 μ (IsometricSpatialPriorRows.sections μ J
          ((v ⊗ₜ[ℝ] h : H ⊗[ℝ] K n) : V n))
    have ht := ChronologicalPrefixSmoothing.priorValue_tmul S D basis n v h
    have h1 := IsometricSpatialPriorRows.sections_tmul μ J v (F n h)
    have h2 := IsometricSpatialPriorRows.sections_tmul μ J v h
    refine (congrArg (IsometricSpatialPriorRows.sections μ J) ht).trans
      (h1.trans (Eq.trans ?_ (congrArg ((F n).compLpL 2 μ) h2).symm))
    apply Lp.ext
    filter_upwards [PAM.ScalarTensorLp.row_ae_eq μ (F n h) (J v),
      PAM.ScalarTensorLp.row_ae_eq μ h (J v),
      ContinuousLinearMap.coeFn_compLpL (F n) (PAM.ScalarTensorLp.row μ h (J v))]
      with x hF hh hx
    exact hF.trans ((map_smul (F n) ((J v) x) h).symm.trans
      ((congrArg (F n) hh).symm.trans hx.symm))
  | add a b ha hb =>
    simpa only [Completion.coe_add, map_add] using congrArg₂ (· + ·) ha hb

variable [P.IsComplete]

/-- The actual original predictable coefficient retains the unmodified prior spatial section. -/
theorem original_sections (n : ℕ) (h : K (n + 1)) :
    ∀ᵐ t ∂Time, ∀ᵐ z ∂μ,
      GivenSpatialTimeSections.lift μ J D basis n h (t,z) =
        GivenChronologicalCreation.orderedIntegral D basis n
          (IsometricSpatialPriorRows.sections μ J (L n h t) z) := by
  filter_upwards [GivenSpatialTimeSections.lift_sections μ J D basis n h] with t hlt
  filter_upwards [hlt, IsometricRandomization.Original.sections μ J D basis n (L n h t)]
    with z hz hs
  exact Lp.ext (hz.trans hs)

/-- The actual prior-smoothed coefficient has exactly the last section of the original
heat tensor, with its chronological prior transformed before applying the same noise integral. -/
theorem lift_sections (n : ℕ) (h : K (n + 1)) :
    ∀ᵐ t ∂Time, ∀ᵐ z ∂μ,
      GivenSpatialTimeSections.lift μ J D basis n (G n h) (t,z) =
        GivenChronologicalCreation.orderedIntegral D basis n
          (F n (IsometricSpatialPriorRows.sections μ J (L n h t) z)) := by
  have hrow : ∀ᵐ t ∂Time, L n (G n h) t = C n (L n h t) := by
    rw [ChronologicalPrefixSmoothing.row_kernel S D basis n h]
    exact ContinuousLinearMap.coeFn_compLpL (C n) (L n h)
  filter_upwards [GivenSpatialTimeSections.lift_sections μ J D basis n (G n h), hrow]
    with t hlt ht
  have hs := IsometricRandomization.Original.sections μ J D basis n (L n (G n h) t)
  have hc : ∀ᵐ z ∂μ,
      IsometricSpatialPriorRows.sections μ J (L n (G n h) t) z =
        F n (IsometricSpatialPriorRows.sections μ J (L n h t) z) := by
    rw [ht, sections_priorValue μ J D basis S n]
    exact ContinuousLinearMap.coeFn_compLpL (F n) _
  filter_upwards [hlt, hs, hc] with z hz hs hc
  apply Lp.ext
  exact hz.trans (hc ▸ hs)

end BCCK.ChronologicalPrefixSections

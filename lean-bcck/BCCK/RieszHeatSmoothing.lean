module

public import BCCK.RieszSobolevHeat
public import BCCK.SourceHeatKernelProperties
public import BCCK.TemporalContractionLift
public import BCCK.TensorContractionPower

/-! # Genuine all-order smoothing on the original completed Riesz noise space

The already constructed heat contraction on the FULL covariance-null Sobolev
completion is lifted to the actual temporal space and every symmetric Hilbert
tensor power. Original L² heat agrees with the given source semigroup, so its
proved orbit continuity supplies the completed-space C0 property; no extra C0
premise or separate spatial realization is introduced. Zero is the actual
identity, without a pointwise time-zero heat density or covariance diagonal.
-/

@[expose] public section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace BCCK.RieszHeatSmoothing
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (γ : ℝ) (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
local notation "H" => RieszSobolev.Sobolev μ γ p k.measurable
local notation "T" => TemporalNoise.Space H
local notation "S" => RieszSobolevHeat.operator μ γ p k.measurable k.nonneg k.mass
  k.symmetric k.chapman r C hu
local notation "J" => RieszSobolev.realization μ γ p k.measurable

/-- The actual original heat evolution equals the SAME given source operator at all NNReal times. -/
theorem evolution_eq_original (t : ℝ≥0) :
    HeatL2Decay.evolution μ p k.measurable k.nonneg k.mass k.symmetric r C hu t = s.operator t := by
  by_cases ht : 0 < t
  · rw [HeatL2Decay.evolution_of_pos μ p k.measurable k.nonneg k.mass k.symmetric r C hu
      (NNReal.coe_pos.mpr ht)]
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    exact (HeatL2Operator.atTime_ae μ p k.measurable k.nonneg k.mass k.symmetric r C hu
      t (NNReal.coe_pos.mpr ht) v).trans (s.kernel t ht v).symm
  · have he : t = 0 := le_antisymm (not_lt.mp ht) zero_le
    rw [he,NNReal.coe_zero,HeatL2Decay.evolution_zero,s.zero]

include s in
/-- Original semigroup C0 discharges continuity on the SAME full Riesz completion. -/
theorem continuous_spatial (u : H) : Continuous (fun t : ℝ≥0 ↦ S t u) := by
  apply RieszSobolevHeat.continuous_orbit μ γ p k.measurable k.nonneg k.mass k.symmetric
    k.chapman r C hu
  intro v
  have he : (fun t : ℝ≥0 ↦ HeatL2Decay.evolution μ p k.measurable k.nonneg k.mass
      k.symmetric r C hu t v) = (fun t : ℝ≥0 ↦ s.operator t v) :=
    funext (fun t ↦ congrArg (fun L ↦ L v) (evolution_eq_original μ p k s r C hu t))
  rw [he]
  exact s.continuous v

/-- The actual original completed-Riesz heat operator, lifted to positive-time L². -/
def temporal (t : ℝ≥0) : T →L[ℝ] T := TemporalContractionLift.operator (S t)

/-- The temporal operator is a genuine contraction on the full original noise space. -/
theorem norm_temporal_le (t : ℝ≥0) : ‖temporal μ γ p k r C hu t‖ ≤ 1 :=
  (TemporalContractionLift.norm_operator_le _).trans
    (RieszSobolevHeat.norm_operator_le μ γ p k.measurable k.nonneg k.mass k.symmetric
      k.chapman r C hu t)

/-- Actual time zero is the identity on the original completed temporal space. -/
theorem temporal_zero : temporal μ γ p k r C hu 0 = ContinuousLinearMap.id ℝ T := by
  rw [temporal,NNReal.coe_zero,RieszSobolevHeat.operator_zero,TemporalContractionLift.operator_id]

include s in
/-- Every original temporal orbit is strongly continuous, with source C0 derived above. -/
theorem continuous_temporal (u : T) : Continuous (fun t ↦ temporal μ γ p k r C hu t u) :=
  TemporalContractionLift.continuous_orbit (fun t : ℝ≥0 ↦ S t)
    (fun t ↦ RieszSobolevHeat.norm_operator_le μ γ p k.measurable k.nonneg k.mass k.symmetric
      k.chapman r C hu t) (continuous_spatial μ γ p k s r C hu) u

/-- Slotwise original-Riesz heat on the genuine completed symmetric tensor power. -/
def symmetric (t : ℝ≥0) (n : ℕ) : PAM.OrderedWienerTensor.SymmetricPower T n →L[ℝ]
    PAM.OrderedWienerTensor.SymmetricPower T n :=
  TensorContractionPower.symmetric (temporal μ γ p k r C hu t) n

/-- Every completed symmetric degree is contractive, including degree zero. -/
theorem norm_symmetric_le (t : ℝ≥0) (n : ℕ) : ‖symmetric μ γ p k r C hu t n‖ ≤ 1 :=
  TensorContractionPower.norm_symmetric_le _ (norm_temporal_le μ γ p k r C hu t) n

include s in
/-- Every completed symmetric orbit is strongly continuous in its original norm. -/
theorem continuous_symmetric (n : ℕ) (u : PAM.OrderedWienerTensor.SymmetricPower T n) :
    Continuous (fun t ↦ symmetric μ γ p k r C hu t n u) :=
  (TensorContractionPower.continuous_orbit (temporal μ γ p k r C hu)
    (norm_temporal_le μ γ p k r C hu) (continuous_temporal μ γ p k s r C hu) n u.val).subtype_mk _

/-- Time zero is the actual identity in every completed symmetric degree. -/
theorem symmetric_zero (n : ℕ) : symmetric μ γ p k r C hu 0 n =
    ContinuousLinearMap.id ℝ _ := by
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  change TensorContractionPower.operator (temporal μ γ p k r C hu 0) n u.val = u.val
  rw [temporal_zero,TensorContractionPower.operator_id,ContinuousLinearMap.id_apply]
end BCCK.RieszHeatSmoothing

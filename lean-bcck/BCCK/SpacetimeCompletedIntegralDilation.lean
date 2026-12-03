module
public import BCCK.SpacetimePredictableTarget
public import BCCK.SpacetimeIntrinsicClock

/-! # The original Itô time change on the full predictable L² completion -/

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.SpacetimeNoiseDilation

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete] [SFinite P]
  (D : IsonormalData.Data H Ω P) {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
  (a : ℝ≥0) (ha : 0 < a) (J : H →ₗᵢ[ℝ] H)

local notation "A" => (a:ℝ)
local notation "D'" => IsonormalTimeTransport.data D (SpacetimeNoiseDilation.isometry A (NNReal.coe_pos.mpr ha) J)
local notation "G" => HilbertNoisePresentation.unitMass (H := H)
local notation "N" => D.indexedNoise
local notation "N'" => (D').indexedNoise
local notation "L" => PAM.ElementaryPredictableLp.Target G
local notation "E" => HilbertNoisePresentation.equivalence basis

theorem transport_rawMap (r : PAM.IntrinsicSimpleIntegral.Raw N') :
    transportTarget D basis a ha J (PAM.ElementaryPredictableLp.rawMap G N' r) =
      PAM.ElementaryPredictableLp.rawMap G N (SpacetimeIntrinsicClock.scaledRaw D a ha J basis r) := by
  apply Subtype.ext
  apply Lp.ext
  have h₁ := transportTarget_ae D basis a ha J (PAM.ElementaryPredictableLp.rawMap G N' r)
  have h₂ := SpacetimeIntrinsicClock.rawLp_ae_scaled D a ha J basis
    (quasi_product_clock (Ω := Ω) (P := P) a ha) r
  filter_upwards [h₁.trans h₂.symm] with q hq
  exact (E).injective hq

/-- Elementary identity, density and the original Itô isometry give the exact completed change. -/
theorem atTime_transport (T : ℝ≥0) (f : L N') :
    PAM.HorizonStochasticIntegral.atTime G N' T f =
      PAM.HorizonStochasticIntegral.atTime G N (a*T) (transportTarget D basis a ha J f) := by
  let F := PAM.HorizonStochasticIntegral.atTime G N' T
  let K := (PAM.HorizonStochasticIntegral.atTime G N (a*T)).comp
    (transportTarget D basis a ha J).toContinuousLinearMap
  have h : (F : L N' → Lp ℝ 2 P) = K := by
    apply (PAM.FullPredictableIntegral.denseRange_rawMap G N').equalizer F.continuous K.continuous
    funext r
    change F (PAM.ElementaryPredictableLp.rawMap G N' r) =
      PAM.HorizonStochasticIntegral.atTime G N (a*T)
        (transportTarget D basis a ha J (PAM.ElementaryPredictableLp.rawMap G N' r))
    rw [transport_rawMap]
    exact (SpacetimeIntrinsicClock.atTime_scaled D a ha J basis T r).symm
  exact congrFun h f

/-- The original continuous versions agree on a common full-probability event at all times. -/
theorem process_transport (f : L N') :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, PAM.ContinuousIntegralVersion.process G N' f T ω =
      PAM.ContinuousIntegralVersion.process G N (transportTarget D basis a ha J f) (a*T) ω := by
  apply PAM.ContinuousIntegralVersion.indistinguishable_of_continuous
    (Y := fun T ω ↦ PAM.ContinuousIntegralVersion.process G N
      (transportTarget D basis a ha J f) (a*T) ω)
  · intro ω
    exact (PAM.ContinuousIntegralVersion.continuous_path G N _ ω).comp
      (continuous_const.mul continuous_id)
  · intro T
    have h := PAM.ContinuousIntegralVersion.process_ae_eq G N (transportTarget D basis a ha J f) (a*T)
    rw [← atTime_transport D basis a ha J T f] at h
    exact h

end BCCK.SpacetimeNoiseDilation

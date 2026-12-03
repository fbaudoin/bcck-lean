module
public import BCCK.GivenPredictableIntegral
public import BCCK.GivenHilbertWienerFirst

/-! # Actual deterministic coefficients retain the original given first noise

The finite-horizon conventional Ito integral is identified with the original W
when its genuine original coefficient class is a deterministic temporal test.
The equality uses the constructed first-integral lift on the SAME Ω/P.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1600000
namespace BCCK.GivenDeterministicIntegral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "G" => HilbertNoisePresentation.unitMass (H := H)
local notation "N" => D.indexedNoise
local notation "E" => HilbertNoisePresentation.equivalence basis

omit [P.IsComplete] in
/-- Actual temporal transport gives the original deterministic coefficient at NNReal time. -/
theorem temporal_inverse_ae (g : TemporalNoise.Space H) :
    (fun t : ℝ≥0 ↦ E ((GivenHilbertWienerFirst.temporalEquivalence D basis).symm g t))
      =ᵐ[PAM.HilbertStepEnergy.timeMeasure] (fun t ↦ g (t : ℝ)) := by
  let v := (GivenHilbertWienerFirst.temporalEquivalence D basis).symm g
  have hr := HilbertWienerFirst.temporalEquivalence_ae basis v
  change GivenHilbertWienerFirst.temporalEquivalence D basis v =ᵐ[TemporalNoise.timeMeasure]
    (fun r : ℝ ↦ E (v r.toNNReal)) at hr
  have he : GivenHilbertWienerFirst.temporalEquivalence D basis v = g :=
    (GivenHilbertWienerFirst.temporalEquivalence D basis).apply_symm_apply g
  rw [he] at hr
  have hn := PositiveTimeL2Equivalence.measurePreserving_coe.quasiMeasurePreserving.ae_eq_comp hr
  filter_upwards [hn] with t ht
  simpa only [Function.comp_apply, Real.toNNReal_coe, v] using ht.symm

variable (ψ : ℝ≥0 × Ω → H)
  (hψ : StronglyMeasurable[D.filtration.predictable] ψ)
  (hLp : MemLp ψ 2 (PAM.HilbertStepEnergy.timeMeasure.prod P))

/-- Actual deterministic coefficients identify the restricted class with the first lift. -/
theorem horizon_eq_lift (T : ℝ≥0) (g : TemporalNoise.Space H)
    (hdet : (Ioc (0 : ℝ≥0) T ×ˢ (univ : Set Ω)).indicator ψ
      =ᵐ[PAM.HilbertStepEnergy.timeMeasure.prod P] (fun q ↦ g (q.1 : ℝ))) :
    PAM.PredictableRestriction.horizon
      (PAM.SpatialNoiseFiltration.completedNatural (N).W (N).measurable P) P T
        (GivenPredictableIntegral.integrand D basis ψ hψ hLp) =
      PAM.OrderedWienerFirst.lift G N
        ((GivenHilbertWienerFirst.temporalEquivalence D basis).symm g) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let v := (GivenHilbertWienerFirst.temporalEquivalence D basis).symm g
  have hmp := measurePreserving_fst (μ := PAM.HilbertStepEnergy.timeMeasure) (ν := P)
  have ht := hmp.quasiMeasurePreserving.ae_eq_comp (temporal_inverse_ae D basis g)
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [PAM.PredictableRestriction.horizon_ae_eq _ P T
      (GivenPredictableIntegral.integrand D basis ψ hψ hLp),
    GivenPredictableIntegral.rawClass_ae D basis ψ hLp,
    PAM.OrderedWienerFirst.lift_ae_eq G N v, ht, hdet] with q hh hr hl ht hd
  change E (v q.1) = g (q.1 : ℝ) at ht
  rw [hh, hl]
  by_cases hq : q ∈ Ioc (0 : ℝ≥0) T ×ˢ (univ : Set Ω)
  · rw [indicator_of_mem hq]
    change GivenPredictableIntegral.rawClass D basis ψ hLp q = v q.1
    rw [hr]
    rw [indicator_of_mem hq] at hd
    rw [hd, ← ht]
    exact (E).symm_apply_apply (v q.1)
  · rw [indicator_of_notMem hq]
    rw [indicator_of_notMem hq] at hd
    have hv : v q.1 = 0 := by
      apply (E).injective
      rw [ht, ← hd]
      exact (map_zero E).symm
    exact hv.symm

/-- The true finite-horizon Ito value agrees almost surely with ORIGINAL raw W, not only its law. -/
theorem process_ae (T : ℝ≥0) (g : TemporalNoise.Space H)
    (hdet : (Ioc (0 : ℝ≥0) T ×ˢ (univ : Set Ω)).indicator ψ
      =ᵐ[PAM.HilbertStepEnergy.timeMeasure.prod P] (fun q ↦ g (q.1 : ℝ))) :
    GivenPredictableIntegral.process D basis ψ hψ hLp T =ᵐ[P] D.W g := by
  have he := PAM.ContinuousIntegralVersion.process_ae_eq G N
    (GivenPredictableIntegral.integrand D basis ψ hψ hLp) T
  change GivenPredictableIntegral.process D basis ψ hψ hLp T =ᵐ[P]
    PAM.HorizonStochasticIntegral.atTime G N T
      (GivenPredictableIntegral.integrand D basis ψ hψ hLp) at he
  have hc : PAM.HorizonStochasticIntegral.atTime G N T
      (GivenPredictableIntegral.integrand D basis ψ hψ hLp) = D.isometry g := by
    change PAM.FullPredictableIntegral.integral G N
      (PAM.PredictableRestriction.horizon _ P T _) = _
    rw [horizon_eq_lift D basis ψ hψ hLp T g hdet]
    exact GivenHilbertWienerFirst.integral_symm_eq D basis g
  rw [hc] at he
  exact he.trans (D.noise_ae g)

end BCCK.GivenDeterministicIntegral

module
public import BCCK.GivenPredictableIntegral
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Actual original Itô L² continuity and horizon locality -/

@[expose] public section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace BCCK.GivenItoLpContinuity
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "G" => HilbertNoisePresentation.unitMass (H := H)
local notation "N" => D.indexedNoise
local notation "Tμ" => PAM.HilbertStepEnergy.timeMeasure.prod P
local notation "E" => HilbertNoisePresentation.equivalence basis
local notation "I" => GivenPredictableIntegral.integrand D basis
local notation "Pr" => GivenPredictableIntegral.process D basis

/-- Genuine fixed-time L² class of the original given stochastic integral. -/
def atTime (T : ℝ≥0) (ψ : ℝ≥0 × Ω → H)
    (hψ : StronglyMeasurable[D.filtration.predictable] ψ) (hLp : MemLp ψ 2 Tμ) :
    Lp ℝ 2 P := PAM.HorizonStochasticIntegral.atTime G N T (I ψ hψ hLp)

theorem process_ae (T : ℝ≥0) (ψ : ℝ≥0 × Ω → H)
    (hψ : StronglyMeasurable[D.filtration.predictable] ψ) (hLp : MemLp ψ 2 Tμ) :
    Pr ψ hψ hLp T =ᵐ[P] atTime D basis T ψ hψ hLp :=
  PAM.ContinuousIntegralVersion.process_ae_eq G N _ _

/-- The bound uses the actual, unchanged product Hilbert (L^2) norm. -/
theorem dist_atTime_le (T : ℝ≥0) (f g : ℝ≥0 × Ω → H)
    (hf : StronglyMeasurable[D.filtration.predictable] f)
    (hg : StronglyMeasurable[D.filtration.predictable] g)
    (hf₂ : MemLp f 2 Tμ) (hg₂ : MemLp g 2 Tμ) :
    dist (atTime D basis T f hf hf₂) (atTime D basis T g hg hg₂) ≤
      dist (hf₂.toLp f) (hg₂.toLp g) := by
  apply (PAM.HorizonStochasticIntegral.dist_atTime_le G N T (I f hf hf₂) (I g hg hg₂)).trans_eq
  change dist (GivenPredictableIntegral.rawClass D basis f hf₂)
    (GivenPredictableIntegral.rawClass D basis g hg₂) = _
  exact (PAM.TensorCompletion.mapLp Tμ (E).symm.toLinearIsometry).isometry.dist_eq _ _

theorem tendsto_atTime (T : ℝ≥0) (f : ℕ → ℝ≥0 × Ω → H) (g : ℝ≥0 × Ω → H)
    (hf : ∀ n, StronglyMeasurable[D.filtration.predictable] (f n))
    (hg : StronglyMeasurable[D.filtration.predictable] g)
    (hf₂ : ∀ n, MemLp (f n) 2 Tμ) (hg₂ : MemLp g 2 Tμ)
    (h : Tendsto (fun n ↦ (hf₂ n).toLp (f n)) atTop (𝓝 (hg₂.toLp g))) :
    Tendsto (fun n ↦ atTime D basis T (f n) (hf n) (hf₂ n)) atTop
      (𝓝 (atTime D basis T g hg hg₂)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ ↦ dist_nonneg)
    (fun n ↦ dist_atTime_le D basis T (f n) g (hf n) hg (hf₂ n) hg₂)
    (tendsto_iff_dist_tendsto_zero.mp h)


local notation "ΩT" => ℝ≥0 × Ω
local notation "S" => fun (T : ℝ≥0) ↦ Set.prod (Ioc 0 T) (univ : Set Ω)
local notation "Gpast" => PAM.SpatialNoiseFiltration.completedNatural
  (PAM.IntrinsicSimpleIntegral.Noise.W N) (PAM.IntrinsicSimpleIntegral.Noise.measurable N) P

/-- The literal fixed-time window retains the original field on its actual horizon. -/
def cutoff (T : ℝ≥0) (ψ : ΩT → H) : ΩT → H := (S T).indicator ψ

omit [CompleteSpace H] in
theorem stronglyPredictable_cutoff (T : ℝ≥0) (ψ : ΩT → H)
    (hψ : StronglyMeasurable[D.filtration.predictable] ψ) :
    StronglyMeasurable[D.filtration.predictable] (cutoff T ψ) :=
  hψ.indicator (measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ)

omit [InnerProductSpace ℝ H] [CompleteSpace H] [P.IsComplete] in
theorem memLp_cutoff (T : ℝ≥0) (ψ : ΩT → H) (hLp : MemLp ψ 2 Tμ) :
    MemLp (cutoff T ψ) 2 Tμ :=
  hLp.indicator (measurableSet_Ioc.prod MeasurableSet.univ).nullMeasurableSet

/-- The known horizon restriction is exactly the original literal horizon field. -/
theorem integrand_cutoff (T : ℝ≥0) (ψ : ΩT → H)
    (hψ : StronglyMeasurable[D.filtration.predictable] ψ) (hLp : MemLp ψ 2 Tμ) :
    I (cutoff T ψ) (stronglyPredictable_cutoff D T ψ hψ) (memLp_cutoff T ψ hLp) =
      PAM.PredictableRestriction.horizon Gpast P T (I ψ hψ hLp) := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [GivenPredictableIntegral.rawClass_ae D basis (cutoff T ψ) (memLp_cutoff T ψ hLp),
    PAM.PredictableRestriction.horizon_ae_eq Gpast P T (I ψ hψ hLp),
    GivenPredictableIntegral.rawClass_ae D basis ψ hLp] with q hq hc hraw
  change (GivenPredictableIntegral.rawClass D basis (cutoff T ψ) _) q = _
  rw [hq,hc]
  change (E).symm (cutoff T ψ q) = (S T).indicator (GivenPredictableIntegral.rawClass D basis ψ hLp) q
  by_cases h : q ∈ S T <;> simp [cutoff,h,hraw]

/-- The original terminal Itô is unchanged by cutting the integrand at its horizon. -/
theorem atTime_cutoff (T : ℝ≥0) (ψ : ΩT → H)
    (hψ : StronglyMeasurable[D.filtration.predictable] ψ) (hLp : MemLp ψ 2 Tμ) :
    atTime D basis T (cutoff T ψ) (stronglyPredictable_cutoff D T ψ hψ) (memLp_cutoff T ψ hLp) =
      atTime D basis T ψ hψ hLp := by
  unfold atTime
  rw [integrand_cutoff]
  simp only [PAM.HorizonStochasticIntegral.atTime,ContinuousLinearMap.comp_apply]
  rw [PAM.PredictableRestriction.horizon_idempotent]

/-- Fixed-place almost-sure equality of the two original continuous versions at the horizon. -/
theorem process_cutoff_ae (T : ℝ≥0) (ψ : ΩT → H)
    (hψ : StronglyMeasurable[D.filtration.predictable] ψ) (hLp : MemLp ψ 2 Tμ) :
    Pr (cutoff T ψ) (stronglyPredictable_cutoff D T ψ hψ) (memLp_cutoff T ψ hLp) T
       =ᵐ[P] Pr ψ hψ hLp T := by
  refine (process_ae D basis T (cutoff T ψ) _ _).trans ?_
  rw [atTime_cutoff]
  exact (process_ae D basis T ψ hψ hLp).symm

end BCCK.GivenItoLpContinuity

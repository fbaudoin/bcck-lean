module
public import BCCK.SpacetimeCompletedIntegralDilation
public import BCCK.GivenFiniteAdaptedIntegral

/-! # Comparing actual finite-horizon Itô integrals by their rescaled coefficients -/

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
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
local notation "ν" => PAM.HilbertStepEnergy.timeMeasure.prod P
local notation "dt" => TemporalNoise.timeMeasure

theorem target_eq_of_profile (f : L N') (g : L N) (c : ℝ)
    (h : (fun q : ℝ≥0 × Ω ↦ (E) (g.val q)) =ᵐ[ν]
      fun q ↦ c • J ((E) (f.val (a⁻¹*q.1,q.2)))) :
    g = (Real.sqrt A*c) • transportTarget D basis a ha J f := by
  let F := transportTarget D basis a ha J f
  let b : ℝ := Real.sqrt A*c
  have hp : Real.sqrt A ≠ 0 := (Real.sqrt_pos.2 (NNReal.coe_pos.mpr ha)).ne'
  have hb : b*(Real.sqrt A)⁻¹ = c := by
    dsimp only [b]
    rw [mul_comm (Real.sqrt A) c,mul_assoc,mul_inv_cancel₀ hp,mul_one]
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [h,transportTarget_ae D basis a ha J f,Lp.coeFn_smul b F.val] with q hq hF hS
  apply (E).injective
  change (E) (g.val q) = (E) ((b • F.val) q)
  rw [hS,Pi.smul_apply,map_smul,hq,hF,smul_smul,hb]

/-- The actual L² terminal values change by the same factor read from the physical coefficients. -/
theorem atTime_of_profile (T : ℝ≥0) (f : L N') (g : L N) (c : ℝ)
    (h : (fun q : ℝ≥0 × Ω ↦ (E) (g.val q)) =ᵐ[ν]
      fun q ↦ c • J ((E) (f.val (a⁻¹*q.1,q.2)))) :
    PAM.HorizonStochasticIntegral.atTime G N (a*T) g =
      (Real.sqrt A*c) • PAM.HorizonStochasticIntegral.atTime G N' T f := by
  rw [target_eq_of_profile D basis a ha J f g c h,map_smul,
    ← atTime_transport D basis a ha J T f]

omit [SFinite P] in
theorem process_of_profile (T : ℝ≥0) (f : L N') (g : L N) (c : ℝ)
    (h : (fun q : ℝ≥0 × Ω ↦ (E) (g.val q)) =ᵐ[ν]
      fun q ↦ c • J ((E) (f.val (a⁻¹*q.1,q.2)))) :
    (PAM.ContinuousIntegralVersion.process G N g (a*T)) =ᵐ[P]
      fun ω ↦ (Real.sqrt A*c) * PAM.ContinuousIntegralVersion.process G N' f T ω := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have h₁ := PAM.ContinuousIntegralVersion.process_ae_eq G N g (a*T)
  have h₂ := PAM.ContinuousIntegralVersion.process_ae_eq G N' f T
  rw [atTime_of_profile D basis a ha J T f g c h] at h₁
  refine h₁.trans ((Lp.coeFn_smul (Real.sqrt A*c) (PAM.HorizonStochasticIntegral.atTime G N' T f)).trans ?_)
  filter_upwards [h₂] with ω hω
  change (Real.sqrt A*c) * PAM.HorizonStochasticIntegral.atTime G N' T f ω = _
  rw [hω]

section FiniteTarget

variable (u : ℝ≥0 → Ω → H) (T : ℝ≥0)
  (hu : StronglyMeasurable (fun q : ℝ × Ω ↦ u q.1.toNNReal q.2))
  (haT : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) T),
    AEStronglyMeasurable[D.filtration r.toNNReal] (u r.toNNReal) P)
  (hT : MemLp (fun q : ℝ × Ω ↦ u q.1.toNNReal q.2) 2 ((volume.restrict (Ioc (0 : ℝ) T)).prod P))

local notation "v" => GivenFiniteAdaptedIntegral.cutoff u T
local notation "hv" => GivenFiniteAdaptedIntegral.stronglyMeasurable_cutoff u T hu
local notation "av" => GivenFiniteAdaptedIntegral.adapted_cutoff D u T haT
local notation "ev" => GivenFiniteAdaptedIntegral.memLp_cutoff D u T hT
local notation "R" => GivenAdaptedIntegral.representative D v

/-- The existing local adapted integral is represented by its already constructed full predictive target. -/
def finiteTarget : L N :=
  GivenPredictableIntegral.integrand D basis (Function.uncurry R)
    (GivenAdaptedIntegral.stronglyPredictable_representative D v hv av ev)
    (GivenAdaptedIntegral.memLp_representative D v hv av ev)

omit [SFinite P] in
theorem finiteTarget_ae :
    (fun q : ℝ≥0 × Ω ↦ (E) ((finiteTarget D basis u T hu haT hT).val q)) =ᵐ[ν]
      fun q ↦ v q.1 q.2 := by
  have he := GivenPredictableIntegral.rawClass_ae D basis (Function.uncurry R)
    (GivenAdaptedIntegral.memLp_representative D v hv av ev)
  have hc := (GivenAdaptedIntegral.measurePreserving_time D).quasiMeasurePreserving.ae_eq_comp
    (GivenAdaptedIntegral.representative_ae D v hv av ev)
  filter_upwards [he,hc] with q hq hq'
  change R ((q.1:ℝ).toNNReal) q.2 = v ((q.1:ℝ).toNNReal) q.2 at hq'
  rw [Real.toNNReal_coe] at hq'
  change (E) (GivenPredictableIntegral.rawClass D basis (Function.uncurry R) _ q) = _
  rw [hq]
  change (E) ((E).symm (R q.1 q.2)) = _
  rw [(E).apply_symm_apply,hq']

omit [SFinite P] in
theorem finite_process_eq :
    GivenFiniteAdaptedIntegral.process D basis u T hu haT hT =
      PAM.ContinuousIntegralVersion.process G N (finiteTarget D basis u T hu haT hT) := rfl

end FiniteTarget

end BCCK.SpacetimeNoiseDilation

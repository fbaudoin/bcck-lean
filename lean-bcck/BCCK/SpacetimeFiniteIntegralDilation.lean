module
public import BCCK.SpacetimeScaledProfiles

/-! # The actual finite adapted source integral under the spacetime change of variables -/

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 7500000

namespace BCCK.SpacetimeNoiseDilation

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete] [SFinite P]
  (D : IsonormalData.Data H Ω P) {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
  (a : ℝ≥0) (ha : 0 < a) (J : H →ₗᵢ[ℝ] H)

local notation "A" => (a:ℝ)
local notation "D'" => IsonormalTimeTransport.data D (SpacetimeNoiseDilation.isometry A (NNReal.coe_pos.mpr ha) J)
local notation "ν₀" => PAM.HilbertStepEnergy.timeMeasure.prod P
local notation "G" => HilbertNoisePresentation.unitMass (H := H)
local notation "N" => D.indexedNoise
local notation "N'" => (D').indexedNoise
local notation "E" => HilbertNoisePresentation.equivalence basis
local notation "R" => fun T : ℝ≥0 ↦ Iic T ×ˢ (univ : Set Ω)
local notation "U" => fun T : ℝ≥0 ↦ (volume.restrict (Ioc (0:ℝ) T)).prod P
local notation "C" => fun q : ℝ≥0 × Ω ↦ (a⁻¹*q.1,q.2)

omit [P.IsComplete] in
/-- Positive real times and nonnegative times agree on the full finite original product horizon. -/
theorem local_measurePreserving (T : ℝ≥0) :
    MeasurePreserving (fun q : ℝ≥0 × Ω ↦ ((q.1:ℝ),q.2)) ((ν₀).restrict (R T)) (U T) := by
  have hf := PositiveTimeL2Equivalence.measurePreserving_coe.prod (MeasurePreserving.id P)
  have h := hf.restrict_preimage (s := Iic (T:ℝ) ×ˢ (univ : Set Ω))
    (measurableSet_Iic.prod MeasurableSet.univ)
  change MeasurePreserving (fun q : ℝ≥0 × Ω ↦ ((q.1:ℝ),q.2)) ((ν₀).restrict (R T))
    ((TemporalNoise.timeMeasure.prod P).restrict (Iic (T:ℝ) ×ˢ (univ : Set Ω))) at h
  rw [← Measure.restrict_prod_eq_prod_univ (μ := TemporalNoise.timeMeasure) (ν := P),
    TemporalNoise.timeMeasure, Measure.restrict_restrict measurableSet_Iic, inter_comm,
    Ioi_inter_Iic] at h
  exact h

/-- The original terminal stochastic integrals agree under the actual rescaled local coefficients. -/
theorem finite_process_of_profile (u v : ℝ≥0 → Ω → H) (T : ℝ≥0)
    (hu : StronglyMeasurable (fun q : ℝ × Ω ↦ u q.1.toNNReal q.2))
    (hv : StronglyMeasurable (fun q : ℝ × Ω ↦ v q.1.toNNReal q.2))
    (hau : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) ((a*T : ℝ≥0) : ℝ)),
      AEStronglyMeasurable[D.filtration r.toNNReal] (u r.toNNReal) P)
    (hav : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
      AEStronglyMeasurable[(D').filtration r.toNNReal] (v r.toNNReal) P)
    (hU : MemLp (fun q : ℝ × Ω ↦ u q.1.toNNReal q.2) 2
      (((volume : Measure ℝ).restrict (Ioc (0 : ℝ) ((a*T : ℝ≥0) : ℝ))).prod P))
    (hV : MemLp (fun q : ℝ × Ω ↦ v q.1.toNNReal q.2) 2
      (((volume : Measure ℝ).restrict (Ioc (0 : ℝ) (T : ℝ))).prod P))
    (c : ℝ)
    (h : ∀ᵐ q : ℝ × Ω ∂ U T, u (a*q.1.toNNReal) q.2 = c • J (v q.1.toNNReal q.2)) :
    GivenFiniteAdaptedIntegral.process D basis u (a*T) hu hau hU (a*T) =ᵐ[P]
      fun ω ↦ (Real.sqrt A*c) * GivenFiniteAdaptedIntegral.process D' basis v T hv hav hV T ω := by
  let f := finiteTarget D' basis v T hv hav hV
  let g := finiteTarget D basis u (a*T) hu hau hU
  have hk := (local_measurePreserving (P := P) T).quasiMeasurePreserving.ae h
  have hn : ∀ᵐ q : ℝ≥0 × Ω ∂ (ν₀).restrict (R T), u (a*q.1) q.2 = c • J (v q.1 q.2) := by
    filter_upwards [hk] with q hq
    simpa only [Function.comp_apply,Real.toNNReal_coe] using hq
  have h₁ := (ae_restrict_iff' (measurableSet_Iic.prod MeasurableSet.univ)).mp hn
  have h₂ := (quasi_product_clock (Ω := Ω) (P := P) a ha).ae h₁
  have hf := (quasi_product_clock (Ω := Ω) (P := P) a ha).ae_eq_comp
    (finiteTarget_ae D' basis v T hv hav hV)
  have hg := finiteTarget_ae D basis u (a*T) hu hau hU
  rw [finite_process_eq D basis u (a*T) hu hau hU, finite_process_eq D' basis v T hv hav hV]
  apply process_of_profile D basis a ha J T f g c
  filter_upwards [hf,hg,h₂] with q hqf hqg hq
  change _ = c • J ((E) (f.val (C q)))
  change (E) (f.val (C q)) = GivenFiniteAdaptedIntegral.cutoff v T (a⁻¹*q.1) q.2 at hqf
  rw [hqg,hqf]
  have hw : a⁻¹*q.1 ≤ T ↔ q.1 ≤ a*T := by
    rw [inv_mul_eq_div,div_le_iff₀ ha,mul_comm T a]
  by_cases htime : q.1 ≤ a*T
  · have htime' := hw.mpr htime
    have hh := hq ⟨htime',mem_univ _⟩
    rw [show a*(a⁻¹*q.1) = q.1 by rw [← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]] at hh
    simpa only [GivenFiniteAdaptedIntegral.cutoff,ite_eq_left htime,ite_eq_left htime'] using hh
  · simp only [GivenFiniteAdaptedIntegral.cutoff,ite_eq_right htime,ite_eq_right (not_congr hw |>.mpr htime),
      map_zero,smul_zero]

end BCCK.SpacetimeNoiseDilation

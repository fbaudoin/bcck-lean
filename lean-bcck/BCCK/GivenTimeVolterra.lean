module

public import BCCK.FiniteHorizonScalarProcessL2
public import BCCK.FiniteBochnerPrimitiveNorm
public import BCCK.AdaptedTimePrimitive
public import BCCK.GivenAdaptedIntegral

/-! # The continuous time primitive as a bounded finite-horizon predictable map -/

@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option quotPrecheck false

namespace BCCK.GivenTimeVolterra

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)

local notation "τ" => PAM.HilbertStepEnergy.timeMeasure
local notation "ν" => (τ).prod P
local notation "ρ" t => volume.restrict (Ioc (0 : ℝ) (t : ℝ))
local notation "Scalar" => lpMeas ℝ ℝ D.filtration.predictable 2 ν

theorem ae_predictable (u : Scalar) :
    AEStronglyMeasurable[D.filtration.predictable] u.val ν :=
  mem_lpMeas_iff_aestronglyMeasurable.mp u.property

/-- An actual predictable representative of the original scalar class. -/
def represent (u : Scalar) : ℝ≥0 × Ω → ℝ := (ae_predictable D u).mk u.val

theorem represent_ae (u : Scalar) : u.val =ᵐ[ν] represent D u :=
  (ae_predictable D u).ae_eq_mk

theorem stronglyPredictable_represent (u : Scalar) :
    IsStronglyPredictable D.filtration (fun t ω ↦ represent D u (t,ω)) :=
  (ae_predictable D u).stronglyMeasurable_mk

theorem stronglyMeasurable_real (u : Scalar) :
    StronglyMeasurable (fun q : ℝ × Ω ↦ represent D u (q.1.toNNReal,q.2)) :=
  ((ae_predictable D u).stronglyMeasurable_mk.mono
    (PAM.PredictableHilbertLp.predictable_le D.filtration)).comp_measurable
      ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd)

omit [P.IsComplete] in
/-- The inverse time read retains the finite original time/sample measure. -/
theorem time_preserving (t : ℝ≥0) [IsFiniteMeasure P] :
    MeasurePreserving (fun q : ℝ × Ω ↦ (q.1.toNNReal,q.2))
      ((ρ t).prod P) (((τ).restrict (Ioc 0 t)).prod P) := by
  have h := PositiveTimeL2Equivalence.measurePreserving_toNNReal.restrict_preimage
    (measurableSet_Ioc (a := (0 : ℝ≥0)) (b := t))
  have hp : Real.toNNReal ⁻¹' Ioc 0 t = Ioc (0 : ℝ) (t : ℝ) := by
    ext r
    simp only [mem_preimage, mem_Ioc, Real.toNNReal_pos, Real.toNNReal_le_iff_le_coe]
  rw [hp, TemporalNoise.timeMeasure, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr Ioc_subset_Ioi_self] at h
  exact h.prod (MeasurePreserving.id P)

theorem memLp_real (u : Scalar) (t : ℝ≥0) :
    MemLp (fun q : ℝ × Ω ↦ represent D u (q.1.toNNReal,q.2)) 2 ((ρ t).prod P) := by
  let _ : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  exact (((Lp.memLp u.val).ae_eq (represent_ae D u)).mono_measure
    (Measure.prod_mono Measure.restrict_le_self le_rfl)).comp_measurePreserving (time_preserving t)

/-- The drift primitive on the original measure, with continuous paths for every sample. -/
def process (u : Scalar) : ℝ≥0 → Ω → ℝ :=
  AdaptedTimePrimitive.process (fun t ω ↦ represent D u (t,ω))

theorem continuous_path (u : Scalar) (ω : Ω) : Continuous (fun t ↦ process D u t ω) :=
  AdaptedTimePrimitive.continuous_process _ ω

theorem measurable_process (u : Scalar) : Measurable (Function.uncurry (process D u)) := by
  let _ : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  exact (AdaptedTimePrimitive.stronglyMeasurable_process P _ (stronglyMeasurable_real D u)
    (memLp_real D u)).measurable

theorem stronglyAdapted_process (u : Scalar) : StronglyAdapted D.filtration (process D u) := by
  let _ : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  exact AdaptedTimePrimitive.stronglyAdapted_process P D.filtration _
    (stronglyMeasurable_real D u) (stronglyPredictable_represent D u).stronglyAdapted
    (memLp_real D u)

theorem process_ae_all (u : Scalar) :
    ∀ᵐ ω ∂P, ∀ t, process D u t ω = ∫ s in Ioc (0:ℝ) (t:ℝ), represent D u (s.toNNReal,ω) := by
  let _ : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  exact AdaptedTimePrimitive.process_ae_all P _ (memLp_real D u)

theorem section_bound (u : Scalar) (t : ℝ≥0) :
    MemLp (process D u t) 2 P ∧ (∫ ω, process D u t ω ^ 2 ∂P) ≤ (t:ℝ) * ‖u‖^2 := by
  let _ : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let f := fun q : ℝ × Ω ↦ represent D u (q.1.toNNReal,q.2)
  let hf := memLp_real D u t
  let w := AdaptedScalarTimeIntegral.integralClass (ρ t) P f hf
  have hrep : process D u t =ᵐ[P] w := by
    have he : process D u t =ᵐ[P]
        (fun ω ↦ ∫ s in Ioc (0:ℝ) (t:ℝ), f (s,ω)) :=
      (process_ae_all D u).mono (fun _ h ↦ h t)
    exact he.trans (AdaptedScalarTimeIntegral.integralClass_ae (ρ t) P f hf)
  refine ⟨(Lp.memLp w).ae_eq hrep.symm,?_⟩
  have hnorm : ‖w‖ ≤ Real.sqrt t * ‖u‖ := by
    have hfNorm : ‖hf.toLp f‖ ≤ ‖u‖ := by
      rw [Lp.norm_toLp]
      change (eLpNorm (represent D u ∘ (fun q : ℝ × Ω ↦ (q.1.toNNReal,q.2)))
        2 ((ρ t).prod P)).toReal ≤ ‖u‖
      rw [eLpNorm_comp_measurePreserving
        ((Lp.aestronglyMeasurable u.val).congr (represent_ae D u) |>.mono_measure
          (Measure.prod_mono Measure.restrict_le_self le_rfl)) (time_preserving t)]
      change _ ≤ ‖u.val‖
      rw [Lp.norm_def, eLpNorm_congr_ae (p := 2) (represent_ae D u)]
      apply ENNReal.toReal_mono
      · rw [← eLpNorm_congr_ae (p := 2) (represent_ae D u)]
        exact Lp.eLpNorm_ne_top u.val
      · exact eLpNorm_mono_measure _ (Measure.prod_mono Measure.restrict_le_self le_rfl)
    have ht : (ρ t).real (univ : Set ℝ) = t := by
      rw [Measure.real, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc,
        sub_zero, ENNReal.toReal_ofReal t.coe_nonneg]
    unfold w AdaptedScalarTimeIntegral.integralClass
    refine (FiniteBochnerPrimitiveNorm.norm_integral_le _ _).trans ?_
    rw [ht, AdaptedScalarTimeIntegral.nested, LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_left hfNorm (Real.sqrt_nonneg _)
  have hi : (∫ ω, process D u t ω ^ 2 ∂P) = ‖w‖^2 := by
    rw [← real_inner_self_eq_norm_sq, PAM.L2Pairing.inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards [hrep] with ω hω
    rw [hω, sq]
  rw [hi, ← Real.sq_sqrt t.coe_nonneg, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

theorem memLp_clip (T : ℝ≥0) (u : Scalar) :
    MemLp (FiniteHorizonScalarProcessL2.clip T (process D u)) 2 ν := by
  let _ : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  exact FiniteHorizonScalarProcessL2.memLp_clip P T _ (measurable_process D u)
     (fun t ↦ (section_bound D u t).1) ((T:ℝ)*‖u‖^2)
    (fun t ht ↦ (section_bound D u t).2.trans
      (mul_le_mul_of_nonneg_right (show (t:ℝ) ≤ T from ht.2) (sq_nonneg _)))

theorem predictable_clip (T : ℝ≥0) (u : Scalar) :
    StronglyMeasurable[D.filtration.predictable]
      (FiniteHorizonScalarProcessL2.clip T (process D u)) := by
  have hp := ContinuousAdaptedPredictable.stronglyPredictable_of_continuous
    D.filtration (process D u) (stronglyAdapted_process D u) (continuous_path D u)
  apply hp.indicator
  have he : (Ioc 0 T ×ˢ (univ : Set Ω)) = Prod.fst ⁻¹' Ioc 0 T := by ext q; simp
  rw [he]
  exact (PAM.OrderedWienerFirst.measurable_fst_predictable D.filtration) measurableSet_Ioc

/-- The clipped drift primitive has its actual predictable product class. -/
def field (T : ℝ≥0) (u : Scalar) : Scalar :=
  ⟨(memLp_clip D T u).toLp _, mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((predictable_clip D T u).aestronglyMeasurable.congr
      (memLp_clip D T u).coeFn_toLp.symm)⟩

theorem field_ae (T : ℝ≥0) (u : Scalar) :
    (field D T u).val =ᵐ[ν]
      FiniteHorizonScalarProcessL2.clip T (process D u) :=
  (memLp_clip D T u).coeFn_toLp

theorem norm_sq_field (T : ℝ≥0) (u : Scalar) : ‖field D T u‖ ^2 ≤ (T:ℝ)*((T:ℝ)*‖u‖^2) := by
  let _ : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  exact FiniteHorizonScalarProcessL2.norm_sq_clip P T _ (measurable_process D u)
     (fun t ↦ (section_bound D u t).1) ((T:ℝ)*‖u‖^2)
    (fun t ht ↦ (section_bound D u t).2.trans
      (mul_le_mul_of_nonneg_right (show (t:ℝ) ≤ T from ht.2) (sq_nonneg _)))

theorem norm_field (T : ℝ≥0) (u : Scalar) :
    ‖field D T u‖ ≤ (T:ℝ) * ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg T.coe_nonneg (norm_nonneg _))).mp
  calc
    _ ≤ _ := norm_sq_field D T u
    _ = _ := by ring

end BCCK.GivenTimeVolterra

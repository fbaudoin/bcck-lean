module

public import BCCK.FiniteIntervalScalarProcessL2
public import BCCK.GivenTimeVolterraLinear
public import BCCK.GivenItoVolterraLinear

/-! # Short output intervals give the original Volterra maps small norm -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
noncomputable section
set_option quotPrecheck false

namespace BCCK.GivenVolterraIntervalBounds

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

local notation "ν" => PAM.HilbertStepEnergy.timeMeasure.prod P
local notation "Input" => GivenChronologicalCreation.Target D
local notation "Scalar" => lpMeas ℝ ℝ D.filtration.predictable 2 ν
local notation "Q" => PAM.PredictableRestriction.interval D.filtration P

omit [CompleteSpace H] in
theorem interval_norm_sq (a b T : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T)
    (u : ℝ≥0 → Ω → ℝ) (f : Scalar) (hrep :
      f.val =ᵐ[ν] FiniteHorizonScalarProcessL2.clip T u)
    (hU : Measurable (Function.uncurry u)) (hLp : ∀ t, MemLp (u t) 2 P)
    (M : ℝ) (hM : ∀ t ∈ Ioc a b, (∫ ω, u t ω ^ 2 ∂P) ≤ M) :
    ‖Q a b f‖ ^ 2 ≤ ((b:ℝ)-a)*M := by
  let _ : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let hInt := FiniteIntervalScalarProcessL2.memLp_clip P a b u hU hLp M hM
  have he : (Q a b f).val = hInt.toLp _ := by
    apply Lp.ext
    filter_upwards [PAM.PredictableRestriction.interval_ae_eq D.filtration P a b f,
      hInt.coeFn_toLp, hrep] with q hq hq' hr
    change (Q a b f).val q = hInt.toLp _ q
    rw [hq, show hInt.toLp _ q = _ from hq']
    unfold FiniteIntervalScalarProcessL2.clip
    by_cases hqmem : q ∈ Ioc a b ×ˢ (univ : Set Ω)
    · have hn : q ∈ Ioc (0:ℝ≥0) T ×ˢ (univ : Set Ω) :=
        ⟨⟨(show (0:ℝ≥0) ≤ a from bot_le).trans_lt hqmem.1.1, hqmem.1.2.trans hbT⟩, hqmem.2⟩
      simp only [indicator_of_mem hqmem, hr, FiniteHorizonScalarProcessL2.clip,
        indicator_of_mem hn]
    · simp only [indicator_of_notMem hqmem]
  change ‖(Q a b f).val‖ ^ 2 ≤ _
  rw [he]
  exact FiniteIntervalScalarProcessL2.norm_sq_clip P a b hab u hU hLp M hM

theorem ito_norm_interval (a b T : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T) :
    ‖(Q a b).comp (GivenItoVolterraLinear.operator D basis T)‖ ≤ Real.sqrt ((b:ℝ)-a) := by
  have hd : 0 ≤ (b:ℝ)-a := sub_nonneg.mpr hab
  apply ((Q a b).comp (GivenItoVolterraLinear.operator D basis T)).opNorm_le_bound
    (Real.sqrt_nonneg _)
  intro u
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hd]
  exact interval_norm_sq D a b T hab hbT (GivenItoVolterra.process D basis u) _
    (GivenItoVolterra.field_ae D basis T u) (GivenItoVolterra.measurable_process D basis u)
    (GivenItoVolterra.memLp_process D basis u) _ (fun t _ ↦ GivenItoVolterra.section_sq_le D basis u t)

omit [CompleteSpace H] in
theorem drift_norm_interval (a b T : ℝ≥0) (hab : a ≤ b) (hbT : b ≤ T) :
    ‖(Q a b).comp (GivenTimeVolterraLinear.operator D T)‖ ≤
      Real.sqrt ((b:ℝ)-a) * Real.sqrt T := by
  have hd : 0 ≤ (b:ℝ)-a := sub_nonneg.mpr hab
  apply ((Q a b).comp (GivenTimeVolterraLinear.operator D T)).opNorm_le_bound
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  intro u
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg _))).mp
  simp only [mul_pow, Real.sq_sqrt hd, Real.sq_sqrt T.coe_nonneg, mul_assoc]
  exact interval_norm_sq D a b T hab hbT (GivenTimeVolterra.process D u) _
    (GivenTimeVolterra.field_ae D T u) (GivenTimeVolterra.measurable_process D u)
    (fun t ↦ (GivenTimeVolterra.section_bound D u t).1) _ (fun t ht ↦
      (GivenTimeVolterra.section_bound D u t).2.trans
        (mul_le_mul_of_nonneg_right (show (t:ℝ) ≤ T from ht.2.trans hbT) (sq_nonneg _)))

end BCCK.GivenVolterraIntervalBounds

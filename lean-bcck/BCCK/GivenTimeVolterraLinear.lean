module

public import BCCK.GivenTimeVolterra

/-! # Linearity of the bounded original drift time primitive -/

@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option quotPrecheck false

namespace BCCK.GivenTimeVolterraLinear

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)

local notation "ν" => PAM.HilbertStepEnergy.timeMeasure.prod P
local notation "ρ" t => volume.restrict (Ioc (0:ℝ) (t:ℝ))
local notation "Output" => lpMeas ℝ ℝ D.filtration.predictable 2 ν
local notation "I" => GivenTimeVolterra.process D
local notation "F" => GivenTimeVolterra.field D

theorem represent_add (u v : Output) :
    GivenTimeVolterra.represent D (u+v) =ᵐ[ν]
      fun q ↦ GivenTimeVolterra.represent D u q + GivenTimeVolterra.represent D v q := by
  exact (GivenTimeVolterra.represent_ae D (u+v)).symm.trans
    ((Lp.coeFn_add u.val v.val).trans
      ((GivenTimeVolterra.represent_ae D u).add (GivenTimeVolterra.represent_ae D v)))

theorem represent_smul (c : ℝ) (u : Output) :
    GivenTimeVolterra.represent D (c • u) =ᵐ[ν]
      fun q ↦ c • GivenTimeVolterra.represent D u q := by
  exact (GivenTimeVolterra.represent_ae D (c • u)).symm.trans
    ((Lp.coeFn_smul c u.val).trans ((GivenTimeVolterra.represent_ae D u).const_smul c))

theorem process_add (u v : Output) (t : ℝ≥0) :
    I (u + v) t =ᵐ[P] fun ω ↦ I u t ω + I v t ω := by
  let _ : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hpos := (represent_add D u v).filter_mono
    (ae_mono (Measure.prod_mono
      (Measure.restrict_le_self (μ := PAM.HilbertStepEnergy.timeMeasure) (s := Ioc 0 t))
      (le_refl P)))
  have hg := (GivenTimeVolterra.time_preserving (P := P) t).quasiMeasurePreserving.ae hpos
  have hs := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap :
      MeasurePreserving Prod.swap (P.prod (ρ t)) ((ρ t).prod P)).quasiMeasurePreserving.ae hg)
  have hu := ((GivenTimeVolterra.memLp_real D u t).integrable (by norm_num)).prod_left_ae
  have hv := ((GivenTimeVolterra.memLp_real D v t).integrable (by norm_num)).prod_left_ae
  filter_upwards [hs, hu, hv, GivenTimeVolterra.process_ae_all D (u+v),
    GivenTimeVolterra.process_ae_all D u, GivenTimeVolterra.process_ae_all D v]
    with ω hω hi hj h₀ h₁ h₂
  rw [h₀ t, h₁ t, h₂ t, ← integral_add hi hj]
  exact integral_congr_ae hω

theorem process_smul (c : ℝ) (u : Output) (t : ℝ≥0) :
    I (c • u) t =ᵐ[P] fun ω ↦ c • I u t ω := by
  let _ : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hpos := (represent_smul D c u).filter_mono
    (ae_mono (Measure.prod_mono
      (Measure.restrict_le_self (μ := PAM.HilbertStepEnergy.timeMeasure) (s := Ioc 0 t))
      (le_refl P)))
  have hg := (GivenTimeVolterra.time_preserving (P := P) t).quasiMeasurePreserving.ae hpos
  have hs := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap :
      MeasurePreserving Prod.swap (P.prod (ρ t)) ((ρ t).prod P)).quasiMeasurePreserving.ae hg)
  filter_upwards [hs, GivenTimeVolterra.process_ae_all D (c • u),
    GivenTimeVolterra.process_ae_all D u] with ω hω h₀ h₁
  rw [h₀ t, h₁ t, ← integral_smul]
  exact integral_congr_ae hω

theorem field_add (T : ℝ≥0) (u v : Output) :
    F T (u + v) = F T u + F T v := by
  let _ : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have ha : ∀ᵐ q : ℝ≥0 × Ω ∂ν, I (u+v) q.1 q.2 = I u q.1 q.2 + I v q.1 q.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (GivenTimeVolterra.measurable_process D (u+v))
      ((GivenTimeVolterra.measurable_process D u).add
        (GivenTimeVolterra.measurable_process D v)))).2
      (ae_of_all _ (process_add D u v))
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [ha, GivenTimeVolterra.field_ae D T (u+v),
    GivenTimeVolterra.field_ae D T u, GivenTimeVolterra.field_ae D T v,
    Lp.coeFn_add (F T u).val (F T v).val] with q hq h₀ h₁ h₂ h₃
  change (F T (u+v)).val q = ((F T u).val + (F T v).val) q
  simp only [h₀, h₃, Pi.add_apply, h₁, h₂, FiniteHorizonScalarProcessL2.clip]
  by_cases hi : q ∈ Ioc 0 T ×ˢ (univ : Set Ω)
  · simp only [indicator_of_mem hi]
    exact hq
  · simp only [indicator_of_notMem hi, add_zero]

theorem field_smul (T : ℝ≥0) (c : ℝ) (u : Output) :
    F T (c • u) = c • F T u := by
  let _ : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have ha : ∀ᵐ q : ℝ≥0 × Ω ∂ν, I (c • u) q.1 q.2 = c • I u q.1 q.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (GivenTimeVolterra.measurable_process D (c • u))
      ((GivenTimeVolterra.measurable_process D u).const_smul c))).2
      (ae_of_all _ (process_smul D c u))
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [ha, GivenTimeVolterra.field_ae D T (c • u),
    GivenTimeVolterra.field_ae D T u,
    Lp.coeFn_smul c (F T u).val] with q hq h₀ h₁ h₂
  change (F T (c • u)).val q = (c • (F T u).val) q
  simp only [h₀, h₂, Pi.smul_apply, h₁, FiniteHorizonScalarProcessL2.clip]
  by_cases hi : q ∈ Ioc 0 T ×ˢ (univ : Set Ω)
  · simp only [indicator_of_mem hi]
    exact hq
  · simp only [indicator_of_notMem hi, smul_zero]

/-- The clipped original drift primitive as an actual bounded predictable operator. -/
def operator (T : ℝ≥0) : Output →L[ℝ] Output :=
  ({ toFun := F T
     map_add' := field_add D T
     map_smul' := field_smul D T } : Output →ₗ[ℝ] Output).mkContinuous
    (T:ℝ) (GivenTimeVolterra.norm_field D T)

theorem norm_operator_le (T : ℝ≥0) : ‖operator D T‖ ≤ T :=
  LinearMap.mkContinuous_norm_le _ T.coe_nonneg _

end BCCK.GivenTimeVolterraLinear

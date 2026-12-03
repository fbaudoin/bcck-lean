module
public import BCCK.RestartTargetSubtraction

/-! Fixed-parameter a.s. versions preserve the actual scalar cutoff integrals. -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
set_option quotPrecheck false
namespace BCCK.RestartEndpointTermCongruence

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] (μ : Measure X) [SigmaFinite μ]
  {P : Measure Ω} [P.IsComplete]

omit [P.IsComplete] in
/-- Jointly measurable fields with matching fixed-endpoint classes have matching spatial sections. -/
theorem raw_sections [SigmaFinite P]
    (f g : (ℝ × Ω) × X → ℝ) (hf : Measurable f) (hg : Measurable g)
    (h : ∀ t : ℝ≥0, ∀ y, (fun ω ↦ f (((t:ℝ),ω),y)) =ᵐ[P] fun ω ↦ g (((t:ℝ),ω),y)) :
    ∀ᵐ q ∂PAM.HilbertStepEnergy.timeMeasure.prod P,
      (fun y ↦ f (((q.1:ℝ),q.2),y)) =ᵐ[μ] fun y ↦ g (((q.1:ℝ),q.2),y) := by
  have hmap : Measurable (WhiteScalarProduct.timeMap (Ω := Ω) (X := X)) :=
    ((measurable_coe_nnreal_real.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd
  have hM := measurableSet_eq_fun (hf.comp hmap) (hg.comp hmap)
  have hQ (t : ℝ≥0) : ∀ᵐ ω ∂P, (fun y ↦ f (((t:ℝ),ω),y)) =ᵐ[μ] fun y ↦ g (((t:ℝ),ω),y) := by
    have hm : Measurable (fun q : X × Ω ↦ (((t:ℝ),q.2),q.1)) :=
      (measurable_const.prodMk measurable_snd).prodMk measurable_fst
    exact (Measure.ae_ae_comm (μ := μ) (ν := P) (measurableSet_eq_fun (hf.comp hm)
      (hg.comp hm))).mp (ae_of_all μ (h t))
  have hmAssoc : Measurable (fun q : ℝ≥0 × (Ω × X) ↦ ((q.1,q.2.1),q.2.2)) := by fun_prop
  have hM' : MeasurableSet {q : ℝ≥0 × (Ω × X) |
      f (((q.1:ℝ),q.2.1),q.2.2) = g (((q.1:ℝ),q.2.1),q.2.2)} := hM.preimage hmAssoc
  have hY (t : ℝ≥0) : ∀ᵐ q ∂P.prod μ,
      f (((t:ℝ),q.1),q.2) = g (((t:ℝ),q.1),q.2) :=
    (Measure.ae_prod_iff_ae_ae (hM'.preimage (measurable_const.prodMk measurable_id))).mpr (hQ t)
  have hμ := (Measure.ae_prod_iff_ae_ae hM').mpr
    (ae_of_all PAM.HilbertStepEnergy.timeMeasure hY)
  exact Measure.ae_ae_of_ae_prod
    ((measurePreserving_prodAssoc PAM.HilbertStepEnergy.timeMeasure P μ).quasiMeasurePreserving.ae hμ)

section White
variable (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space (Lp ℝ 2 μ)))
  (e f : WhiteScalarTerms.Term μ D)

theorem white (hT : e.horizon = f.horizon)
    (h : ∀ t : ℝ≥0, ∀ y, (fun ω ↦ e.field (((t:ℝ),ω),y)) =ᵐ[P]
      fun ω ↦ f.field (((t:ℝ),ω),y)) :
    WhiteScalarTerms.value basis e =ᵐ[P] WhiteScalarTerms.value basis f := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  apply WhiteScalarTerms.value_ae_of_physical_eq basis e f
  have hs := raw_sections μ e.field f.field e.measurable_field f.measurable_field h
  have hm (t : WhiteScalarTerms.Term μ D) : Measurable (WhiteScalarTerms.physical t) := by
    have hmap := (WhiteScalarProduct.measurePreserving_timeMap μ P).measurable
    exact (Measurable.ite (measurableSet_le measurable_fst.fst measurable_const)
      t.measurable_field measurable_const).comp hmap
  have hQ : (fun q ↦ WhiteScalarTerms.physical e q) =ᵐ[(PAM.HilbertStepEnergy.timeMeasure.prod P).prod μ]
      WhiteScalarTerms.physical f := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (hm e) (hm f))).mpr
    filter_upwards [hs] with q hq
    filter_upwards [hq] with y hy
    simp only [WhiteScalarTerms.physical,WhiteScalarProduct.physical, WhiteScalarProduct.cutoff,hT]
    split
    · exact hy
    · rfl
  exact hQ
end White

section Colored
variable {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
  (D : IsonormalData.Data (AdmissibleJointFields.Hilbert μ hK) Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space (AdmissibleJointFields.Hilbert μ hK)))
  (e f : ColoredScalarTerms.Term μ hK D)

theorem colored (hT : e.horizon = f.horizon)
    (h : ∀ t : ℝ≥0, ∀ y, (fun ω ↦ e.field (((t:ℝ),ω),y)) =ᵐ[P]
      fun ω ↦ f.field (((t:ℝ),ω),y)) :
    ColoredScalarTerms.value basis e =ᵐ[P] ColoredScalarTerms.value basis f := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  apply ColoredScalarTerms.value_ae_of_physical_eq basis e f
  have hs := raw_sections μ e.field f.field e.measurable_field f.measurable_field h
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (ColoredTermLinearity.measurable_physical e) (ColoredTermLinearity.measurable_physical f))).mpr
  filter_upwards [hs] with q hq
  apply Eventually.of_forall
  intro y
  simp only [ColoredScalarTerms.physical,ColoredScalarProduct.physical,WhiteScalarProduct.timeMap,
    AdmissibleJointFields.physical,AdmissiblePotential.potential,hT]
  split
  · exact integral_congr_ae (hq.mono (fun z hz ↦ congrArg ((K y z).toReal * ·) hz))
  · rfl
end Colored

end BCCK.RestartEndpointTermCongruence

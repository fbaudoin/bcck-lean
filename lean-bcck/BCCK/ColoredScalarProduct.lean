module
public import BCCK.FiniteAdaptedTarget
public import BCCK.GivenScalarIntegral
public import BCCK.WhiteScalarProduct

/-! # The original finite colored predictable target has the literal signed potential -/
@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
set_option quotPrecheck false
namespace BCCK.ColoredScalarProduct

/-- A local statement on the exact real source window transfers to original nonnegative time. -/
theorem ae_window {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (T : ℝ≥0) {F : ℝ × Ω → Prop}
    (h : ∀ᵐ q ∂(GivenScalarIntegral.timeMeasure T).prod P, F q) :
    ∀ᵐ q : ℝ≥0 × Ω ∂PAM.HilbertStepEnergy.timeMeasure.prod P, q.1 ≤ T → F ((q.1 : ℝ),q.2) := by
  have hm : (TemporalNoise.timeMeasure.prod P).restrict (Iic (T : ℝ) ×ˢ (univ : Set Ω)) =
      (GivenScalarIntegral.timeMeasure T).prod P := by
    rw [← Measure.restrict_prod_eq_prod_univ,TemporalNoise.timeMeasure,
      Measure.restrict_restrict measurableSet_Iic,inter_comm,Ioi_inter_Iic,
      GivenScalarIntegral.timeMeasure]
  have hl : ∀ᵐ q : ℝ × Ω ∂TemporalNoise.timeMeasure.prod P, q.1 ≤ (T : ℝ) → F q := by
    rw [← hm, ae_restrict_iff' (measurableSet_Iic.prod MeasurableSet.univ)] at h
    exact h.mono (fun q hq ht ↦ hq ⟨ht,mem_univ _⟩)
  have ht := (PositiveTimeL2Equivalence.measurePreserving_coe.prod
    (MeasurePreserving.id P)).quasiMeasurePreserving.ae hl
  exact ht.mono (fun q hq hT ↦ hq (by exact_mod_cast hT))

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
  {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (AdmissibleJointFields.Hilbert μ hK) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (AdmissibleJointFields.Hilbert μ hK)))
  (T : ℝ≥0) (Φ : (ℝ × Ω) × X → ℝ)
  (hphysical : MemLp (AdmissibleJointFields.physical μ (K := K) Φ) 2
    (((GivenScalarIntegral.timeMeasure T).prod P).prod μ))
  (hΦ : Measurable Φ)
  (hadm : ∀ᵐ q ∂(GivenScalarIntegral.timeMeasure T).prod P,
    AdmissibleTests.Admissible μ K (fun x ↦ Φ (q,x)))
  (ha : ∀ᵐ t ∂GivenScalarIntegral.timeMeasure T, ∀ᵐ x ∂μ,
    AEStronglyMeasurable[D.filtration t.toNNReal] (fun ω ↦ Φ ((t,ω),x)) P)

local notation "ν" => PAM.HilbertStepEnergy.timeMeasure.prod P
local notation "νT" => (GivenScalarIntegral.timeMeasure T).prod P
local notation "H" => AdmissibleJointFields.Hilbert μ hK
local notation "J" => AdmissibleJointFields.spatial μ hK
local notation "PΦ" => AdmissibleJointFields.physical μ (K := K) Φ
local notation "f" => GivenScalarIntegral.field μ hK D T Φ hphysical
local notation "u" => GivenScalarIntegral.raw μ hK D T Φ hphysical
local notation "uM" => GivenScalarIntegral.stronglyMeasurable_raw μ hK D T Φ hphysical
local notation "uA" => GivenScalarIntegral.adapted_raw μ hK D T Φ hphysical hΦ hadm ha
local notation "uL" => GivenScalarIntegral.memLp_raw μ hK D T Φ hphysical

/-- Actual original predictable target obtained from the local signed-potential criterion. -/
def target : GivenChronologicalCreation.Target D :=
  FiniteAdaptedTarget.target D basis T u uM uA uL

/-- The original finite process coincides with its derived original target integral. -/
theorem integral_ae :
    GivenChronologicalCreation.integral D basis (target μ hK D basis T Φ hphysical hΦ hadm ha)
      =ᵐ[P] GivenScalarIntegral.process μ hK D basis T Φ hphysical hΦ hadm ha T :=
  (FiniteAdaptedTarget.process_ae D basis T u uM uA uL).symm

/-- The literal finite observed original signed potential on global nonnegative time. -/
def physical (q : (ℝ≥0 × Ω) × X) : ℝ :=
  if 0 < q.1.1 ∧ q.1.1 ≤ T then PΦ (WhiteScalarProduct.timeMap q) else 0

include hadm in
omit [P.IsComplete] in
/-- The exact local completion section has the original signed potential on almost every spatial section. -/
theorem local_sections :
    ∀ᵐ q ∂νT, (J (f q) : X → ℝ) =ᵐ[μ] (fun x ↦ PΦ (q,x)) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  filter_upwards [GivenScalarIntegral.field_sections μ hK D T Φ hphysical hadm] with q hq
  obtain ⟨hf,hq⟩ := hq
  let g : AdmissibleTests.space μ hK := ⟨fun x ↦ Φ (q,x),hf⟩
  rw [hq]
  exact (congrArg (fun v : Lp ℝ 2 μ ↦ (v : X → ℝ))
      (SobolevCompletion.realization_embed (AdmissiblePotential.transform μ hK) g)) ▸
        (AdmissiblePotential.transform_ae_eq μ hK g)

/-- The actual product realization keeps the literal original cutoff signed potential. -/
theorem product_ae :
    letI : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
    HilbertFieldRealization.product ν μ J (target μ hK D basis T Φ hphysical hΦ hadm ha).val
      =ᵐ[(ν).prod μ] physical (K := K) μ T Φ := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let F := (target μ hK D basis T Φ hphysical hΦ hadm ha).val
  have hF := NestedL2Sections.hilbert_sections ν μ J F
  have hcut := FiniteAdaptedTarget.target_ae D basis T u uM uA uL
  have hlocal := ae_window P T (local_sections μ hK D T Φ hphysical hadm)
  have hm : Measurable (physical (K := K) μ T Φ) := by
    apply Measurable.ite
    · exact (measurableSet_lt measurable_const measurable_fst.fst).inter
        (measurableSet_le measurable_fst.fst measurable_const)
    · exact (AdmissibleJointFields.measurable_physical μ hK hΦ).comp
        (WhiteScalarProduct.measurePreserving_timeMap μ P).measurable
    · exact measurable_const
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (HilbertFieldRealization.measurable_product ν μ J F) hm)).mpr
  filter_upwards [hF,hcut,hlocal] with q hq hc hl
  have hqc : F q = ((Ioc (0 : ℝ≥0) T ×ˢ (univ : Set Ω)).indicator (Function.uncurry u)) q := hc
  rw [hqc] at hq
  by_cases hqt : 0 < q.1 ∧ q.1 ≤ T
  · rw [indicator_of_mem (show q ∈ Ioc (0 : ℝ≥0) T ×ˢ (univ : Set Ω) from
      ⟨hqt,mem_univ _⟩)] at hq
    exact hq.trans ((hl hqt.2).mono (fun x hx ↦ by
      exact hx.trans (ite_eq_left hqt).symm))
  · rw [indicator_of_notMem (show q ∉ Ioc (0 : ℝ≥0) T ×ˢ (univ : Set Ω) from
      fun h ↦ hqt h.1),map_zero] at hq
    exact hq.trans ((Lp.coeFn_zero ℝ 2 μ).mono (fun x hx ↦ hx.trans (ite_eq_right hqt).symm))

end BCCK.ColoredScalarProduct

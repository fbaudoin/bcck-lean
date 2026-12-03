module
public import BCCK.WhiteProductNoise
public import BCCK.NestedL2Sections
public import BCCK.CoarserHilbertSections
public import BCCK.DeterministicTimeRepair
public import BCCK.AdaptedStochasticIntegral

/-! # Actual original scalar white integrands give Hilbert Ito integrals

The alpha-zero branch uses original scalar product L² and its actual canonical
nested equivalence. Scalar adaptation is required only a.e. in time and space;
no predictable Hilbert representative or pointwise-in-time sample L² is supplied.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace BCCK.WhiteScalarStochasticIntegral

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))
local instance : SigmaFinite TemporalNoise.timeMeasure :=
  inferInstanceAs (SigmaFinite (volume.restrict (Ioi (0 : ℝ))))

variable (Φ : (ℝ × IsonormalConstruction.Sample ι) × X → ℝ)
  (hLp : MemLp Φ 2 ((TemporalNoise.timeMeasure.prod (IsonormalConstruction.law ι)).prod μ))

/-- Actual original scalar product L² gives its canonical nested white spatial field. -/
def field : Lp (Lp ℝ 2 μ) 2 (TemporalNoise.timeMeasure.prod (IsonormalConstruction.law ι)) :=
  (NestedL2Equivalence.equivalence (TemporalNoise.timeMeasure.prod (IsonormalConstruction.law ι)) μ).symm
    (hLp.toLp Φ)

/-- Canonical spatial classes recover the literal original scalar field a.e. -/
theorem field_sections :
    ∀ᵐ q ∂TemporalNoise.timeMeasure.prod (IsonormalConstruction.law ι),
      (fun x => Φ (q, x)) =ᵐ[μ] (field μ Φ hLp q : X → ℝ) :=
  NestedL2Sections.raw_inverse_sections (TemporalNoise.timeMeasure.prod (IsonormalConstruction.law ι)) μ Φ hLp

/-- Original nonnegative-time reading of this actual nested L² class. -/
def raw (t : ℝ≥0) (ω : IsonormalConstruction.Sample ι) : Lp ℝ 2 μ := field μ Φ hLp ((t : ℝ), ω)

/-- Joint Hilbert-valued strong measurability is derived from the actual nested class. -/
theorem stronglyMeasurable_raw :
    StronglyMeasurable (fun q : ℝ × IsonormalConstruction.Sample ι => raw μ Φ hLp q.1.toNNReal q.2) :=
  (Lp.stronglyMeasurable (field μ Φ hLp)).comp_measurable
    (((NNReal.continuous_coe.comp continuous_real_toNNReal).measurable.comp measurable_fst).prodMk measurable_snd)

/-- Positive-time transport preserves the original class under the original product measure. -/
theorem raw_ae :
    (fun q : ℝ × IsonormalConstruction.Sample ι => raw μ Φ hLp q.1.toNNReal q.2)
      =ᵐ[TemporalNoise.timeMeasure.prod (IsonormalConstruction.law ι)] field μ Φ hLp := by
  have ht : ∀ᵐ q : ℝ × IsonormalConstruction.Sample ι
      ∂TemporalNoise.timeMeasure.prod (IsonormalConstruction.law ι), 0 < q.1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_fst)).mpr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact Eventually.of_forall (fun _ => hr))
  filter_upwards [ht] with q hq
  simp only [raw, Real.coe_toNNReal q.1 hq.le]

variable (hΦ : Measurable Φ)
  (ha : ∀ᵐ r ∂TemporalNoise.timeMeasure, ∀ᵐ x ∂μ,
    AEStronglyMeasurable[TemporalNoise.filtration basis r] (fun ω => Φ ((r, ω), x))
      (IsonormalConstruction.law ι))

include hΦ ha in
/-- Scalar coarse adaptation gives actual Hilbert coarse adaptation only at a.e. time, as required. -/
theorem adapted_ae :
    ∀ᵐ r ∂TemporalNoise.timeMeasure,
      AEStronglyMeasurable[PredictableSigma.filtration basis r.toNNReal]
        (raw μ Φ hLp r.toNNReal) (IsonormalConstruction.law ι) := by
  have hi : Integrable (fun q : ℝ × IsonormalConstruction.Sample ι => ‖field μ Φ hLp q‖ ^ 2)
      (TemporalNoise.timeMeasure.prod (IsonormalConstruction.law ι)) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (field μ Φ hLp))).mp (Lp.memLp _)
  filter_upwards [hi.prod_right_ae, Measure.ae_ae_of_ae_prod (field_sections μ Φ hLp), ha,
    ae_restrict_mem measurableSet_Ioi] with r hir hsr har hpos
  have hMem : MemLp (fun ω => field μ Φ hLp (r, ω)) 2 (IsonormalConstruction.law ι) :=
    (memLp_two_iff_integrable_sq_norm
      ((Lp.stronglyMeasurable (field μ Φ hLp)).comp_measurable measurable_prodMk_left).aestronglyMeasurable).mpr hir
  have hc := CoarserHilbertSections.aestronglyMeasurable μ (IsonormalConstruction.law ι)
    (LinearIsometry.id : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ) (fun ω => field μ Φ hLp (r, ω)) hMem
    (fun q : IsonormalConstruction.Sample ι × X => Φ ((r, q.1), q.2))
    (hΦ.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)) hsr
    (TemporalNoise.filtration basis r) ((TemporalNoise.filtration basis).le r) har
  have he : raw μ Φ hLp r.toNNReal = (fun ω => field μ Φ hLp (r, ω)) := by
    funext ω
    change field μ Φ hLp ((r.toNNReal : ℝ), ω) = field μ Φ hLp (r, ω)
    rw [Real.coe_toNNReal r hpos.le]
  rw [he]
  change AEStronglyMeasurable[TemporalNoise.filtration basis (r.toNNReal : ℝ)]
    (fun ω => field μ Φ hLp (r, ω)) (IsonormalConstruction.law ι)
  exact Eq.mp (congrArg (fun s : ℝ => AEStronglyMeasurable[TemporalNoise.filtration basis s]
    (fun ω => field μ Φ hLp (r, ω)) (IsonormalConstruction.law ι)) (Real.coe_toNNReal r hpos.le).symm) hc

/-- The actual deterministic null-time repair of the original white field. -/
def repaired : ℝ≥0 → IsonormalConstruction.Sample ι → Lp ℝ 2 μ :=
  DeterministicTimeRepair.repair (PredictableSigma.filtration basis) (raw μ Φ hLp)

/-- Original joint strong measurability survives the deterministic measurable repair. -/
theorem stronglyMeasurable_repaired :
    StronglyMeasurable (fun q : ℝ × IsonormalConstruction.Sample ι => repaired μ basis Φ hLp q.1.toNNReal q.2) :=
  DeterministicTimeRepair.stronglyMeasurable_repair (PredictableSigma.filtration basis) _ (stronglyMeasurable_raw μ Φ hLp)

/-- Literal adaptation at every time is derived, including the repaired zero section. -/
theorem stronglyAdapted_repaired : StronglyAdapted (PredictableSigma.filtration basis) (repaired μ basis Φ hLp) :=
  DeterministicTimeRepair.stronglyAdapted_repair (PredictableSigma.filtration basis) _

include hΦ ha in
/-- The repaired original white field has exactly the same positive-time/sample class. -/
theorem repaired_ae :
    (fun q : ℝ × IsonormalConstruction.Sample ι => repaired μ basis Φ hLp q.1.toNNReal q.2)
      =ᵐ[TemporalNoise.timeMeasure.prod (IsonormalConstruction.law ι)] field μ Φ hLp :=
  (DeterministicTimeRepair.repair_ae (PredictableSigma.filtration basis) _ (IsonormalConstruction.law ι)
    (stronglyMeasurable_raw μ Φ hLp) (adapted_ae μ basis Φ hLp hΦ ha)).trans (raw_ae μ Φ hLp)

include hΦ ha in
/-- Local original energy is derived without any all-time sample L² condition. -/
theorem memLp_repaired_local (t : ℝ≥0) :
    MemLp (fun q : ℝ × IsonormalConstruction.Sample ι => repaired μ basis Φ hLp q.1.toNNReal q.2) 2
      ((volume.restrict (Ioc (0 : ℝ) t)).prod (IsonormalConstruction.law ι)) :=
  ((Lp.memLp (field μ Φ hLp)).ae_eq (repaired_ae μ basis Φ hLp hΦ ha).symm).mono_measure
    (Measure.prod_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) le_rfl)

include hΦ ha in
/-- The actual backward averages produce a conventional predictable white integrand. -/
theorem stronglyPredictable : IsStronglyPredictable (PredictableSigma.filtration basis)
    (AdaptedStochasticIntegral.representative (repaired μ basis Φ hLp)) :=
  AdaptedStochasticIntegral.stronglyPredictable_representative basis _
    (stronglyMeasurable_repaired μ basis Φ hLp) (stronglyAdapted_repaired μ basis Φ hLp)
    (memLp_repaired_local μ basis Φ hLp hΦ ha)

include hΦ ha in
/-- The conventional predictable representative retains the actual canonical white class. -/
theorem predictable_ae :
    (fun q : ℝ × IsonormalConstruction.Sample ι =>
      AdaptedStochasticIntegral.representative (repaired μ basis Φ hLp) q.1.toNNReal q.2)
        =ᵐ[TemporalNoise.timeMeasure.prod (IsonormalConstruction.law ι)] field μ Φ hLp :=
  (AdaptedStochasticIntegral.representative_ae (repaired μ basis Φ hLp)
    (stronglyMeasurable_repaired μ basis Φ hLp) (memLp_repaired_local μ basis Φ hLp hΦ ha)).trans
      (repaired_ae μ basis Φ hLp hΦ ha)

include hΦ ha in
/-- The predictable spatial L² sections are the literal original scalar white tests a.e. -/
theorem predictable_sections :
    ∀ᵐ q ∂TemporalNoise.timeMeasure.prod (IsonormalConstruction.law ι),
      (fun x => Φ (q, x)) =ᵐ[μ]
        (AdaptedStochasticIntegral.representative (H := Lp ℝ 2 μ) (repaired μ basis Φ hLp) q.1.toNNReal q.2 : X → ℝ) := by
  filter_upwards [predictable_ae μ basis Φ hLp hΦ ha, field_sections μ Φ hLp] with q he hs
  rw [he]
  exact hs

/-- Actual Ito process from the original scalar white integrand. -/
def process : ℝ≥0 → IsonormalConstruction.Sample ι → ℝ :=
  AdaptedStochasticIntegral.process basis (repaired μ basis Φ hLp)
    (stronglyMeasurable_repaired μ basis Φ hLp) (stronglyAdapted_repaired μ basis Φ hLp)
    (memLp_repaired_local μ basis Φ hLp hΦ ha)

/-- Every selected sample path of the original white-field integral is continuous. -/
theorem continuous_process (ω : IsonormalConstruction.Sample ι) :
    Continuous (fun t => process μ basis Φ hLp hΦ ha t ω) :=
  AdaptedStochasticIntegral.continuous_process basis _ _ _ _ ω

/-- The white scalar-field integral is a genuine martingale in its original completed natural past. -/
theorem martingale_process : Martingale (process μ basis Φ hLp hΦ ha)
    (PredictableSigma.filtration basis) (IsonormalConstruction.law ι) :=
  AdaptedStochasticIntegral.martingale_process basis _ _ _ _

/-- Exact original white Ito energy, with the actual spatial square integral. -/
theorem process_energy (t : ℝ≥0) :
    (∫ ω, process μ basis Φ hLp hΦ ha t ω ^ 2 ∂IsonormalConstruction.law ι) =
      ∫ q : ℝ × IsonormalConstruction.Sample ι, ∫ x, Φ (q, x) ^ 2 ∂μ
        ∂(volume.restrict (Ioc (0 : ℝ) t)).prod (IsonormalConstruction.law ι) := by
  have hm := memLp_repaired_local μ basis Φ hLp hΦ ha t
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have he := AdaptedStochasticIntegral.process_energy basis (repaired μ basis Φ hLp)
    (stronglyMeasurable_repaired μ basis Φ hLp) (stronglyAdapted_repaired μ basis Φ hLp)
    (memLp_repaired_local μ basis Φ hLp hΦ ha) t
  refine he.trans ((integral_integral_swap hi).symm.trans (integral_prod _ hi).symm) |>.trans ?_
  have hle : (volume.restrict (Ioc (0 : ℝ) (t : ℝ))).prod (IsonormalConstruction.law ι) ≤
      TemporalNoise.timeMeasure.prod (IsonormalConstruction.law ι) :=
    Measure.prod_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) le_rfl
  apply integral_congr_ae
  filter_upwards [(repaired_ae μ basis Φ hLp hΦ ha).filter_mono (ae_mono hle),
    (field_sections μ Φ hLp).filter_mono (ae_mono hle)] with q hq hs
  rw [hq, ← real_inner_self_eq_norm_sq, PAM.L2Pairing.inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [hs] with x hx
  rw [hx, pow_two]

end BCCK.WhiteScalarStochasticIntegral

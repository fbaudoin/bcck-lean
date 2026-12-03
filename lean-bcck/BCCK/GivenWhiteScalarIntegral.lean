module
public import BCCK.GivenFiniteAdaptedIntegral
public import BCCK.NestedL2Sections
public import BCCK.CoarserHilbertSections

/-! # Original given-noise white scalar integration on one finite horizon

The white branch constructs actual spatial L² sections from the literal scalar
product L² class on (0,T] × Ω × X. Scalar coarse adaptation derives Hilbert
adaptation only almost everywhere in time. The genuine finite-horizon integral
uses the original given noise and probability space, with no future energy,
Hilbert predictability, spatial separability or every-time sample L² premise.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace BCCK.GivenWhiteScalarIntegral

/-- The original finite-horizon real-time measure. -/
def timeMeasure (T : ℝ≥0) : Measure ℝ := volume.restrict (Ioc (0 : ℝ) T)
instance (T : ℝ≥0) : SigmaFinite (timeMeasure T) :=
  inferInstanceAs (SigmaFinite (volume.restrict (Ioc (0 : ℝ) T)))

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (Lp ℝ 2 μ)))
  (T : ℝ≥0) (Φ : (ℝ × Ω) × X → ℝ)
  (hLp : MemLp Φ 2 (((timeMeasure T).prod P).prod μ))

/-- The actual original scalar class determines its canonical nested spatial L² field. -/
def field : Lp (Lp ℝ 2 μ) 2 ((timeMeasure T).prod P) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  exact (NestedL2Equivalence.equivalence ((timeMeasure T).prod P) μ).symm (hLp.toLp Φ)

omit [P.IsComplete] in
/-- The nested spatial sections are the literal original scalar field almost everywhere. -/
theorem field_sections : ∀ᵐ q ∂(timeMeasure T).prod P,
    (fun x ↦ Φ (q, x)) =ᵐ[μ] (field μ D T Φ hLp q : X → ℝ) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  exact NestedL2Sections.raw_inverse_sections ((timeMeasure T).prod P) μ Φ hLp

/-- Nonnegative-time reading of the chosen local class; no future energy is asserted. -/
def raw (t : ℝ≥0) (ω : Ω) : Lp ℝ 2 μ := field μ D T Φ hLp ((t : ℝ), ω)

omit [P.IsComplete] in
/-- Joint Hilbert strong measurability follows from the actual local L² representative. -/
theorem stronglyMeasurable_raw :
    StronglyMeasurable (fun q : ℝ × Ω ↦ raw μ D T Φ hLp q.1.toNNReal q.2) :=
  (Lp.stronglyMeasurable (field μ D T Φ hLp)).comp_measurable
    (((NNReal.continuous_coe.comp continuous_real_toNNReal).measurable.comp
      measurable_fst).prodMk measurable_snd)

omit [P.IsComplete] in
/-- Reading positive time preserves exactly the original finite-horizon nested class. -/
theorem raw_ae : (fun q : ℝ × Ω ↦ raw μ D T Φ hLp q.1.toNNReal q.2)
    =ᵐ[(timeMeasure T).prod P] field μ D T Φ hLp := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have ht : ∀ᵐ q : ℝ × Ω ∂(timeMeasure T).prod P, q.1 ∈ Ioc (0 : ℝ) T :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).mpr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact Eventually.of_forall (fun _ ↦ hr))
  filter_upwards [ht] with q hq
  simp only [raw, Real.coe_toNNReal q.1 hq.1.le]

omit [P.IsComplete] in
/-- Actual local Hilbert energy is derived from the original scalar product L² condition. -/
theorem memLp_raw : MemLp (fun q : ℝ × Ω ↦ raw μ D T Φ hLp q.1.toNNReal q.2) 2
    ((timeMeasure T).prod P) :=
  (Lp.memLp (field μ D T Φ hLp)).ae_eq (raw_ae μ D T Φ hLp).symm

variable (hΦ : Measurable Φ)
  (ha : ∀ᵐ r ∂timeMeasure T, ∀ᵐ x ∂μ,
    AEStronglyMeasurable[D.filtration r.toNNReal] (fun ω ↦ Φ ((r, ω), x)) P)

include hΦ ha in
/-- Original scalar adaptation gives coarse spatial L² adaptation at almost every local time. -/
theorem adapted_raw : ∀ᵐ r ∂timeMeasure T,
    AEStronglyMeasurable[D.filtration r.toNNReal] (raw μ D T Φ hLp r.toNNReal) P := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hi : Integrable (fun q : ℝ × Ω ↦ ‖field μ D T Φ hLp q‖ ^ 2)
      ((timeMeasure T).prod P) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (field μ D T Φ hLp))).mp
      (Lp.memLp _)
  filter_upwards [hi.prod_right_ae, Measure.ae_ae_of_ae_prod (field_sections μ D T Φ hLp),
    ha, ae_restrict_mem measurableSet_Ioc] with r hir hsr har hpos
  have hMem : MemLp (fun ω ↦ field μ D T Φ hLp (r, ω)) 2 P :=
    (memLp_two_iff_integrable_sq_norm
      ((Lp.stronglyMeasurable (field μ D T Φ hLp)).comp_measurable
        measurable_prodMk_left).aestronglyMeasurable).mpr hir
  have hc := CoarserHilbertSections.aestronglyMeasurable μ P
    (LinearIsometry.id : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ)
    (fun ω ↦ field μ D T Φ hLp (r, ω)) hMem
    (fun q : Ω × X ↦ Φ ((r, q.1), q.2))
    (hΦ.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)) hsr
    (D.filtration r.toNNReal) (D.filtration.le r.toNNReal) har
  have he : raw μ D T Φ hLp r.toNNReal = (fun ω ↦ field μ D T Φ hLp (r, ω)) := by
    funext ω
    change field μ D T Φ hLp ((r.toNNReal : ℝ), ω) = field μ D T Φ hLp (r, ω)
    rw [Real.coe_toNNReal r hpos.1.le]
  rw [he]
  exact hc

/-- The actual finite-horizon white Ito integral on the original given Ω/P. -/
def process : ℝ≥0 → Ω → ℝ := GivenFiniteAdaptedIntegral.process D basis
  (raw μ D T Φ hLp) T (stronglyMeasurable_raw μ D T Φ hLp)
    (adapted_raw μ D T Φ hLp hΦ ha) (memLp_raw μ D T Φ hLp)

/-- Every selected path of the genuine original integral is continuous. -/
theorem continuous_process (ω : Ω) :
    Continuous (fun t ↦ process μ D basis T Φ hLp hΦ ha t ω) :=
  GivenFiniteAdaptedIntegral.continuous_process D basis _ _ _ _ _ ω

/-- The white scalar integral is a martingale in the original completed natural past. -/
theorem martingale_process :
    Martingale (process μ D basis T Φ hLp hΦ ha) D.filtration P :=
  GivenFiniteAdaptedIntegral.martingale_process D basis _ _ _ _ _

/-- Exact original white Ito energy at all times up to the supplied finite horizon. -/
theorem process_energy (t : ℝ≥0) (htT : t ≤ T) :
    (∫ ω, process μ D basis T Φ hLp hΦ ha t ω ^ 2 ∂P) =
      ∫ q : ℝ × Ω, ∫ x, Φ (q, x) ^ 2 ∂μ ∂(timeMeasure t).prod P := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  refine (GivenFiniteAdaptedIntegral.process_energy D basis (raw μ D T Φ hLp) T
    (stronglyMeasurable_raw μ D T Φ hLp) (adapted_raw μ D T Φ hLp hΦ ha)
    (memLp_raw μ D T Φ hLp) t htT).trans ?_
  have hle : (timeMeasure t).prod P ≤ (timeMeasure T).prod P :=
    Measure.prod_mono (Measure.restrict_mono
      (Ioc_subset_Ioc_right (show (t : ℝ) ≤ T from htT)) le_rfl) le_rfl
  apply integral_congr_ae
  filter_upwards [(raw_ae μ D T Φ hLp).filter_mono (ae_mono hle),
    (field_sections μ D T Φ hLp).filter_mono (ae_mono hle)] with q hraw hs
  rw [hraw, ← real_inner_self_eq_norm_sq, PAM.L2Pairing.inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [hs] with x hx
  rw [hx, pow_two]

end BCCK.GivenWhiteScalarIntegral

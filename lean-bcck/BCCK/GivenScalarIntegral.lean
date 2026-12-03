module
public import BCCK.GivenFiniteAdaptedIntegral
public import BCCK.AdmissibleTemporalAdaptation

/-! # Given-noise finite-horizon integration of original scalar full tests

The temporal completion class is constructed directly on the original finite
horizon from the weak signed-potential product L² criterion. No future spatial
membership, energy, Hilbert predictability or every-time sample L² is assumed.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace BCCK.GivenScalarIntegral

/-- The original one-horizon real-time measure. -/
def timeMeasure (T : ℝ≥0) : Measure ℝ := volume.restrict (Ioc (0 : ℝ) T)
instance (T : ℝ≥0) : SigmaFinite (timeMeasure T) := inferInstanceAs (SigmaFinite (volume.restrict (Ioc (0 : ℝ) T)))

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (AdmissibleJointFields.Hilbert μ hK) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (AdmissibleJointFields.Hilbert μ hK)))
  (T : ℝ≥0) (Φ : (ℝ × Ω) × X → ℝ)
  (hphysical : MemLp (AdmissibleJointFields.physical μ (K := K) Φ) 2 (((timeMeasure T).prod P).prod μ))

/-- Actual original finite-horizon covariance-completion field, recovered from its genuine signed potential. -/
def field : Lp (AdmissibleJointFields.Hilbert μ hK) 2 ((timeMeasure T).prod P) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  exact AdmissibleJointFields.field ((timeMeasure T).prod P) μ hK Φ hphysical

/-- Actual nonnegative-time reading of the local original class. Its unused future values require no energy. -/
def raw (t : ℝ≥0) (ω : Ω) : AdmissibleJointFields.Hilbert μ hK := field μ hK D T Φ hphysical ((t : ℝ), ω)

omit [P.IsComplete] in
/-- Hilbert joint strong measurability is derived from the actual local L² class. -/
theorem stronglyMeasurable_raw :
    StronglyMeasurable (fun q : ℝ × Ω => raw μ hK D T Φ hphysical q.1.toNNReal q.2) :=
  (Lp.stronglyMeasurable (field μ hK D T Φ hphysical)).comp_measurable
    (((NNReal.continuous_coe.comp continuous_real_toNNReal).measurable.comp measurable_fst).prodMk measurable_snd)

omit [P.IsComplete] in
/-- Reading positive time retains exactly the original local temporal class. -/
theorem raw_ae : (fun q : ℝ × Ω => raw μ hK D T Φ hphysical q.1.toNNReal q.2)
    =ᵐ[(timeMeasure T).prod P] field μ hK D T Φ hphysical := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have ht : ∀ᵐ q : ℝ × Ω ∂(timeMeasure T).prod P, q.1 ∈ Ioc (0 : ℝ) T :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).mpr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact Eventually.of_forall (fun _ => hr))
  filter_upwards [ht] with q hq
  simp only [raw, Real.coe_toNNReal q.1 hq.1.le]

omit [P.IsComplete] in
/-- The source field has actual local H energy, with no sample L² condition at every time. -/
theorem memLp_raw : MemLp (fun q : ℝ × Ω => raw μ hK D T Φ hphysical q.1.toNNReal q.2) 2 ((timeMeasure T).prod P) :=
  (Lp.memLp (field μ hK D T Φ hphysical)).ae_eq (raw_ae μ hK D T Φ hphysical).symm

variable (hΦ : Measurable Φ)
  (hadm : ∀ᵐ q ∂(timeMeasure T).prod P, AdmissibleTests.Admissible μ K (fun x => Φ (q, x)))
  (ha : ∀ᵐ r ∂timeMeasure T, ∀ᵐ x ∂μ,
    AEStronglyMeasurable[D.filtration r.toNNReal] (fun ω => Φ ((r, ω), x)) P)

include hadm in
omit [P.IsComplete] in
/-- The local temporal class consists of exactly the original full spatial covariance classes. -/
theorem field_sections : AdmissibleJointCorrespondence.Realizes ((timeMeasure T).prod P) μ hK Φ
    (field μ hK D T Φ hphysical) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  exact AdmissibleJointFields.field_sections ((timeMeasure T).prod P) μ hK hphysical hadm

include hΦ hadm ha in
/-- Original scalar adaptation derives local Hilbert adaptation only a.e. in original time. -/
theorem adapted_raw : ∀ᵐ r ∂timeMeasure T,
    AEStronglyMeasurable[D.filtration r.toNNReal] (raw μ hK D T Φ hphysical r.toNNReal) P := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hs := AdmissibleTemporalAdaptation.aestronglyMeasurable_sections (timeMeasure T) P μ hK Φ hΦ
    (field μ hK D T Φ hphysical) (field_sections μ hK D T Φ hphysical hadm)
    (fun r => D.filtration r.toNNReal) (fun r => D.filtration.le r.toNNReal) ha
  filter_upwards [hs, ae_restrict_mem measurableSet_Ioc] with r hr hpos
  have he : raw μ hK D T Φ hphysical r.toNNReal = (fun ω => field μ hK D T Φ hphysical (r, ω)) := by
    funext ω
    change field μ hK D T Φ hphysical ((r.toNNReal : ℝ), ω) = field μ hK D T Φ hphysical (r, ω)
    rw [Real.coe_toNNReal r hpos.1.le]
  rw [he]
  exact hr

/-- The actual finite-horizon Ito integral of the original scalar field on the GIVEN Ω/P. -/
def process : ℝ≥0 → Ω → ℝ := GivenFiniteAdaptedIntegral.process D basis
  (raw μ hK D T Φ hphysical) T (stronglyMeasurable_raw μ hK D T Φ hphysical)
    (adapted_raw μ hK D T Φ hphysical hΦ hadm ha) (memLp_raw μ hK D T Φ hphysical)

/-- Every selected original sample path of the integral is continuous. -/
theorem continuous_process (ω : Ω) : Continuous (fun t => process μ hK D basis T Φ hphysical hΦ hadm ha t ω) :=
  GivenFiniteAdaptedIntegral.continuous_process D basis _ _ _ _ _ ω

/-- Actual source scalar integration yields a genuine martingale in the same original completed past. -/
theorem martingale_process : Martingale (process μ hK D basis T Φ hphysical hΦ hadm ha) D.filtration P :=
  GivenFiniteAdaptedIntegral.martingale_process D basis _ _ _ _ _

/-- Exact original signed covariance Ito energy, requiring only the weak local signed-potential criterion. -/
theorem process_energy (t : ℝ≥0) (htT : t ≤ T) :
    (∫ ω, process μ hK D basis T Φ hphysical hΦ hadm ha t ω ^ 2 ∂P) =
      ∫ q : ℝ × Ω, ∫ y, ∫ z, Φ (q, y) * Φ (q, z) *
        (AdmissibleTests.covariance μ K y z).toReal ∂μ ∂μ ∂(timeMeasure t).prod P := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  refine (GivenFiniteAdaptedIntegral.process_energy D basis (raw μ hK D T Φ hphysical) T
    (stronglyMeasurable_raw μ hK D T Φ hphysical) (adapted_raw μ hK D T Φ hphysical hΦ hadm ha)
    (memLp_raw μ hK D T Φ hphysical) t htT).trans ?_
  have hle : (timeMeasure t).prod P ≤ (timeMeasure T).prod P :=
    Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right (show (t : ℝ) ≤ T from htT)) le_rfl) le_rfl
  apply integral_congr_ae
  filter_upwards [(raw_ae μ hK D T Φ hphysical).filter_mono (ae_mono hle),
    (field_sections μ hK D T Φ hphysical hadm).filter_mono (ae_mono hle)] with q hraw hclass
  obtain ⟨hq, he⟩ := hclass
  rw [hraw, ← real_inner_self_eq_norm_sq, he, SobolevCompletion.inner_embed]
  exact CovariancePairing.inner_transform μ hK ⟨fun y => Φ (q, y), hq⟩ ⟨fun y => Φ (q, y), hq⟩

end BCCK.GivenScalarIntegral

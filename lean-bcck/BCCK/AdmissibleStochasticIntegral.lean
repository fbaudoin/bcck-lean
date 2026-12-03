module
public import BCCK.AdmissibleTemporalAdaptation
public import BCCK.DeterministicTimeRepair
public import BCCK.AdaptedStochasticIntegral

/-! # Actual scalar full tests give adapted Hilbert stochastic integrals

The original scalar field supplies adaptation only a.e. in time and space.
The actual signed-potential product L² criterion supplies a temporal class;
coarser section measurability, deterministic null-time repair, and backward
averages construct the predictable integrand. No spatial Hilbert separability
or integrated absolute covariance-energy premise is imposed.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace BCCK.AdmissibleStochasticIntegral

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
variable {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (AdmissibleJointFields.Hilbert μ hK)))

local instance : SigmaFinite TemporalNoise.timeMeasure :=
  inferInstanceAs (SigmaFinite (volume.restrict (Ioi (0 : ℝ))))

variable (g : Lp (AdmissibleJointFields.Hilbert μ hK) 2 ((TemporalNoise.timeMeasure).prod (IsonormalConstruction.law ι)))

/-- The actual representative of the original temporal completion class at nonnegative time. -/
def raw (G : Lp (AdmissibleJointFields.Hilbert μ hK) 2 ((TemporalNoise.timeMeasure).prod (IsonormalConstruction.law ι))) (t : ℝ≥0) (ω : IsonormalConstruction.Sample ι) : (AdmissibleJointFields.Hilbert μ hK) := G ((t : ℝ), ω)

/-- Hilbert joint strong measurability is inherited from the actual L² class. -/
theorem stronglyMeasurable_raw :
    StronglyMeasurable (fun q : ℝ × IsonormalConstruction.Sample ι => raw μ hK g q.1.toNNReal q.2) :=
  (Lp.stronglyMeasurable g).comp_measurable
    (((NNReal.continuous_coe.comp continuous_real_toNNReal).measurable.comp measurable_fst).prodMk measurable_snd)

/-- The nonnegative-time transport retains the original actual temporal class a.e. -/
theorem raw_ae :
    (fun q : ℝ × IsonormalConstruction.Sample ι => raw μ hK g q.1.toNNReal q.2) =ᵐ[(TemporalNoise.timeMeasure).prod (IsonormalConstruction.law ι)] g := by
  have ht : ∀ᵐ q : ℝ × IsonormalConstruction.Sample ι ∂(TemporalNoise.timeMeasure).prod (IsonormalConstruction.law ι), 0 < q.1 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_fst)).mpr (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact Eventually.of_forall (fun _ => hr))
  filter_upwards [ht] with q hq
  simp only [raw, Real.coe_toNNReal q.1 hq.le]

/-- Original global temporal L² yields every required local energy condition. -/
theorem memLp_raw_local (t : ℝ≥0) :
    MemLp (fun q : ℝ × IsonormalConstruction.Sample ι => raw μ hK g q.1.toNNReal q.2) 2
      ((volume.restrict (Ioc (0 : ℝ) t)).prod (IsonormalConstruction.law ι)) :=
  ((Lp.memLp g).ae_eq (raw_ae μ hK g).symm).mono_measure
    (Measure.prod_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) le_rfl)

variable (Φ : (ℝ × IsonormalConstruction.Sample ι) × X → ℝ) (hΦ : Measurable Φ)
  (hg : AdmissibleJointCorrespondence.Realizes ((TemporalNoise.timeMeasure).prod (IsonormalConstruction.law ι)) μ hK Φ g)
  (ha : ∀ᵐ r ∂TemporalNoise.timeMeasure, ∀ᵐ x ∂μ,
    AEStronglyMeasurable[TemporalNoise.filtration basis r] (fun ω => Φ ((r, ω), x)) (IsonormalConstruction.law ι))

include hΦ hg ha in
/-- Actual scalar adaptation implies coarse adaptation of the original temporal class only a.e. in time. -/
theorem adapted_ae :
    ∀ᵐ r ∂TemporalNoise.timeMeasure, AEStronglyMeasurable[(PredictableSigma.filtration basis) r.toNNReal] (raw μ hK g r.toNNReal) (IsonormalConstruction.law ι) := by
  have hs := AdmissibleTemporalAdaptation.aestronglyMeasurable_sections TemporalNoise.timeMeasure (IsonormalConstruction.law ι) μ hK Φ hΦ g hg
    (fun r => TemporalNoise.filtration basis r) (fun r => (TemporalNoise.filtration basis).le r) ha
  filter_upwards [hs, ae_restrict_mem measurableSet_Ioi] with r hr hpos
  have he : raw μ hK g r.toNNReal = (fun ω => g (r, ω)) := by
    funext ω
    change g ((r.toNNReal : ℝ), ω) = g (r, ω)
    rw [Real.coe_toNNReal r hpos.le]
  rw [he]
  change AEStronglyMeasurable[TemporalNoise.filtration basis (r.toNNReal : ℝ)]
    (fun ω => g (r, ω)) (IsonormalConstruction.law ι)
  exact Eq.mp (congrArg (fun s : ℝ => AEStronglyMeasurable[TemporalNoise.filtration basis s]
    (fun ω => g (r, ω)) (IsonormalConstruction.law ι)) (Real.coe_toNNReal r hpos.le).symm) hr

/-- The actual deterministic null-time repair, not a postulated adapted representative. -/
def repaired : ℝ≥0 → IsonormalConstruction.Sample ι → (AdmissibleJointFields.Hilbert μ hK) :=
  DeterministicTimeRepair.repair (PredictableSigma.filtration basis) (raw μ hK g)

/-- The constructed repair is jointly strongly measurable in the original product. -/
theorem stronglyMeasurable_repaired :
    StronglyMeasurable (fun q : ℝ × IsonormalConstruction.Sample ι => repaired μ hK basis g q.1.toNNReal q.2) :=
  DeterministicTimeRepair.stronglyMeasurable_repair (PredictableSigma.filtration basis) _ (stronglyMeasurable_raw μ hK g)

/-- The constructed repair is literally strongly adapted at every time. -/
theorem stronglyAdapted_repaired : StronglyAdapted (PredictableSigma.filtration basis) (repaired μ hK basis g) :=
  DeterministicTimeRepair.stronglyAdapted_repair (PredictableSigma.filtration basis) _

include hΦ hg ha in
/-- The original full-test temporal class is retained under its actual time/sample measure. -/
theorem repaired_ae :
    (fun q : ℝ × IsonormalConstruction.Sample ι => repaired μ hK basis g q.1.toNNReal q.2) =ᵐ[(TemporalNoise.timeMeasure).prod (IsonormalConstruction.law ι)] g :=
  (DeterministicTimeRepair.repair_ae (PredictableSigma.filtration basis) _ (IsonormalConstruction.law ι) (stronglyMeasurable_raw μ hK g)
    (adapted_ae μ hK basis g Φ hΦ hg ha)).trans (raw_ae μ hK g)

include hΦ hg ha in
/-- All actual local energy bounds are derived, without pointwise-in-time sample L² assumptions. -/
theorem memLp_repaired_local (t : ℝ≥0) :
    MemLp (fun q : ℝ × IsonormalConstruction.Sample ι => repaired μ hK basis g q.1.toNNReal q.2) 2
      ((volume.restrict (Ioc (0 : ℝ) t)).prod (IsonormalConstruction.law ι)) :=
  ((Lp.memLp g).ae_eq (repaired_ae μ hK basis g Φ hΦ hg ha).symm).mono_measure
    (Measure.prod_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) le_rfl)

include hΦ hg ha in
/-- Actual backward averages construct a conventional predictable integrand for the original scalar field. -/
theorem stronglyPredictable : IsStronglyPredictable (PredictableSigma.filtration basis)
    (AdaptedStochasticIntegral.representative (repaired μ hK basis g)) :=
  AdaptedStochasticIntegral.stronglyPredictable_representative basis _
    (stronglyMeasurable_repaired μ hK basis g) (stronglyAdapted_repaired μ hK basis g)
    (memLp_repaired_local μ hK basis g Φ hΦ hg ha)

include hΦ hg ha in
/-- The constructed conventional predictable representative retains the original temporal class. -/
theorem predictable_ae :
    (fun q : ℝ × IsonormalConstruction.Sample ι =>
      AdaptedStochasticIntegral.representative (repaired μ hK basis g) q.1.toNNReal q.2)
        =ᵐ[(TemporalNoise.timeMeasure).prod (IsonormalConstruction.law ι)] g :=
  (AdaptedStochasticIntegral.representative_ae (repaired μ hK basis g)
    (stronglyMeasurable_repaired μ hK basis g)
    (memLp_repaired_local μ hK basis g Φ hΦ hg ha)).trans
      (repaired_ae μ hK basis g Φ hΦ hg ha)

include hΦ hg ha in
/-- The actual predictable representative consists of the original full-test classes a.e. -/
theorem predictable_sections :
    ∀ᵐ q ∂(TemporalNoise.timeMeasure).prod (IsonormalConstruction.law ι), ∃ hq : AdmissibleTests.Admissible μ K (fun y => Φ (q, y)),
      AdaptedStochasticIntegral.representative (repaired μ hK basis g) q.1.toNNReal q.2 =
        SobolevCompletion.embed (AdmissiblePotential.transform μ hK) ⟨fun y => Φ (q, y), hq⟩ := by
  filter_upwards [predictable_ae μ hK basis g Φ hΦ hg ha, hg] with q he hq
  obtain ⟨hqadm, hqeq⟩ := hq
  exact ⟨hqadm, he.trans hqeq⟩

/-- The actual continuous Ito integral associated with the original raw full-test field. -/
def process : ℝ≥0 → IsonormalConstruction.Sample ι → ℝ :=
  AdaptedStochasticIntegral.process basis (repaired μ hK basis g)
    (stronglyMeasurable_repaired μ hK basis g) (stronglyAdapted_repaired μ hK basis g)
    (memLp_repaired_local μ hK basis g Φ hΦ hg ha)

/-- Every selected integral sample path is continuous. -/
theorem continuous_process (ω : IsonormalConstruction.Sample ι) :
    Continuous (fun t => process μ hK basis g Φ hΦ hg ha t ω) :=
  AdaptedStochasticIntegral.continuous_process basis _ _ _ _ ω

/-- The integral is a genuine martingale on the same original completed natural filtration. -/
theorem martingale_process : Martingale (process μ hK basis g Φ hΦ hg ha) (PredictableSigma.filtration basis) (IsonormalConstruction.law ι) :=
  AdaptedStochasticIntegral.martingale_process basis _ _ _ _

/-- Genuine Ito energy is exactly the original temporal Hilbert-class energy. -/
theorem process_energy (t : ℝ≥0) :
    (∫ ω, process μ hK basis g Φ hΦ hg ha t ω ^ 2 ∂(IsonormalConstruction.law ι)) =
      ∫ q : ℝ × IsonormalConstruction.Sample ι, ‖g q‖ ^ 2
        ∂(volume.restrict (Ioc (0 : ℝ) t)).prod (IsonormalConstruction.law ι) := by
  have hm := memLp_repaired_local μ hK basis g Φ hΦ hg ha t
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have he := AdaptedStochasticIntegral.process_energy basis (repaired μ hK basis g)
    (stronglyMeasurable_repaired μ hK basis g) (stronglyAdapted_repaired μ hK basis g)
    (memLp_repaired_local μ hK basis g Φ hΦ hg ha) t
  refine he.trans ((integral_integral_swap hi).symm.trans (integral_prod _ hi).symm) |>.trans ?_
  apply integral_congr_ae
  exact ((repaired_ae μ hK basis g Φ hΦ hg ha).filter_mono (ae_mono
    (Measure.prod_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) le_rfl))).fun_comp
      (fun v : (AdmissibleJointFields.Hilbert μ hK) => ‖v‖ ^ 2)

/-- The same energy is the literal iterated signed covariance of the original full tests. -/
theorem process_covariance_energy (t : ℝ≥0) :
    (∫ ω, process μ hK basis g Φ hΦ hg ha t ω ^ 2 ∂(IsonormalConstruction.law ι)) =
      ∫ q : ℝ × IsonormalConstruction.Sample ι, ∫ y, ∫ z,
        Φ (q, y) * Φ (q, z) * (AdmissibleTests.covariance μ K y z).toReal ∂μ ∂μ
        ∂(volume.restrict (Ioc (0 : ℝ) t)).prod (IsonormalConstruction.law ι) := by
  rw [process_energy]
  apply integral_congr_ae
  have hle : (volume.restrict (Ioc (0 : ℝ) (t : ℝ))).prod (IsonormalConstruction.law ι) ≤
      TemporalNoise.timeMeasure.prod (IsonormalConstruction.law ι) :=
    Measure.prod_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) le_rfl
  have hl := hg.filter_mono (ae_mono hle)
  filter_upwards [hl] with q hq
  obtain ⟨hqadm, he⟩ := hq
  rw [← real_inner_self_eq_norm_sq, he, SobolevCompletion.inner_embed]
  exact CovariancePairing.inner_transform μ hK ⟨fun y => Φ (q, y), hqadm⟩ ⟨fun y => Φ (q, y), hqadm⟩

/-- The actual raw-scalar construction, using only the weak signed-potential product-L² criterion. -/
def scalarProcess
    (hphysical : MemLp (AdmissibleJointFields.physical μ (K := K) Φ) 2 (((TemporalNoise.timeMeasure).prod (IsonormalConstruction.law ι)).prod μ))
    (hadm : ∀ᵐ q ∂(TemporalNoise.timeMeasure).prod (IsonormalConstruction.law ι), AdmissibleTests.Admissible μ K (fun y => Φ (q, y))) :
    ℝ≥0 → IsonormalConstruction.Sample ι → ℝ :=
  process μ hK basis (AdmissibleJointFields.field ((TemporalNoise.timeMeasure).prod (IsonormalConstruction.law ι)) μ hK Φ hphysical) Φ hΦ
    (AdmissibleJointFields.field_sections ((TemporalNoise.timeMeasure).prod (IsonormalConstruction.law ι)) μ hK hphysical hadm) ha

/-- Actual scalar input gives a continuous integral without supplied Hilbert-valued measurability. -/
theorem continuous_scalarProcess
    (hphysical : MemLp (AdmissibleJointFields.physical μ (K := K) Φ) 2 (((TemporalNoise.timeMeasure).prod (IsonormalConstruction.law ι)).prod μ))
    (hadm : ∀ᵐ q ∂(TemporalNoise.timeMeasure).prod (IsonormalConstruction.law ι), AdmissibleTests.Admissible μ K (fun y => Φ (q, y)))
    (ω : IsonormalConstruction.Sample ι) :
    Continuous (fun t => scalarProcess μ hK basis Φ hΦ ha hphysical hadm t ω) :=
  continuous_process μ hK basis _ Φ hΦ _ ha ω

/-- The genuine original full-test scalar construction is a martingale in the original completed past. -/
theorem martingale_scalarProcess
    (hphysical : MemLp (AdmissibleJointFields.physical μ (K := K) Φ) 2 (((TemporalNoise.timeMeasure).prod (IsonormalConstruction.law ι)).prod μ))
    (hadm : ∀ᵐ q ∂(TemporalNoise.timeMeasure).prod (IsonormalConstruction.law ι), AdmissibleTests.Admissible μ K (fun y => Φ (q, y))) :
    Martingale (scalarProcess μ hK basis Φ hΦ ha hphysical hadm) (PredictableSigma.filtration basis) (IsonormalConstruction.law ι) :=
  martingale_process μ hK basis _ Φ hΦ _ ha

/-- Exact original covariance Ito energy for the weak signed-potential scalar construction. -/
theorem scalarProcess_energy
    (hphysical : MemLp (AdmissibleJointFields.physical μ (K := K) Φ) 2 (((TemporalNoise.timeMeasure).prod (IsonormalConstruction.law ι)).prod μ))
    (hadm : ∀ᵐ q ∂(TemporalNoise.timeMeasure).prod (IsonormalConstruction.law ι), AdmissibleTests.Admissible μ K (fun y => Φ (q, y))) (t : ℝ≥0) :
    (∫ ω, scalarProcess μ hK basis Φ hΦ ha hphysical hadm t ω ^ 2 ∂(IsonormalConstruction.law ι)) =
      ∫ q : ℝ × IsonormalConstruction.Sample ι, ∫ y, ∫ z,
        Φ (q, y) * Φ (q, z) * (AdmissibleTests.covariance μ K y z).toReal ∂μ ∂μ
        ∂(volume.restrict (Ioc (0 : ℝ) t)).prod (IsonormalConstruction.law ι) :=
  process_covariance_energy μ hK basis _ Φ hΦ _ ha t

end BCCK.AdmissibleStochasticIntegral

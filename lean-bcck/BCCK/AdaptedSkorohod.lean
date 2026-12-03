module
public import BCCK.CylinderSkorohod
public import BCCK.GivenFiniteAdaptedIntegral
public import PAM.PredictableRestriction

/-! # Original adapted coefficients have literal-cylinder divergence equal to their process

Actual null-time repair and backward averaging derive predictability. Their
proved original class equality identifies the constructed horizon target with
the literal ORIGINAL coefficient product class, read by genuine temporal Fubini.
Thus the actual continuous adapted process is the cylinder-defined divergence
of that original temporal class, not just an unrelated predictable target.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.AdaptedSkorohod
open FiniteWienerPolynomials
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "G" => HilbertNoisePresentation.unitMass (H := H)
local notation "N" => D.indexedNoise
local notation "SE" => HilbertNoisePresentation.equivalence basis
local notation "ν" => PAM.HilbertStepEnergy.timeMeasure.prod P

variable (u : ℝ≥0 → Ω → H)

omit [CompleteSpace H] [P.IsComplete] in
include D in
/-- Original positive-real-time L² yields actual NNReal-time L² by the proved measure transport. -/
theorem memLp_nn
    (hLp : MemLp (fun q : ℝ × Ω ↦ u q.1.toNNReal q.2) 2 (TemporalNoise.timeMeasure.prod P)) :
    MemLp (Function.uncurry u) 2 ν := by
  have hm := hLp.comp_measurePreserving (GivenAdaptedIntegral.measurePreserving_time D)
  change MemLp (fun q : ℝ≥0 × Ω ↦ u ((q.1 : ℝ).toNNReal) q.2) 2 ν at hm
  change MemLp (fun q : ℝ≥0 × Ω ↦ u q.1 q.2) 2 ν
  simpa only [Real.toNNReal_coe] using hm

/-- Actual original finite-horizon product class BEFORE any predictable representative is chosen. -/
def product
    (hLp : MemLp (fun q : ℝ × Ω ↦ u q.1.toNNReal q.2) 2 (TemporalNoise.timeMeasure.prod P))
    (t : ℝ≥0) : Lp H 2 ν :=
  ((memLp_nn D u hLp).indicator
    (measurableSet_Ioc.prod MeasurableSet.univ).nullMeasurableSet).toLp
      ((Ioc (0 : ℝ≥0) t ×ˢ (univ : Set Ω)).indicator (Function.uncurry u))

omit [CompleteSpace H] [P.IsComplete] in
/-- The constructed class is the literal restricted ORIGINAL adapted coefficient field. -/
theorem product_ae
    (hLp : MemLp (fun q : ℝ × Ω ↦ u q.1.toNNReal q.2) 2 (TemporalNoise.timeMeasure.prod P))
    (t : ℝ≥0) : product D u hLp t =ᵐ[ν]
      ((Ioc (0 : ℝ≥0) t ×ˢ (univ : Set Ω)).indicator (Function.uncurry u)) :=
  ((memLp_nn D u hLp).indicator
    (measurableSet_Ioc.prod MeasurableSet.univ).nullMeasurableSet).coeFn_toLp

/-- The ORIGINAL random temporal-Hilbert class, from genuine original product/time Fubini. -/
def temporal
    (hLp : MemLp (fun q : ℝ × Ω ↦ u q.1.toNNReal q.2) 2 (TemporalNoise.timeMeasure.prod P))
    (t : ℝ≥0) : Lp (TemporalNoise.Space H) 2 P := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  exact OriginalTemporalFubini.equivalence P (product D u hLp t)

variable
  (hu : StronglyMeasurable (fun q : ℝ × Ω ↦ u q.1.toNNReal q.2))
  (ha : ∀ᵐ r ∂TemporalNoise.timeMeasure,
    AEStronglyMeasurable[D.filtration r.toNNReal] (u r.toNNReal) P)
  (hLp : MemLp (fun q : ℝ × Ω ↦ u q.1.toNNReal q.2) 2 (TemporalNoise.timeMeasure.prod P))

/-- The actual generic class of the DERIVED predictable original representative. -/
def generic : PAM.ElementaryPredictableLp.Target G N :=
  GivenPredictableIntegral.integrand D basis
    (Function.uncurry (GivenAdaptedIntegral.representative D u))
    (GivenAdaptedIntegral.stronglyPredictable_representative D u hu ha hLp)
    (GivenAdaptedIntegral.memLp_representative D u hu ha hLp)

/-- The genuine original predictable horizon class, constructed rather than supplied. -/
def target (t : ℝ≥0) : GivenChronologicalCreation.Target D :=
  GivenChronologicalCreation.predictableEquivalence D basis
    (PAM.PredictableRestriction.horizon
      (PAM.SpatialNoiseFiltration.completedNatural (N).W (N).measurable P) P t
      (generic D basis u hu ha hLp))

include hu ha hLp in
/-- Original repair/averaging equality survives actual positive-time transport. -/
theorem representative_nn_ae :
    Function.uncurry (GivenAdaptedIntegral.representative D u) =ᵐ[ν] Function.uncurry u := by
  have hm := (GivenAdaptedIntegral.measurePreserving_time D).quasiMeasurePreserving.ae_eq_comp
    (GivenAdaptedIntegral.representative_ae D u hu ha hLp)
  change (fun q : ℝ≥0 × Ω ↦ GivenAdaptedIntegral.representative D u
    ((q.1 : ℝ).toNNReal) q.2) =ᵐ[ν] (fun q ↦ u ((q.1 : ℝ).toNNReal) q.2) at hm
  change (fun q : ℝ≥0 × Ω ↦ GivenAdaptedIntegral.representative D u q.1 q.2) =ᵐ[ν]
    (fun q ↦ u q.1 q.2)
  simpa only [Real.toNNReal_coe] using hm

/-- The derived target keeps the original horizon coefficients, product almost everywhere. -/
theorem target_ae (t : ℝ≥0) : (target D basis u hu ha hLp t).val =ᵐ[ν]
    ((Ioc (0 : ℝ≥0) t ×ˢ (univ : Set Ω)).indicator (Function.uncurry u)) := by
  let f := generic D basis u hu ha hLp
  let v := PAM.PredictableRestriction.horizon
    (PAM.SpatialNoiseFiltration.completedNatural (N).W (N).measurable P) P t f
  have hv := GivenChronologicalCreation.predictableEquivalence_ae D basis v
  have hh := PAM.PredictableRestriction.horizon_ae_eq
    (PAM.SpatialNoiseFiltration.completedNatural (N).W (N).measurable P) P t f
  have hf := GivenPredictableIntegral.rawClass_ae D basis
    (Function.uncurry (GivenAdaptedIntegral.representative D u))
    (GivenAdaptedIntegral.memLp_representative D u hu ha hLp)
  filter_upwards [hv,hh,hf,representative_nn_ae D u hu ha hLp] with q hv hh hf hr
  change (GivenChronologicalCreation.predictableEquivalence D basis v).val q = _
  rw [hv,hh]
  by_cases hq : q ∈ Ioc (0 : ℝ≥0) t ×ˢ (univ : Set Ω)
  · rw [indicator_of_mem hq, indicator_of_mem hq]
    change SE (GivenPredictableIntegral.rawClass D basis _ _ q) = _
    rw [hf,LinearIsometryEquiv.apply_symm_apply,hr]
  · rw [indicator_of_notMem hq,indicator_of_notMem hq,map_zero]

/-- Exact equality of actual original product classes, not merely equality of energies. -/
theorem target_eq_product (t : ℝ≥0) :
    (target D basis u hu ha hLp t).val = product D u hLp t :=
  Lp.ext ((target_ae D basis u hu ha hLp t).trans (product_ae D u hLp t).symm)

/-- The actual temporal reading is precisely the ORIGINAL coefficient class. -/
theorem reading_eq (t : ℝ≥0) :
    ChronologicalDivergenceSeries.reading D (target D basis u hu ha hLp t) =
      temporal D u hLp t := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  change OriginalTemporalFubini.equivalence P (target D basis u hu ha hLp t).val = _
  rw [target_eq_product]
  rfl

/-- The original horizon integral of the derived target is the same constructed integral. -/
theorem integral_target (t : ℝ≥0) :
    GivenChronologicalCreation.integral D basis (target D basis u hu ha hLp t) =
      PAM.HorizonStochasticIntegral.atTime G N t (generic D basis u hu ha hLp) := by
  change PAM.FullPredictableIntegral.integral G N
    ((GivenChronologicalCreation.predictableEquivalence D basis).symm
      ((GivenChronologicalCreation.predictableEquivalence D basis) _)) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  rfl

/-- The ACTUAL continuous adapted process retains the original horizon integral class. -/
theorem process_ae (t : ℝ≥0) : GivenAdaptedIntegral.process D basis u hu ha hLp t =ᵐ[P]
    GivenChronologicalCreation.integral D basis (target D basis u hu ha hLp t) := by
  rw [integral_target]
  exact PAM.ContinuousIntegralVersion.process_ae_eq G N (generic D basis u hu ha hLp) t

/-- The actual adapted process is the UNIQUE literal-cylinder divergence of its ORIGINAL field. -/
theorem exists_value (t : ℝ≥0) : ∃ Z : NoiseL2 D,
    CylinderSkorohod.Tests D (temporal D u hLp t) Z ∧
      Z.val =ᵐ[P] GivenAdaptedIntegral.process D basis u hu ha hLp t := by
  refine ⟨CylinderSkorohod.itoValue D basis (target D basis u hu ha hLp t), ?_, ?_⟩
  · rw [← reading_eq D basis u hu ha hLp t]
    exact CylinderSkorohod.predictable_tests D basis _
  · exact (process_ae D basis u hu ha hLp t).symm

/-- Any literal-cylinder divergence value of the original coefficients equals its process. -/
theorem value_ae (t : ℝ≥0) (Z : NoiseL2 D)
    (ht : CylinderSkorohod.Tests D (temporal D u hLp t) Z) :
    Z.val =ᵐ[P] GivenAdaptedIntegral.process D basis u hu ha hLp t := by
  obtain ⟨Z',hZ',he⟩ := exists_value D basis u hu ha hLp t
  rw [CylinderSkorohod.unique_value D basis _ Z Z' ht hZ']
  exact he

variable (T : ℝ≥0)
  (haT : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) T),
    AEStronglyMeasurable[D.filtration r.toNNReal] (u r.toNNReal) P)
  (hT : MemLp (fun q : ℝ × Ω ↦ u q.1.toNNReal q.2) 2
    ((volume.restrict (Ioc (0 : ℝ) T)).prod P))

/-- The original terminal temporal class uses only local energy through genuine zero extension. -/
def finiteTemporal : Lp (TemporalNoise.Space H) 2 P :=
  temporal D (GivenFiniteAdaptedIntegral.cutoff u T)
    (GivenFiniteAdaptedIntegral.memLp_cutoff D u T hT) T

omit [CompleteSpace H] [P.IsComplete] in
/-- The actual finite product class retains the ORIGINAL field on (0,T], without future energy. -/
theorem finite_product_ae :
    product D (GivenFiniteAdaptedIntegral.cutoff u T)
      (GivenFiniteAdaptedIntegral.memLp_cutoff D u T hT) T =ᵐ[ν]
        ((Ioc (0 : ℝ≥0) T ×ˢ (univ : Set Ω)).indicator (Function.uncurry u)) := by
  apply (product_ae D (GivenFiniteAdaptedIntegral.cutoff u T)
    (GivenFiniteAdaptedIntegral.memLp_cutoff D u T hT) T).trans
  apply Eventually.of_forall
  intro q
  by_cases hq : q ∈ Ioc (0 : ℝ≥0) T ×ˢ (univ : Set Ω)
  · simp only [indicator_of_mem hq, Function.uncurry, GivenFiniteAdaptedIntegral.cutoff,
      ite_eq_left hq.1.2]
  · simp only [indicator_of_notMem hq]

omit [P.IsComplete] in
/-- Inverse temporal Fubini gives exactly the original finite field class, not only its norm. -/
theorem finite_inverse_ae :
    letI : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
    (OriginalTemporalFubini.equivalence (H := H) P).symm (finiteTemporal D u T hT) =ᵐ[ν]
      ((Ioc (0 : ℝ≥0) T ×ˢ (univ : Set Ω)).indicator (Function.uncurry u)) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  change (OriginalTemporalFubini.equivalence (H := H) P).symm
    ((OriginalTemporalFubini.equivalence (H := H) P) _) =ᵐ[ν] _
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact finite_product_ae D u T hT

/-- ONLY finite-horizon energy/adaptation derive literal-cylinder divergence equal to the
ACTUAL finite-horizon continuous process of the original coefficients. -/
theorem finite_exists_value : ∃ Z : NoiseL2 D,
    CylinderSkorohod.Tests D (finiteTemporal D u T hT) Z ∧
      Z.val =ᵐ[P] GivenFiniteAdaptedIntegral.process D basis u T hu haT hT T :=
  exists_value D basis (GivenFiniteAdaptedIntegral.cutoff u T)
    (GivenFiniteAdaptedIntegral.stronglyMeasurable_cutoff u T hu)
    (GivenFiniteAdaptedIntegral.adapted_cutoff D u T haT)
    (GivenFiniteAdaptedIntegral.memLp_cutoff D u T hT) T

/-- Every cylinder-defined value of the ORIGINAL finite temporal class equals the actual process. -/
theorem finite_value_ae (Z : NoiseL2 D)
    (ht : CylinderSkorohod.Tests D (finiteTemporal D u T hT) Z) :
    Z.val =ᵐ[P] GivenFiniteAdaptedIntegral.process D basis u T hu haT hT T := by
  obtain ⟨Z',hZ',he⟩ := finite_exists_value D basis u hu T haT hT
  rw [CylinderSkorohod.unique_value D basis _ Z Z' ht hZ']
  exact he

include hu haT in
/-- Genuine adjoint membership for the original locally square-integrable adapted temporal class. -/
theorem finite_mem_domain : finiteTemporal D u T hT ∈
    (GaussianDivergence.divergence D basis).domain := by
  obtain ⟨Z,hZ,_⟩ := finite_exists_value D basis u hu T haT hT
  exact (CylinderSkorohod.domain_iff_exists_tests D basis _).mpr ⟨Z,hZ⟩

end BCCK.AdaptedSkorohod

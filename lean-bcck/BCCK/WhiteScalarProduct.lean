module
public import BCCK.SampleL2Sections
public import BCCK.ScalarSkorohod
public import BCCK.PositiveTimeL2Equivalence
/-! # The original finite white scalar integrand has its SAME physical predictable class

Genuine zero extension and original positive-time transport construct the
actual NN time/sample/spatial product class from ONE finite original horizon.
Canonical scalar Fubini and sample sections retain the original scalar field.
That class equals the product of the original local spatial-L² field, and the
predictable class derived by actual repair is the SAME class. Its original Itô
integral equals the actual original finite scalar process, with exact scaling.
No future energy, supplied predictability or extra moment envelope is assumed.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
namespace BCCK.WhiteScalarProduct
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) (P : Measure Ω) [SigmaFinite μ] [SigmaFinite P]
  (T : ℝ≥0) (Φ : (ℝ × Ω) × X → ℝ)

/-- The literal original scalar coefficient extended by zero beyond its one horizon. -/
def cutoff (q : (ℝ × Ω) × X) : ℝ := if q.1.1 ≤ T then Φ q else 0

/-- ONLY the original local physical L² condition yields actual global positive-time L². -/
theorem memLp_cutoff
    (hΦ : MemLp Φ 2 (((GivenWhiteScalarIntegral.timeMeasure T).prod P).prod μ)) :
    MemLp (cutoff T Φ) 2 ((TemporalNoise.timeMeasure.prod P).prod μ) := by
  have he : cutoff T Φ = ((Iic (T : ℝ) ×ˢ (univ : Set Ω)) ×ˢ (univ : Set X)).indicator Φ := by
    funext q
    by_cases hq : q.1.1 ≤ T <;> simp [cutoff,hq]
  rw [he]
  apply (memLp_indicator_iff_restrict
    ((measurableSet_Iic.prod MeasurableSet.univ).prod MeasurableSet.univ).nullMeasurableSet).mpr
  rw [← Measure.restrict_prod_eq_prod_univ, ← Measure.restrict_prod_eq_prod_univ,
    TemporalNoise.timeMeasure, Measure.restrict_restrict measurableSet_Iic,
    inter_comm, Ioi_inter_Iic]
  exact hΦ

/-- The actual original NN-to-real time reading, retaining samples and spatial points. -/
def timeMap (q : (ℝ≥0 × Ω) × X) : (ℝ × Ω) × X := (((q.1.1 : ℝ),q.1.2),q.2)

/-- The exact original three product measures are preserved by genuine positive-time reading. -/
theorem measurePreserving_timeMap : MeasurePreserving (timeMap (Ω := Ω) (X := X))
    ((PAM.HilbertStepEnergy.timeMeasure.prod P).prod μ)
    ((TemporalNoise.timeMeasure.prod P).prod μ) :=
  (PositiveTimeL2Equivalence.measurePreserving_coe.prod
    (MeasurePreserving.id P)).prod (MeasurePreserving.id μ)

/-- The SAME finite scalar coefficient on original NN time/sample/spatial coordinates. -/
def physical (q : (ℝ≥0 × Ω) × X) : ℝ := cutoff T Φ (timeMap q)

/-- The actual original scalar product class has finite L² norm with no future energy premise. -/
theorem memLp_physical
    (hΦ : MemLp Φ 2 (((GivenWhiteScalarIntegral.timeMeasure T).prod P).prod μ)) :
    MemLp (physical T Φ) 2 ((PAM.HilbertStepEnergy.timeMeasure.prod P).prod μ) :=
  (memLp_cutoff μ P T Φ hΦ).comp_measurePreserving (measurePreserving_timeMap μ P)

variable (hΦ : MemLp Φ 2 (((GivenWhiteScalarIntegral.timeMeasure T).prod P).prod μ))

/-- The canonical spatial-L²-valued class of the actual original physical coefficient. -/
def spatial : Lp (Lp ℝ 2 μ) 2 (PAM.HilbertStepEnergy.timeMeasure.prod P) :=
  (NestedL2Equivalence.equivalence (PAM.HilbertStepEnergy.timeMeasure.prod P) μ).symm
    ((memLp_physical μ P T Φ hΦ).toLp (physical T Φ))

/-- Scalar realization gives the SAME actual original physical product class. -/
theorem scalar_spatial :
    NestedL2Equivalence.equivalence (PAM.HilbertStepEnergy.timeMeasure.prod P) μ
      (spatial μ P T Φ hΦ) = (memLp_physical μ P T Φ hΦ).toLp (physical T Φ) :=
  (NestedL2Equivalence.equivalence (PAM.HilbertStepEnergy.timeMeasure.prod P) μ).apply_symm_apply _

/-- The actual original physical field as sample-L²-valued time/spatial sections. -/
def sample : Lp (Lp ℝ 2 P) 2 (PAM.HilbertStepEnergy.timeMeasure.prod μ) :=
  SampleL2Sections.equivalence PAM.HilbertStepEnergy.timeMeasure P μ (spatial μ P T Φ hΦ)

/-- Actual sample sections retain the original scalar coefficient AE in the original measures. -/
theorem sample_sections : ∀ᵐ q ∂PAM.HilbertStepEnergy.timeMeasure.prod μ,
    (sample μ P T Φ hΦ q : Ω → ℝ) =ᵐ[P] (fun ω ↦ physical T Φ ((q.1,ω),q.2)) := by
  have hs := SampleL2Sections.sections PAM.HilbertStepEnergy.timeMeasure P μ
    (spatial μ P T Φ hΦ)
  rw [scalar_spatial] at hs
  have hp := (SampleL2Sections.measurePreserving_shuffle
    PAM.HilbertStepEnergy.timeMeasure P μ).quasiMeasurePreserving.ae_eq_comp
    (memLp_physical μ P T Φ hΦ).coeFn_toLp
  have hp' := Measure.ae_ae_of_ae_prod hp
  filter_upwards [hs,hp'] with q hs hp
  exact hs.trans hp

/-- The actual original finite-horizon nested spatial class before any predictable repair. -/
def localField : Lp (Lp ℝ 2 μ) 2 ((GivenWhiteScalarIntegral.timeMeasure T).prod P) :=
  (NestedL2Equivalence.equivalence ((GivenWhiteScalarIntegral.timeMeasure T).prod P) μ).symm
    (hΦ.toLp Φ)

/-- The global class retains exactly the original local field, with genuine zero extension. -/
theorem spatial_original_ae : spatial μ P T Φ hΦ =ᵐ[PAM.HilbertStepEnergy.timeMeasure.prod P]
    (fun q ↦ if q.1 ≤ T then localField μ P T Φ hΦ ((q.1 : ℝ),q.2) else 0) := by
  have hl := NestedL2Sections.raw_inverse_sections
    ((GivenWhiteScalarIntegral.timeMeasure T).prod P) μ Φ hΦ
  have hm : (TemporalNoise.timeMeasure.prod P).restrict
      (Iic (T : ℝ) ×ˢ (univ : Set Ω)) = (GivenWhiteScalarIntegral.timeMeasure T).prod P := by
    rw [← Measure.restrict_prod_eq_prod_univ, TemporalNoise.timeMeasure,
      Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic,
      GivenWhiteScalarIntegral.timeMeasure]
  have hl' : ∀ᵐ q : ℝ × Ω ∂TemporalNoise.timeMeasure.prod P,
      q.1 ≤ (T : ℝ) → (fun x ↦ Φ (q,x)) =ᵐ[μ] (localField μ P T Φ hΦ q : X → ℝ) := by
    have hh : ∀ᵐ q ∂(TemporalNoise.timeMeasure.prod P).restrict
        (Iic (T : ℝ) ×ˢ (univ : Set Ω)),
        (fun x ↦ Φ (q,x)) =ᵐ[μ] (localField μ P T Φ hΦ q : X → ℝ) := by
      rw [hm]
      exact hl
    filter_upwards [(ae_restrict_iff' (measurableSet_Iic.prod MeasurableSet.univ)).mp hh]
      with q hq hqt
    exact hq ⟨hqt,mem_univ _⟩
  have hlNN := (PositiveTimeL2Equivalence.measurePreserving_coe.prod
    (MeasurePreserving.id P)).quasiMeasurePreserving.ae hl'
  have hs := NestedL2Sections.raw_inverse_sections
    (PAM.HilbertStepEnergy.timeMeasure.prod P) μ (physical T Φ) (memLp_physical μ P T Φ hΦ)
  filter_upwards [hlNN,hs] with q hl hs
  by_cases hq : q.1 ≤ T
  · rw [ite_eq_left hq]
    apply Lp.ext
    have hreal : (q.1 : ℝ) ≤ T := by exact_mod_cast hq
    have hl' := hl hreal
    change (fun y ↦ if (q.1 : ℝ) ≤ T then Φ (((q.1 : ℝ),q.2),y) else 0) =ᵐ[μ] _ at hs
    simp only [ite_eq_left hreal] at hs
    exact hs.symm.trans hl'
  · rw [ite_eq_right hq]
    apply Lp.ext
    have hreal : ¬ (q.1 : ℝ) ≤ T := by exact_mod_cast hq
    change (fun y ↦ if (q.1 : ℝ) ≤ T then Φ (((q.1 : ℝ),q.2),y) else 0) =ᵐ[μ] _ at hs
    simp only [ite_eq_right hreal] at hs
    exact hs.symm.trans (Lp.coeFn_zero ℝ 2 μ).symm

variable [P.IsComplete] (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)

omit [P.IsComplete] in
/-- The local class is the SAME original scalar integration field, not another realization. -/
theorem localField_eq : GivenWhiteScalarIntegral.field μ D T Φ hΦ = localField μ P T Φ hΦ := by
  rfl

omit [P.IsComplete] in
/-- The original finite adapted product class is exactly this canonical physical class. -/
theorem finite_product_eq :
    AdaptedSkorohod.product D
      (GivenFiniteAdaptedIntegral.cutoff (GivenWhiteScalarIntegral.raw μ D T Φ hΦ) T)
      (GivenFiniteAdaptedIntegral.memLp_cutoff D (GivenWhiteScalarIntegral.raw μ D T Φ hΦ) T
        (GivenWhiteScalarIntegral.memLp_raw μ D T Φ hΦ)) T = spatial μ P T Φ hΦ := by
  apply Lp.ext
  have hp := AdaptedSkorohod.finite_product_ae D (GivenWhiteScalarIntegral.raw μ D T Φ hΦ) T
    (GivenWhiteScalarIntegral.memLp_raw μ D T Φ hΦ)
  have hs := spatial_original_ae μ P T Φ hΦ
  have hpos : ∀ᵐ s : ℝ≥0 ∂PAM.HilbertStepEnergy.timeMeasure, (0 : ℝ) < (s : ℝ) :=
    PositiveTimeL2Equivalence.measurePreserving_coe.quasiMeasurePreserving.ae
      (ae_restrict_mem measurableSet_Ioi)
  have hqpos := (Measure.quasiMeasurePreserving_fst
    (μ := PAM.HilbertStepEnergy.timeMeasure) (ν := P)).ae hpos
  filter_upwards [hp,hs,hqpos] with q hp hs hpos
  have hposNN : (0 : ℝ≥0) < q.1 := by exact_mod_cast hpos
  by_cases hq : q.1 ≤ T
  · rw [indicator_of_mem (show q ∈ Ioc (0 : ℝ≥0) T ×ˢ (univ : Set Ω) from
      ⟨⟨hposNN,hq⟩,mem_univ _⟩)] at hp
    rw [ite_eq_left hq] at hs
    exact hp.trans ((congrArg (fun v : Lp (Lp ℝ 2 μ) 2
      ((GivenWhiteScalarIntegral.timeMeasure T).prod P) ↦ v ((q.1 : ℝ),q.2))
        (localField_eq μ P T Φ hΦ D)).trans hs.symm)
  · rw [indicator_of_notMem
      (show q ∉ Ioc (0 : ℝ≥0) T ×ˢ (univ : Set Ω) from fun h ↦ hq h.1.2)] at hp
    rw [ite_eq_right hq] at hs
    exact hp.trans hs.symm

variable {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (Lp ℝ 2 μ)))
  (hjoint : Measurable Φ)
  (ha : ∀ᵐ r ∂GivenWhiteScalarIntegral.timeMeasure T, ∀ᵐ x ∂μ,
    AEStronglyMeasurable[D.filtration r.toNNReal] (fun ω ↦ Φ ((r,ω),x)) P)
local notation "u" => GivenWhiteScalarIntegral.raw μ D T Φ hΦ
local notation "uT" => GivenFiniteAdaptedIntegral.cutoff u T
local notation "hU" => GivenFiniteAdaptedIntegral.stronglyMeasurable_cutoff u T
  (GivenWhiteScalarIntegral.stronglyMeasurable_raw μ D T Φ hΦ)
local notation "hA" => GivenFiniteAdaptedIntegral.adapted_cutoff D u T
  (GivenWhiteScalarIntegral.adapted_raw μ D T Φ hΦ hjoint ha)
local notation "hL" => GivenFiniteAdaptedIntegral.memLp_cutoff D u T
  (GivenWhiteScalarIntegral.memLp_raw μ D T Φ hΦ)

/-- The original predictable target is derived from actual scalar adaptation and local energy. -/
def target : GivenChronologicalCreation.Target D :=
  AdaptedSkorohod.target D basis uT hU hA hL T

/-- The DERIVED predictable target retains the SAME original physical product class. -/
theorem target_spatial : (target μ P T Φ hΦ D basis hjoint ha).val = spatial μ P T Φ hΦ :=
  (AdaptedSkorohod.target_eq_product D basis uT hU hA hL T).trans
    (finite_product_eq μ P T Φ hΦ D)

omit [SigmaFinite P] in
/-- The SAME original Itô integral equals the ACTUAL original finite scalar integral process. -/
theorem integral_ae : GivenChronologicalCreation.integral D basis
    (target μ P T Φ hΦ D basis hjoint ha) =ᵐ[P]
      GivenWhiteScalarIntegral.process μ D basis T Φ hΦ hjoint ha T :=
  (AdaptedSkorohod.process_ae D basis uT hU hA hL T).symm

/-- Actual sample sections of the derived target retain the literal original scalar coefficient. -/
theorem target_sections : ∀ᵐ q ∂PAM.HilbertStepEnergy.timeMeasure.prod μ,
    (SampleL2Sections.equivalence PAM.HilbertStepEnergy.timeMeasure P μ
      (target μ P T Φ hΦ D basis hjoint ha).val q : Ω → ℝ) =ᵐ[P]
        (fun ω ↦ physical T Φ ((q.1,ω),q.2)) := by
  rw [target_spatial]
  exact sample_sections μ P T Φ hΦ

omit [SigmaFinite P] in
/-- Exact external scalar scaling is retained by the SAME original integral and scalar process. -/
theorem integral_smul_target_ae (c : ℝ) :
    GivenChronologicalCreation.integral D basis
      (c • target μ P T Φ hΦ D basis hjoint ha) =ᵐ[P]
        (fun ω ↦ c * GivenWhiteScalarIntegral.process μ D basis T Φ hΦ hjoint ha T ω) := by
  rw [map_smul]
  filter_upwards [integral_ae μ P T Φ hΦ D basis hjoint ha,
    Lp.coeFn_smul c (GivenChronologicalCreation.integral D basis
      (target μ P T Φ hΦ D basis hjoint ha))] with ω hω hc
  simp only [Pi.smul_apply, smul_eq_mul] at hc
  exact hc.trans (congrArg (fun a : ℝ ↦ c * a) hω)

end BCCK.WhiteScalarProduct

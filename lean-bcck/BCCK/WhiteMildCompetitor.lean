module
public import BCCK.ScalarSkorohod
public import BCCK.HeatInitialProfile
public import BCCK.AdditiveHeatConvolution
public import BCCK.FiniteWienerPolynomials
public import BCCK.WhiteScalarProduct
public import BCCK.PredictableChronology
/-! # The original white mild solution class without a competitor moment envelope

An arbitrary joint adapted field has its SAME original finite scalar process
from only the stated fixed-terminal physical white L² condition. A solution
adds only the original mild AE equation for a fixed profile and coupling.
Its actual original-noise L² class and each field value's finite moment are
DERIVED from that equation and the original adjoint divergence. Canonical
physical sections retain the literal heat factor times this actual class.
No uniqueness, projected predictability or source heat recursion is assumed.
The source bounded-profile/positive-coupling hypotheses are supplied separately
when this generic interface is applied to the source theorem.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace BCCK.WhiteMildCompetitor
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (Lp ℝ 2 μ)))

/-- The literal original terminal heat coefficient of an arbitrary nonnegative-time field. -/
def integrand (u : (ℝ≥0 × X) × Ω → ℝ) (T : ℝ≥0) (x : X) : (ℝ × Ω) × X → ℝ :=
  fun q ↦ AdditiveHeatConvolution.kernel p T x (q.1.1,q.2) *
    u ((q.1.1.toNNReal,q.2),q.1.2)

/-- The original joint/adapted field with genuine fixed-terminal physical white integrability. -/
structure Field where
  value : (ℝ≥0 × X) × Ω → ℝ
  measurable : Measurable value
  adapted : ∀ x, Adapted D.filtration (fun t ↦ fun ω ↦ value ((t,x),ω))
  membership : ∀ T x, MemLp (integrand p value T x) 2
    (((GivenWhiteScalarIntegral.timeMeasure T).prod P).prod μ)

variable (u : Field μ p D)
local notation "Φ" => integrand p u.value

include hp in
omit [SigmaFinite μ] in
/-- Original joint field and heat measurability give actual joint scalar measurability. -/
theorem measurable_integrand (T : ℝ≥0) (x : X) : Measurable (Φ T x) := by
  exact (AdditiveHeatConvolution.measurable_kernel p hp T x).comp
    (by fun_prop) |>.mul (u.measurable.comp (by fun_prop))

omit [SigmaFinite μ] in
/-- Original pointwise adaptation derives the actual local scalar adaptation condition. -/
theorem adapted_integrand (T : ℝ≥0) (x : X) :
    ∀ᵐ s ∂GivenWhiteScalarIntegral.timeMeasure T, ∀ᵐ y ∂μ,
      AEStronglyMeasurable[D.filtration s.toNNReal] (fun ω ↦ Φ T x ((s,ω),y)) P := by
  apply Eventually.of_forall
  intro s
  apply Eventually.of_forall
  intro y
  have hm : AEStronglyMeasurable[D.filtration s.toNNReal]
      (fun ω ↦ u.value ((s.toNNReal,y),ω)) P :=
    (u.adapted y s.toNNReal).stronglyMeasurable.aestronglyMeasurable
  exact hm.const_mul (AdditiveHeatConvolution.kernel p T x (s,y))

local notation "J" => measurable_integrand μ p hp D u
local notation "A" => adapted_integrand μ p D u

/-- The SAME original finite scalar Itô process of this actual field. -/
def process (T : ℝ≥0) (x : X) : ℝ≥0 → Ω → ℝ :=
  GivenWhiteScalarIntegral.process μ D basis T (Φ T x) (u.membership T x) (J T x) (A T x)

/-- The actual original adjoint divergence of the SAME original temporal coefficient. -/
def divergenceClass (T : ℝ≥0) (x : X) : FiniteWienerPolynomials.NoiseL2 D :=
  GaussianDivergence.divergence D basis
    ⟨ScalarSkorohod.White.temporal μ D T (Φ T x) (u.membership T x),
      ScalarSkorohod.White.mem_domain μ D basis T (Φ T x) (u.membership T x) (J T x) (A T x)⟩

/-- The actual adjoint value has the SAME original finite scalar integral representative. -/
theorem divergenceClass_ae (T : ℝ≥0) (x : X) :
    (divergenceClass μ p hp D basis u T x).val =ᵐ[P] process μ p hp D basis u T x T :=
  ScalarSkorohod.White.divergence_ae μ D basis T (Φ T x) (u.membership T x) (J T x) (A T x)

/-- Every actual original terminal integral has finite second moment. -/
theorem memLp_process (T : ℝ≥0) (x : X) :
    MemLp (process μ p hp D basis u T x T) 2 P :=
  (Lp.memLp (divergenceClass μ p hp D basis u T x).val).ae_eq
    (divergenceClass_ae μ p hp D basis u T x)

/-- The genuine original empty-horizon terminal process is zero almost surely. -/
theorem process_zero_ae (x : X) : process μ p hp D basis u 0 x 0 =ᵐ[P] 0 := by
  have he := GivenWhiteScalarIntegral.process_energy μ D basis 0 (Φ 0 x)
    (u.membership 0 x) (J 0 x) (A 0 x) 0 le_rfl
  have he' : (∫ ω, process μ p hp D basis u 0 x 0 ω ^ 2 ∂P) = 0 := by
    simpa only [process, GivenWhiteScalarIntegral.timeMeasure, NNReal.coe_zero, Ioc_self,
      Measure.restrict_empty, Measure.zero_prod, integral_zero_measure] using he
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (fun ω ↦ sq_nonneg (process μ p hp D basis u 0 x 0 ω)))
    (memLp_process μ p hp D basis u 0 x).integrable_sq).mp he'
  filter_upwards [hz] with ω hω
  simpa only [Pi.zero_apply, sq_eq_zero_iff] using hω

/-- The original predictable class derived from this actual field and its local integrability. -/
def target (T : ℝ≥0) (x : X) : GivenChronologicalCreation.Target D :=
  letI : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  WhiteScalarProduct.target μ P T (Φ T x) (u.membership T x) D basis (J T x) (A T x)

/-- The actual original target reading is the SAME original scalar temporal field. -/
theorem reading_target (T : ℝ≥0) (x : X) :
    ChronologicalDivergenceSeries.reading D (target μ p hp D basis u T x) =
      ScalarSkorohod.White.temporal μ D T (Φ T x) (u.membership T x) := by
  let r := GivenWhiteScalarIntegral.raw μ D T (Φ T x) (u.membership T x)
  exact AdaptedSkorohod.reading_eq D basis (GivenFiniteAdaptedIntegral.cutoff r T)
    (GivenFiniteAdaptedIntegral.stronglyMeasurable_cutoff r T
      (GivenWhiteScalarIntegral.stronglyMeasurable_raw μ D T (Φ T x) (u.membership T x)))
    (GivenFiniteAdaptedIntegral.adapted_cutoff D r T
      (GivenWhiteScalarIntegral.adapted_raw μ D T (Φ T x) (u.membership T x) (J T x) (A T x)))
    (GivenFiniteAdaptedIntegral.memLp_cutoff D r T
      (GivenWhiteScalarIntegral.memLp_raw μ D T (Φ T x) (u.membership T x))) T

/-- The SAME original adjoint class is exactly the original target Itô value. -/
theorem divergenceClass_eq_ito (T : ℝ≥0) (x : X) :
    (divergenceClass μ p hp D basis u T x).val =
      GivenChronologicalCreation.integral D basis (target μ p hp D basis u T x) := by
  obtain ⟨h, he⟩ := PredictableChronology.divergence_eq_ito D basis (target μ p hp D basis u T x)
  have hz : divergenceClass μ p hp D basis u T x =
      GaussianDivergence.divergence D basis
        ⟨ChronologicalDivergenceSeries.reading D (target μ p hp D basis u T x),h⟩ := by
    apply congrArg (GaussianDivergence.divergence D basis)
    exact Subtype.ext (reading_target μ p hp D basis u T x).symm
  exact (congrArg Subtype.val hz).trans he

/-- Canonical original sample sections of the actual physical heat integrand. -/
def sample (T : ℝ≥0) (x : X) :
    Lp (Lp ℝ 2 P) 2 (PAM.HilbertStepEnergy.timeMeasure.prod μ) :=
  letI : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  WhiteScalarProduct.sample μ P T (Φ T x) (u.membership T x)

/-- Canonical sample reassociation retains the actual original predictable target. -/
theorem sample_target (T : ℝ≥0) (x : X) :
    letI : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
    SampleL2Sections.equivalence PAM.HilbertStepEnergy.timeMeasure P μ
      (target μ p hp D basis u T x).val = sample μ p D u T x := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  exact congrArg (SampleL2Sections.equivalence PAM.HilbertStepEnergy.timeMeasure P μ)
    (WhiteScalarProduct.target_spatial μ P T (Φ T x) (u.membership T x) D basis (J T x) (A T x))

/-- The SAME original target integral equals the SAME actual scalar process. -/
theorem integral_target_ae (T : ℝ≥0) (x : X) :
    GivenChronologicalCreation.integral D basis (target μ p hp D basis u T x) =ᵐ[P]
      process μ p hp D basis u T x T := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  exact WhiteScalarProduct.integral_ae μ P T (Φ T x) (u.membership T x) D basis (J T x) (A T x)

/-- The original mild AE equation added to the joint adapted integrable field. -/
structure Solution (u₀ : X → ℝ) (β : ℝ) extends Field μ p D where
  mild : ∀ T x, (fun ω ↦ value ((T,x),ω)) =ᵐ[P]
    (fun ω ↦ HeatInitialProfile.value μ p u₀ (T : ℝ) x +
      β * process μ p hp D basis toField T x T ω)

/-- The actual original degree-zero noise class of a deterministic scalar. -/
def constant (c : ℝ) : FiniteWienerPolynomials.NoiseL2 D :=
  FiniteWienerPolynomials.gradeIntegral D basis 0
    (PAM.OrderedWienerFull.scalarKernel (TemporalNoise.Space (Lp ℝ 2 μ)) c)

omit [SigmaFinite μ] in
/-- The actual original degree-zero class has its constant scalar representative. -/
theorem constant_ae (c : ℝ) : (constant μ D basis c).val =ᵐ[P] (fun _ ↦ c) :=
  HilbertWienerTransport.integral_zero_ae D basis c

variable (u₀ : X → ℝ) (β : ℝ) (s : Solution μ p hp D basis u₀ β)

/-- The actual original-noise class of a solution value, constructed from its mild equation. -/
def noiseValue (T : ℝ≥0) (x : X) : FiniteWienerPolynomials.NoiseL2 D :=
  constant μ D basis (HeatInitialProfile.value μ p u₀ (T : ℝ) x) +
    β • divergenceClass μ p hp D basis s.toField T x

/-- The actual original-noise class represents the ORIGINAL competing solution field. -/
theorem noiseValue_ae (T : ℝ≥0) (x : X) :
    (noiseValue μ p hp D basis u₀ β s T x).val =ᵐ[P] fun ω ↦ s.value ((T,x),ω) := by
  let m := constant μ D basis (HeatInitialProfile.value μ p u₀ (T : ℝ) x)
  let z := divergenceClass μ p hp D basis s.toField T x
  filter_upwards [constant_ae μ D basis (HeatInitialProfile.value μ p u₀ (T : ℝ) x),
    divergenceClass_ae μ p hp D basis s.toField T x, s.mild T x,
    Lp.coeFn_add m.val (β • z.val), Lp.coeFn_smul β z.val] with ω hm hz hu ha hs
  change (m.val + β • z.val) ω = _
  rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hm, hz]
  exact hu.symm

/-- Every competing solution value has finite second moment, DERIVED rather than assumed. -/
theorem memLp_value (T : ℝ≥0) (x : X) : MemLp (fun ω ↦ s.value ((T,x),ω)) 2 P :=
  (Lp.memLp (noiseValue μ p hp D basis u₀ β s T x).val).ae_eq
    (noiseValue_ae μ p hp D basis u₀ β s T x)

local instance sourceSigma_fact : Fact (GivenNoiseSigma.sourceSigma D ≤ ‹MeasurableSpace Ω›) :=
  ⟨GivenNoiseSigma.sourceSigma_le D⟩

/-- Original-noise measurability of every solution value is DERIVED from the actual equation. -/
theorem noise_measurable_value (T : ℝ≥0) (x : X) :
    AEStronglyMeasurable[GivenNoiseSigma.sourceSigma D] (fun ω ↦ s.value ((T,x),ω)) P :=
  (mem_lpMeas_iff_aestronglyMeasurable.mp
    (noiseValue μ p hp D basis u₀ β s T x).property).congr
    (noiseValue_ae μ p hp D basis u₀ β s T x)

/-- The original mild equation implies its genuine initial value almost surely. -/
theorem initial_ae (x : X) : (fun ω ↦ s.value ((0,x),ω)) =ᵐ[P] (fun _ ↦ u₀ x) := by
  filter_upwards [s.mild 0 x, process_zero_ae μ p hp D basis s.toField x] with ω hm hz
  simpa only [NNReal.coe_zero, HeatInitialProfile.value_zero, hz, Pi.zero_apply,
    mul_zero, add_zero] using hm

/-- Actual inside heat sections retain the original heat factor times the SAME solution class. -/
theorem sample_inside (T : ℝ≥0) (x : X) :
    ∀ᵐ q : ℝ≥0 × X ∂PAM.HilbertStepEnergy.timeMeasure.prod μ,
      0 < (q.1 : ℝ) → (q.1 : ℝ) < (T : ℝ) →
        sample μ p D s.toField T x q = p ((T : ℝ) - (q.1 : ℝ)) x q.2 •
          (noiseValue μ p hp D basis u₀ β s q.1 q.2).val := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hsec := WhiteScalarProduct.sample_sections μ P T
    (integrand p s.value T x) (s.membership T x)
  filter_upwards [hsec] with q hq hs ht
  apply Lp.ext
  filter_upwards [hq, noiseValue_ae μ p hp D basis u₀ β s q.1 q.2,
    Lp.coeFn_smul (p ((T : ℝ) - (q.1 : ℝ)) x q.2)
      (noiseValue μ p hp D basis u₀ β s q.1 q.2).val] with ω hq hu hm
  rw [hm, Pi.smul_apply, smul_eq_mul, hu]
  exact hq.trans (by
    change (if (q.1 : ℝ) ≤ T then
      AdditiveHeatConvolution.kernel p T x ((q.1 : ℝ),q.2) *
        s.value (((q.1 : ℝ).toNNReal,q.2),ω) else 0) = _
    rw [ite_eq_left ht.le]
    have hk : AdditiveHeatConvolution.kernel p T x ((q.1 : ℝ),q.2) =
        p ((T : ℝ) - (q.1 : ℝ)) x q.2 := ite_eq_left ⟨hs,ht⟩
    rw [hk, Real.toNNReal_coe])

/-- Actual physical sample sections vanish outside the strict original terminal interval. -/
theorem sample_outside (T : ℝ≥0) (x : X) :
    ∀ᵐ q : ℝ≥0 × X ∂PAM.HilbertStepEnergy.timeMeasure.prod μ,
      (q.1 : ℝ) ∉ Ioo (0 : ℝ) T → sample μ p D s.toField T x q = 0 := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hsec := WhiteScalarProduct.sample_sections μ P T
    (integrand p s.value T x) (s.membership T x)
  filter_upwards [hsec] with q hq hout
  apply Lp.ext
  filter_upwards [hq, Lp.coeFn_zero ℝ 2 P] with ω hq hz
  have hzero : WhiteScalarProduct.physical T (integrand p s.value T x) ((q.1,ω),q.2) = 0 := by
    change (if (q.1 : ℝ) ≤ T then
      AdditiveHeatConvolution.kernel p T x ((q.1 : ℝ),q.2) *
        s.value (((q.1 : ℝ).toNNReal,q.2),ω) else 0) = 0
    have hk : AdditiveHeatConvolution.kernel p T x ((q.1 : ℝ),q.2) = 0 := ite_eq_right hout
    rw [hk]
    simp only [zero_mul, ite_self]
  exact (hq.trans hzero).trans hz.symm

end BCCK.WhiteMildCompetitor

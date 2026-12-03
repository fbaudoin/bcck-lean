module

public import BCCK.TemporalNoise
public import PAM.IsometricCompletionTransport
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.Integration

/-! # Actual elementary predictable Hilbert integrands

A past-measurable square-integrable scalar coefficient times a deterministic
spatial Hilbert vector on `(a,b]` is integrated against the actual future noise.
The integral and its L² isometry are constructed from independent Gaussian
increments, with the original positive-time and complete probability measures.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal

set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace BCCK.ElementaryTemporalIntegral

/-- The original positive-time measure is sigma-finite. -/
instance : SigmaFinite TemporalNoise.timeMeasure :=
  inferInstanceAs (SigmaFinite (volume.restrict (Ioi (0 : ℝ))))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Original positive-time measure gives each nonnegative interval its exact length. -/
theorem timeMeasure_Ioc (a b : ℝ≥0) :
    TemporalNoise.timeMeasure (Ioc (a : ℝ) b) = ENNReal.ofReal ((b : ℝ) - a) := by
  rw [TemporalNoise.timeMeasure, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr (show Ioc (a : ℝ) b ⊆ Ioi (0 : ℝ) from
      fun _ ht ↦ lt_of_le_of_lt a.property ht.1), Real.volume_Ioc]

/-- Actual finite measure, including zero-length and reversed intervals. -/
theorem timeMeasure_Ioc_ne_top (a b : ℝ≥0) :
    TemporalNoise.timeMeasure (Ioc (a : ℝ) b) ≠ ∞ := by
  rw [timeMeasure_Ioc]
  exact ENNReal.ofReal_ne_top

/-- A deterministic Hilbert test on an actual nonnegative temporal interval. -/
def interval (a b : ℝ≥0) (v : H) : TemporalNoise.Space H :=
  indicatorConstLp 2 measurableSet_Ioc (timeMeasure_Ioc_ne_top a b) v

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Exact a.e. value of the interval test, without point evaluations on the spatial space. -/
theorem interval_ae (a b : ℝ≥0) (v : H) :
    (interval a b v : ℝ → H) =ᵐ[TemporalNoise.timeMeasure]
      (Ioc (a : ℝ) b).indicator (fun _ ↦ v) := indicatorConstLp_coeFn

omit [CompleteSpace H] in
/-- The interval test really has its declared temporal support. -/
theorem interval_supported (a b : ℝ≥0) (v : H) :
    interval a b v ∈ TemporalNoise.supported (Ioc (a : ℝ) b) := by
  apply (TemporalNoise.mem_supported_iff _ measurableSet_Ioc _).mpr
  filter_upwards [interval_ae a b v] with r hr hnot
  rw [hr, indicator_of_notMem hnot]

omit [CompleteSpace H] in
/-- The interval test is strictly future-supported relative to its left endpoint. -/
theorem interval_future (a b : ℝ≥0) (v : H) :
    interval a b v ∈ TemporalNoise.supported (Ioi (a : ℝ)) :=
  TemporalNoise.supported_mono measurableSet_Ioc measurableSet_Ioi Ioc_subset_Ioi_self
    (interval_supported a b v)

/-- The exact pairing of two spatial vectors on the same time interval. -/
theorem inner_interval (a b : ℝ≥0) (hab : a ≤ b) (v w : H) :
    inner ℝ (interval a b v) (interval a b w) = ((b : ℝ) - a) * inner ℝ v w := by
  rw [interval, interval, L2.inner_indicatorConstLp_indicatorConstLp
    (𝕜 := ℝ) measurableSet_Ioc measurableSet_Ioc
    (timeMeasure_Ioc_ne_top a b) (timeMeasure_Ioc_ne_top a b)]
  simp only [inter_self, Measure.real, timeMeasure_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (show (a : ℝ) ≤ b from hab)), smul_eq_mul]

variable {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

/-- An actual Gaussian temporal increment evaluated on a deterministic spatial test. -/
def increment (a b : ℝ≥0) (v : H) :
    Lp ℝ 2 (IsonormalConstruction.law ι) := TemporalNoise.noise basis (interval a b v)

omit [CompleteSpace H] in
/-- The entire increment is measurable in its actual future-supported noise sigma algebra. -/
theorem measurable_increment_future (a b : ℝ≥0) (v : H) :
    Measurable[TemporalNoise.supportedSigma basis (Ioi (a : ℝ))]
      (increment basis a b v : IsonormalConstruction.Sample ι → ℝ) := by
  apply Measurable.of_comap_le
  exact le_iSup_of_le
    (⟨interval a b v, interval_future a b v⟩ : TemporalNoise.supported (Ioi (a : ℝ))) le_rfl

omit [CompleteSpace H] in
/-- Every actual increment is centered. -/
theorem mean_increment (a b : ℝ≥0) (v : H) :
    (∫ ω, increment basis a b v ω ∂IsonormalConstruction.law ι) = 0 :=
  IsonormalConstruction.mean_realization basis (interval a b v)

/-- The exact Gaussian increment second moment retains the original spatial norm. -/
theorem second_increment (a b : ℝ≥0) (hab : a ≤ b) (v : H) :
    (∫ ω, increment basis a b v ω ^ 2 ∂IsonormalConstruction.law ι) =
      ((b : ℝ) - a) * ‖v‖ ^ 2 := by
  have h := IsonormalConstruction.covariance_realization basis (interval a b v) (interval a b v)
  rw [inner_interval a b hab, real_inner_self_eq_norm_sq] at h
  simpa only [increment, TemporalNoise.noise, pow_two] using h

omit [CompleteSpace H] in
/-- An arbitrary past-measurable coefficient is independent of the actual future increment. -/
theorem coefficient_independent_increment (a b : ℝ≥0) (v : H)
    (X : IsonormalConstruction.Sample ι → ℝ)
    (hX : Measurable[TemporalNoise.filtration basis (a : ℝ)] X) :
    IndepFun X (increment basis a b v : IsonormalConstruction.Sample ι → ℝ)
      (IsonormalConstruction.law ι) :=
  indep_of_indep_of_le (TemporalNoise.past_future_independent basis (a : ℝ))
    hX.comap_le (measurable_increment_future basis a b v).comap_le

/-- The actual elementary predictable stochastic integral. -/
def elementaryIntegral (a b : ℝ≥0) (v : H) (X : IsonormalConstruction.Sample ι → ℝ) :
    IsonormalConstruction.Sample ι → ℝ := fun ω ↦ X ω * increment basis a b v ω

omit [CompleteSpace H] in
/-- Independence proves genuine L² integrability of the constructed elementary integral. -/
theorem memLp_elementaryIntegral (a b : ℝ≥0) (v : H)
    (X : IsonormalConstruction.Sample ι → ℝ)
    (hX : Measurable[TemporalNoise.filtration basis (a : ℝ)] X)
    (hX2 : MemLp X 2 (IsonormalConstruction.law ι)) :
    MemLp (elementaryIntegral basis a b v X) 2 (IsonormalConstruction.law ι) := by
  have hind := coefficient_independent_increment basis a b v X hX
  have hsquared := hind.comp (by fun_prop : Measurable (fun x : ℝ ↦ x ^ 2))
    (by fun_prop : Measurable (fun x : ℝ ↦ x ^ 2))
  have hp := hsquared.integrable_mul
    ((memLp_two_iff_integrable_sq hX2.aestronglyMeasurable).mp hX2)
    ((memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable (increment basis a b v))).mp
      (Lp.memLp (increment basis a b v)))
  apply (memLp_two_iff_integrable_sq
    (hX2.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (increment basis a b v)))).mpr
  convert hp using 1
  ext ω
  simp only [Function.comp_apply, Pi.mul_apply, mul_pow]

/-- The elementary Itô isometry is derived from actual independent-product expectations. -/
theorem elementaryIntegral_second (a b : ℝ≥0) (hab : a ≤ b) (v : H)
    (X : IsonormalConstruction.Sample ι → ℝ)
    (hX : Measurable[TemporalNoise.filtration basis (a : ℝ)] X) :
    (∫ ω, elementaryIntegral basis a b v X ω ^ 2 ∂IsonormalConstruction.law ι) =
      ((b : ℝ) - a) * (∫ ω, X ω ^ 2 ∂IsonormalConstruction.law ι) * ‖v‖ ^ 2 := by
  have hind := coefficient_independent_increment basis a b v X hX
  have hsquared := hind.comp (by fun_prop : Measurable (fun x : ℝ ↦ x ^ 2))
    (by fun_prop : Measurable (fun x : ℝ ↦ x ^ 2))
  have hm := hsquared.integral_fun_mul_eq_mul_integral
    (hX.mono ((TemporalNoise.filtration basis).le (a : ℝ)) le_rfl |>.aestronglyMeasurable.pow 2)
    ((Lp.aestronglyMeasurable (increment basis a b v)).pow 2)
  simp only [Function.comp_apply] at hm
  simp only [elementaryIntegral, mul_pow]
  rw [hm, second_increment basis a b hab v]
  ring

/-- The actual Hilbert-valued elementary field on original time times probability. -/
def elementaryField (a b : ℝ≥0) (v : H) (X : IsonormalConstruction.Sample ι → ℝ)
    (p : ℝ × IsonormalConstruction.Sample ι) : H :=
  (Ioc (a : ℝ) b).indicator (fun _ ↦ X p.2 • v) p.1

omit [CompleteSpace H] in
/-- Its physical Hilbert energy is a literal time indicator times the coefficient square. -/
theorem norm_elementaryField_sq (a b : ℝ≥0) (v : H)
    (X : IsonormalConstruction.Sample ι → ℝ) (p : ℝ × IsonormalConstruction.Sample ι) :
    ‖elementaryField a b v X p‖ ^ 2 =
      (Ioc (a : ℝ) b).indicator (fun _ ↦ ‖v‖ ^ 2) p.1 * X p.2 ^ 2 := by
  by_cases ht : p.1 ∈ Ioc (a : ℝ) b
  · simp only [elementaryField, indicator_of_mem ht, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    ring
  · simp only [elementaryField, indicator_of_notMem ht, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
      zero_mul]

omit [CompleteSpace H] in
/-- Square integrability of the actual physical field, on the original product measure. -/
theorem memLp_elementaryField (a b : ℝ≥0) (v : H)
    (X : IsonormalConstruction.Sample ι → ℝ) (hX2 : MemLp X 2 (IsonormalConstruction.law ι)) :
    MemLp (elementaryField a b v X) 2
      (TemporalNoise.timeMeasure.prod (IsonormalConstruction.law ι)) := by
  have htime : Integrable ((Ioc (a : ℝ) b).indicator (fun _ ↦ ‖v‖ ^ 2))
      TemporalNoise.timeMeasure :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (timeMeasure_Ioc_ne_top a b))
  have hsq := (memLp_two_iff_integrable_sq hX2.aestronglyMeasurable).mp hX2
  have hi := htime.mul_prod hsq
  have hm : AEStronglyMeasurable (elementaryField a b v X)
      (TemporalNoise.timeMeasure.prod (IsonormalConstruction.law ι)) := by
    have h := (hX2.aestronglyMeasurable.comp_snd (μ := TemporalNoise.timeMeasure)).smul_const v
    convert h.indicator ((measurableSet_Ioc (a := (a : ℝ)) (b := (b : ℝ))).preimage
      (measurable_fst : Measurable (Prod.fst : ℝ × IsonormalConstruction.Sample ι → ℝ))) using 1
    ext p
    by_cases hp : p.1 ∈ Ioc (a : ℝ) b <;> simp [elementaryField, hp]
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  convert hi using 1
  ext p
  exact norm_elementaryField_sq a b v X p

omit [CompleteSpace H] in
/-- Exact original time-probability energy of the physical elementary field. -/
theorem elementaryField_energy (a b : ℝ≥0) (hab : a ≤ b) (v : H)
    (X : IsonormalConstruction.Sample ι → ℝ) :
    (∫ p, ‖elementaryField a b v X p‖ ^ 2
      ∂TemporalNoise.timeMeasure.prod (IsonormalConstruction.law ι)) =
        ((b : ℝ) - a) * (∫ ω, X ω ^ 2 ∂IsonormalConstruction.law ι) * ‖v‖ ^ 2 := by
  simp only [norm_elementaryField_sq]
  have hp : (∫ p : ℝ × IsonormalConstruction.Sample ι,
      (Ioc (a : ℝ) b).indicator (fun _ ↦ ‖v‖ ^ 2) p.1 * X p.2 ^ 2
      ∂TemporalNoise.timeMeasure.prod (IsonormalConstruction.law ι)) =
      (∫ t, (Ioc (a : ℝ) b).indicator (fun _ ↦ ‖v‖ ^ 2) t ∂TemporalNoise.timeMeasure) *
        (∫ ω, X ω ^ 2 ∂IsonormalConstruction.law ι) :=
    integral_prod_mul (μ := TemporalNoise.timeMeasure) (ν := IsonormalConstruction.law ι)
      ((Ioc (a : ℝ) b).indicator (fun _ ↦ ‖v‖ ^ 2)) (fun ω ↦ X ω ^ 2)
  rw [hp, integral_indicator_const _ measurableSet_Ioc, Measure.real, timeMeasure_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (show (a : ℝ) ≤ b from hab)), smul_eq_mul]
  ring

/-- The constructed stochastic integral has genuine L² membership and exact physical L² energy. -/
theorem elementary_isometry (a b : ℝ≥0) (hab : a ≤ b) (v : H)
    (X : IsonormalConstruction.Sample ι → ℝ)
    (hX : Measurable[TemporalNoise.filtration basis (a : ℝ)] X)
    (hX2 : MemLp X 2 (IsonormalConstruction.law ι)) :
    MemLp (elementaryIntegral basis a b v X) 2 (IsonormalConstruction.law ι) ∧
      (∫ ω, elementaryIntegral basis a b v X ω ^ 2 ∂IsonormalConstruction.law ι) =
        ∫ p, ‖elementaryField a b v X p‖ ^ 2
          ∂TemporalNoise.timeMeasure.prod (IsonormalConstruction.law ι) := by
  refine ⟨memLp_elementaryIntegral basis a b v X hX hX2, ?_⟩
  rw [elementaryIntegral_second basis a b hab v X hX, elementaryField_energy a b hab v X]

/-- Raw left-past coefficients are actual measurable square-integrable functions. -/
abbrev coefficients (a : ℝ≥0) : Submodule ℝ (IsonormalConstruction.Sample ι → ℝ) where
  carrier := {X | Measurable[TemporalNoise.filtration basis (a : ℝ)] X ∧
    MemLp X 2 (IsonormalConstruction.law ι)}
  zero_mem' := ⟨measurable_const, MemLp.zero⟩
  add_mem' := fun hX hY ↦ ⟨hX.1.add hY.1, hX.2.add hY.2⟩
  smul_mem' r _X hX := ⟨hX.1.const_smul r, hX.2.const_smul r⟩

/-- Actual physical elementary fields as a linear map into original product L². -/
def fieldMap (a b : ℝ≥0) (v : H) : coefficients basis a →ₗ[ℝ]
    Lp H 2 (TemporalNoise.timeMeasure.prod (IsonormalConstruction.law ι)) where
  toFun X := (memLp_elementaryField (ι := ι) a b v X X.property.2).toLp (elementaryField a b v X)
  map_add' X Y := by
    apply Lp.ext
    filter_upwards [(memLp_elementaryField (ι := ι) a b v (X + Y) (X + Y).property.2).coeFn_toLp,
      (memLp_elementaryField (ι := ι) a b v X X.property.2).coeFn_toLp,
      (memLp_elementaryField (ι := ι) a b v Y Y.property.2).coeFn_toLp,
      Lp.coeFn_add
        ((memLp_elementaryField (ι := ι) a b v X X.property.2).toLp (elementaryField a b v X))
        ((memLp_elementaryField (ι := ι) a b v Y Y.property.2).toLp (elementaryField a b v Y))]
      with p hsum hX hY hadd
    simp only [Submodule.coe_add] at *
    rw [hsum, hadd]
    change elementaryField a b v (X + Y) p = _ + _
    rw [hX, hY]
    by_cases ht : p.1 ∈ Ioc (a : ℝ) b <;> simp [elementaryField, ht, add_smul]
  map_smul' r X := by
    apply Lp.ext
    filter_upwards [(memLp_elementaryField (ι := ι) a b v (r • X) (r • X).property.2).coeFn_toLp,
      (memLp_elementaryField (ι := ι) a b v X X.property.2).coeFn_toLp,
      Lp.coeFn_smul r
        ((memLp_elementaryField (ι := ι) a b v X X.property.2).toLp (elementaryField a b v X))]
      with p hsmul hX hout
    simp only [Submodule.coe_smul, RingHom.id_apply] at *
    rw [hsmul, hout]
    change elementaryField a b v (r • X) p = r • _
    rw [hX]
    by_cases ht : p.1 ∈ Ioc (a : ℝ) b <;> simp [elementaryField, ht, smul_smul]

/-- The proved elementary stochastic integrals form an actual linear map into real L². -/
def integralMap (a b : ℝ≥0) (v : H) : coefficients basis a →ₗ[ℝ]
    Lp ℝ 2 (IsonormalConstruction.law ι) where
  toFun X := (memLp_elementaryIntegral basis a b v X X.property.1 X.property.2).toLp
    (elementaryIntegral basis a b v X)
  map_add' X Y := by
    apply Lp.ext
    filter_upwards [(memLp_elementaryIntegral basis a b v (X + Y)
      (X + Y).property.1 (X + Y).property.2).coeFn_toLp,
      (memLp_elementaryIntegral basis a b v X X.property.1 X.property.2).coeFn_toLp,
      (memLp_elementaryIntegral basis a b v Y Y.property.1 Y.property.2).coeFn_toLp,
      Lp.coeFn_add
        ((memLp_elementaryIntegral basis a b v X X.property.1 X.property.2).toLp _)
        ((memLp_elementaryIntegral basis a b v Y Y.property.1 Y.property.2).toLp _)]
      with ω hsum hX hY hadd
    simp only [Submodule.coe_add] at *
    rw [hsum, hadd]
    change elementaryIntegral basis a b v (X + Y) ω = _ + _
    rw [hX, hY]
    simp [elementaryIntegral, add_mul]
  map_smul' r X := by
    apply Lp.ext
    filter_upwards [(memLp_elementaryIntegral basis a b v (r • X)
      (r • X).property.1 (r • X).property.2).coeFn_toLp,
      (memLp_elementaryIntegral basis a b v X X.property.1 X.property.2).coeFn_toLp,
      Lp.coeFn_smul r
        ((memLp_elementaryIntegral basis a b v X X.property.1 X.property.2).toLp _)]
      with ω hsmul hX hout
    simp only [Submodule.coe_smul, RingHom.id_apply] at *
    rw [hsmul, hout]
    change elementaryIntegral basis a b v (r • X) ω = r * _
    rw [hX]
    simp [elementaryIntegral, mul_assoc]

omit [CompleteSpace H] in
/-- The physical L² class retains its actual field representative. -/
theorem fieldMap_ae (a b : ℝ≥0) (v : H) (X : coefficients basis a) :
    (fieldMap basis a b v X : ℝ × IsonormalConstruction.Sample ι → H) =ᵐ[
      TemporalNoise.timeMeasure.prod (IsonormalConstruction.law ι)] elementaryField a b v X :=
  (memLp_elementaryField (ι := ι) a b v X X.property.2).coeFn_toLp

omit [CompleteSpace H] in
/-- The stochastic L² class retains its actual increment-product representative. -/
theorem integralMap_ae (a b : ℝ≥0) (v : H) (X : coefficients basis a) :
    (integralMap basis a b v X : IsonormalConstruction.Sample ι → ℝ) =ᵐ[
      IsonormalConstruction.law ι] elementaryIntegral basis a b v X :=
  (memLp_elementaryIntegral basis a b v X X.property.1 X.property.2).coeFn_toLp

/-- Exact norm equality of the two constructed maps, derived from independent Gaussian increments. -/
theorem norm_integralMap (a b : ℝ≥0) (hab : a ≤ b) (v : H) (X : coefficients basis a) :
    ‖integralMap basis a b v X‖ = ‖fieldMap basis a b v X‖ := by
  have hI : ‖integralMap basis a b v X‖ ^ 2 =
      ∫ ω, elementaryIntegral basis a b v X ω ^ 2 ∂IsonormalConstruction.law ι := by
    rw [← real_inner_self_eq_norm_sq, PAM.L2Pairing.inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards [integralMap_ae basis a b v X] with ω hω
    rw [hω]
    ring
  have hF : ‖fieldMap basis a b v X‖ ^ 2 =
      ∫ p, ‖elementaryField a b v X p‖ ^ 2
        ∂TemporalNoise.timeMeasure.prod (IsonormalConstruction.law ι) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [fieldMap_ae basis a b v X] with p hp
    rw [hp, real_inner_self_eq_norm_sq]
  have he := (elementary_isometry basis a b hab v X X.property.1 X.property.2).2
  nlinarith [norm_nonneg (integralMap basis a b v X), norm_nonneg (fieldMap basis a b v X)]

/-- The original physical-field null quotient, not a quotient of prescribed target values. -/
abbrev NullQuotient (a b : ℝ≥0) (v : H) :=
  PAM.SimpleIntegralCompletion.NullQuotient (fieldMap basis a b v)

/-- The actual completion of physical elementary row fields modulo zero energy. -/
abbrev Completed (a b : ℝ≥0) (v : H) :=
  PAM.SimpleIntegralCompletion.Completed (fieldMap basis a b v)

/-- The constructed integral descends through the actual physical null quotient and completion. -/
def integral (a b : ℝ≥0) (hab : a ≤ b) (v : H) :
    Completed basis a b v →ₗᵢ[ℝ] Lp ℝ 2 (IsonormalConstruction.law ι) :=
  PAM.IsometricCompletionTransport.completed (fieldMap basis a b v) (integralMap basis a b v)
    (norm_integralMap basis a b hab v)

/-- The completed stochastic integral agrees with every original elementary row. -/
theorem integral_coefficient (a b : ℝ≥0) (hab : a ≤ b) (v : H) (X : coefficients basis a) :
    integral basis a b hab v ((SeparationQuotient.mk X : NullQuotient basis a b v) :
      Completed basis a b v) = integralMap basis a b v X :=
  PAM.IsometricCompletionTransport.completed_mk (fieldMap basis a b v) (integralMap basis a b v)
    (norm_integralMap basis a b hab v) X

/-- Actual convergence in the physical completed row space gives convergence of integral values. -/
theorem tendsto_integral {K : Type*} (a b : ℝ≥0) (hab : a ≤ b) (v : H) {l : Filter K}
    (u : K → Completed basis a b v) (f : Completed basis a b v)
    (hu : Tendsto u l (𝓝 f)) :
    Tendsto (fun k ↦ integral basis a b hab v (u k)) l (𝓝 (integral basis a b hab v f)) :=
  (integral basis a b hab v).continuous.continuousAt.tendsto.comp hu

end BCCK.ElementaryTemporalIntegral

module
public import BCCK.ColoredWeightedMixedExpectation
public import BCCK.ColoredHeatMildIdentity
public import BCCK.ColoredChaosAdapted
public import BCCK.HorizonScalarMoments

/-! # The canonical colored Picard term and its original mixed covariance recurrence -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.ColoredPicardTerminalRecurrence

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2*γ < r) (hC : 0 ≤ C) (hD : 0 < 1+2*γ-r)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (β : ℝ)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p heat.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p heat.measurable)))
  (n : ℕ) (T : ℝ≥0) (x : X)

local notation "RK" => RieszKernel.kernel γ p
local notation "hRK" => RieszKernel.measurable γ p heat.measurable
local notation "ν" => GivenScalarIntegral.timeMeasure T
local notation "raw" => ColoredSourceTimeSections.coefficient μ p heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n
local notation "U" => HorizonScalarMoments.field T raw
local notation "G₀" => AdditiveHeatConvolution.kernel p T x
local notation "G" => fun z : ℝ × X ↦ β * G₀ z
local notation "Φ" => RandomCovarianceEnergy.temporalWeighted G U
local notation "I" => HilbertWienerTransport.integral D basis
local notation "Ksrc" => ColoredSourceChaosSum.kernels μ p heat r C hu γ hγ hγr hC hD u₀ h₀ hb β
local notation "v" => fun (s : ℝ) (hs : 0 < s) y ↦ I n (Ksrc s hs y n)
local notation "mass" =>
  ((lpNorm u₀ ∞ μ)^2 * (ColoredHeatChainEnergy.lagConstant γ r C 1 β)^n) * Real.exp T

theorem coefficient_ae (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) T) (y : X) :
    (fun ω ↦ U ((s,ω),y)) =ᵐ[P] v s hs.1 y := by
  have h := ColoredChaosJointField.termField_ae μ p heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n
    (⟨(s,y),hs.1⟩ : ColoredChaosJointField.Parameter X)
  simpa only [HorizonScalarMoments.field, indicator_of_mem hs, ColoredSourceTimeSections.coefficient,
    dite_eq_left hs.1] using h

theorem measurable_coefficient : Measurable U :=
  HorizonScalarMoments.measurable_field T raw (ColoredSourceTimeSections.measurable_coefficient
    μ p heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n)

omit [P.IsComplete] in
private theorem norm_sample_abs_sq (z : Lp ℝ 2 P) :
    (∫ ω, |z ω| ^ (2 : ℝ) ∂P) = ‖z‖^2 := by
  calc
    _ = ∫ ω, (z ω)^2 ∂P := by simp only [Real.rpow_two,sq_abs]
    _ = _ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [RCLike.inner_apply,conj_trivial,pow_two]

include hγ hγr hC hD in
omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [SigmaFinite μ] in
theorem mass_nonneg : 0 ≤ mass := by
  have h := ColoredHeatChainEnergy.lagConstant_nonneg (r := r) (C := C) (γ := γ)
    hγ hγr hC β 1 (by norm_num) hD
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg h _)) (Real.exp_pos _).le

theorem local_moment (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) T) (y : X) :
    Integrable (fun ω ↦ |U ((s,ω),y)|^(2:ℝ)) P ∧
      (∫ ω, |U ((s,ω),y)|^(2:ℝ) ∂P) ≤ mass := by
  have hU := coefficient_ae μ p heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n T s hs y
  have hPow : (fun ω ↦ |U ((s,ω),y)|^(2:ℝ)) =ᵐ[P]
      (fun ω ↦ |v s hs.1 y ω|^(2:ℝ)) := hU.fun_comp (fun w : ℝ ↦ |w| ^ (2:ℝ))
  have hLp := (Lp.memLp (v s hs.1 y)).integrable_sq
  refine ⟨(by simpa only [Real.rpow_two,sq_abs] using hLp : Integrable
    (fun ω ↦ |v s hs.1 y ω|^(2:ℝ)) P).congr hPow.symm, ?_⟩
  rw [integral_congr_ae hPow,norm_sample_abs_sq]
  have hm := ColoredSourceChaosSum.norm_integral_sq_le μ p heat r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis 1 (by norm_num) s hs.1 y n
  rw [one_mul] at hm
  refine hm.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs.2) ?_)
  have hr := ColoredHeatChainEnergy.lagConstant_nonneg (r := r) (C := C) (γ := γ)
    hγ hγr hC β 1 (by norm_num) hD
  exact mul_nonneg (sq_nonneg _) (pow_nonneg hr _)

theorem adapted_coefficient :
    ∀ᵐ s ∂ν, ∀ᵐ y ∂μ, AEStronglyMeasurable[D.filtration s.toNNReal]
      (fun ω ↦ U ((s,ω),y)) P := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc (0 : ℝ) (T:ℝ))
    measurableSet_Ioc] with s hs
  apply ae_of_all
  intro y
  exact (ColoredChaosAdapted.term_past μ p heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis
    s hs.1 y n).congr (coefficient_ae μ p heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n T s hs y).symm

include heat in
omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [SigmaFinite μ] in
theorem measurable_weight : Measurable G :=
  measurable_const.mul (AdditiveHeatConvolution.measurable_kernel p heat.measurable T x)

include heat hu hγ hγr hC hD in
omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem weight_energy_lt_top : AdmissibleJointFields.energy ν μ (K := RK) G < ⊤ := by
  have h := ColoredChaosConvolution.energy_finite μ p heat r C hu γ hγ hγr hC hD T x
  change (∫⁻ s, AdmissibleTests.energy μ RK (β • (fun y ↦ G₀ (s,y))) ∂ν) < ⊤
  simp_rw [AdmissibleTests.energy_smul]
  rw [lintegral_const_mul _ (JointCovarianceEnergy.measurable_section_energy μ hRK
    (AdditiveHeatConvolution.measurable_kernel p heat.measurable T x))]
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) h

local notation "lm" => local_moment μ p heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n T
local notation "hmU" => measurable_coefficient μ p heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n T
local notation "hmG" => measurable_weight μ p heat β T x
local notation "hGfin" => weight_energy_lt_top μ p heat r C hu γ hγ hγr hC hD β T x

/-- The original finite scalar integral of the single canonical prior Picard coefficient. -/
def term : ColoredScalarTerms.Term μ hRK D :=
  LocalWeightedTerms.Colored.term μ hRK D T G hmG U hmU 2 mass le_rfl
    (mass_nonneg μ r C γ hγ hγr hC hD u₀ β n T)
    (fun s hs y ↦ (lm s hs y).1) (fun s hs y ↦ (lm s hs y).2)
    (adapted_coefficient μ p heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n T) hGfin

local notation "E" => term μ p heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n T x
local notation "J" => RieszSobolev.realization μ γ p heat.measurable
local notation "η" => PAM.HilbertStepEnergy.timeMeasure
local notation "OK" => ColoredHeatSignedRows.actualKernel μ p heat.measurable heat.nonneg heat.mass
  heat.symmetric heat.chapman r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis

private theorem physical_eq (q : (ℝ≥0 × Ω) × X) :
    (if 0 < q.1.1 ∧ (q.1.1:ℝ) < T then
      ColoredSourceTimeSections.potential μ p heat r C hu γ hγ hγr hC hD
        u₀ h₀ hb β D basis n T x (WhiteScalarProduct.timeMap q) else 0) =
      ColoredScalarTerms.physical E q := by
  by_cases hs : 0 < q.1.1 ∧ (q.1.1:ℝ) < T
  · have hlocal : 0 < q.1.1 ∧ q.1.1 ≤ T := ⟨hs.1, NNReal.coe_le_coe.mp hs.2.le⟩
    simp only [ite_eq_left hs, ColoredScalarTerms.physical, ColoredScalarProduct.physical,
      term, LocalWeightedTerms.Colored.term, ite_eq_left hlocal, AdmissibleJointFields.physical,
      AdmissiblePotential.potential, ColoredSourceTimeSections.potential, WhiteScalarProduct.timeMap]
    apply integral_congr_ae
    filter_upwards with y
    have hr : 0 < (q.1.1:ℝ) := NNReal.coe_pos.mpr hs.1
    simp only [RandomCovarianceEnergy.temporalWeighted, AdditiveHeatConvolution.kernel,
      ite_eq_left (show (q.1.1:ℝ) ∈ Ioo (0:ℝ) T from ⟨hr,hs.2⟩),
      HorizonScalarMoments.field_eq T raw (((q.1.1:ℝ),q.1.2),y) (show (q.1.1:ℝ) ∈ Ioc (0:ℝ) T from ⟨hr,hs.2.le⟩),
      ColoredHeatPriorPotential.spatialWeight]
    ring
  · by_cases ht : 0 < q.1.1 ∧ q.1.1 ≤ T
    · have hr : ¬(q.1.1:ℝ) ∈ Ioo (0:ℝ) T := fun h ↦ hs ⟨NNReal.coe_pos.mp h.1,h.2⟩
      simp only [ite_eq_right hs, ColoredScalarTerms.physical, ColoredScalarProduct.physical,
        term, LocalWeightedTerms.Colored.term, ite_eq_left ht, AdmissibleJointFields.physical,
        AdmissiblePotential.potential, WhiteScalarProduct.timeMap, RandomCovarianceEnergy.temporalWeighted,
        AdditiveHeatConvolution.kernel, ite_eq_right hr, mul_zero, zero_mul, integral_zero]
    · simp only [ite_eq_right hs, ColoredScalarTerms.physical, ColoredScalarProduct.physical,
        term, LocalWeightedTerms.Colored.term, ite_eq_right ht]

/-- The original finite scalar process of degree n is exactly the canonical degree n+1 coefficient. -/
theorem terminal_ae (hT : 0 < (T:ℝ)) :
    (I (n+1) (Ksrc T hT x (n+1)) : Ω → ℝ) =ᵐ[P] ColoredScalarTerms.value basis E := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let l := GivenChronologicalCreation.lift D basis n (OK n T hT x)
  let target := ColoredScalarTerms.target basis E
  let R := HilbertFieldRealization.product ((η).prod P) μ J
  have hr := GivenSpatialTimeSections.read_sections μ J D l.val
  change ∀ᵐ q ∂(η).prod μ,
    (GivenSpatialReaderSeries.targetReader μ J D l q : Ω → ℝ) =ᵐ[P]
      (fun ω ↦ R l.val ((q.1,ω),q.2)) at hr
  rw [show (GivenSpatialReaderSeries.targetReader μ J D l) =
    ColoredSourceTimeSections.source_field μ p heat r C hu γ hγ hγr hC hD
      u₀ h₀ hb β D basis n T hT x from ColoredSourceSectionSeries.read_lift_eq
        μ p heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n T hT x] at hr
  have hc := ColoredSourceTimeSections.source_cutoff_sections μ p heat r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis n T hT x
  have hphys : Measurable (ColoredScalarTerms.physical E) := by
    have hm : Measurable (AdmissibleJointFields.physical μ (K := RK) (E).field) :=
      AdmissibleJointFields.measurable_physical μ hRK (E).measurable_field
    exact Measurable.ite
      ((measurableSet_lt measurable_const measurable_fst.fst).inter
        (measurableSet_le measurable_fst.fst measurable_const))
      (hm.comp (WhiteScalarProduct.measurePreserving_timeMap μ P).measurable) measurable_const
  have hrep : R l.val =ᵐ[((η).prod P).prod μ] ColoredScalarTerms.physical E := by
    let S := (SampleL2Sections.shuffle : (ℝ≥0 × X) × Ω ≃ᵐ (ℝ≥0 × Ω) × X)
    have hs := SampleL2Sections.measurePreserving_shuffle η P μ
    have hmeas : MeasurableSet {q | R l.val (S q) = ColoredScalarTerms.physical E (S q)} :=
      measurableSet_eq_fun
        ((HilbertFieldRealization.measurable_product ((η).prod P) μ J l.val).comp S.measurable)
        (hphys.comp S.measurable)
    have hS : ∀ᵐ q ∂((η).prod μ).prod P,
        R l.val (S q) = ColoredScalarTerms.physical E (S q) :=
      (Measure.ae_prod_iff_ae_ae hmeas).mpr (by
        filter_upwards [hr,hc] with q hq hc
        filter_upwards [hq,hc] with ω hq hc
        exact hq.symm.trans (hc.trans (physical_eq μ p heat r C hu γ hγ hγr hC hD
          u₀ h₀ hb β D basis n T x ((q.1,ω),q.2))))
    filter_upwards [(hs.symm S).quasiMeasurePreserving.ae hS] with q hq
    simpa only [S.apply_symm_apply] using hq
  have htarg := ColoredScalarTerms.target_ae basis E
  have hi := PhysicalTargetLinearity.integral_ae_of_eq D basis (((η).prod P).prod μ) R l target
    (hrep.trans htarg.symm)
  rw [← ColoredHeatCreationSum.integral_lift_kernel μ p heat r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis n T hT x]
  exact hi.trans (ColoredScalarTerms.value_ae basis E)

/-- P084-01. The actual canonical successor has the ordinary signed mixed-covariance formula. -/
theorem second_moment (hT : 0 < (T:ℝ)) :
    (∫ ω, |I (n+1) (Ksrc T hT x (n+1)) ω|^2 ∂P) =
      β^2 * ∫ s in Ioo (0:ℝ) T, ∫ y, ∫ z,
        p (T-s) x y * p (T-s) x z * (RieszKernel.kernel (2*γ) p y z).toReal *
          (∫ ω, raw ((s,ω),y) * raw ((s,ω),z) ∂P) ∂μ ∂μ := by
  have hm := mass_nonneg μ r C γ hγ hγr hC hD u₀ β n T
  have hi (s : ℝ) (y : X) : Integrable (fun ω ↦ |U ((s,ω),y)|^(2:ℝ)) P := by
    by_cases hs : s ∈ Ioc (0 : ℝ) (T:ℝ)
    · exact (lm s hs y).1
    · simp only [HorizonScalarMoments.field, indicator_of_notMem hs, abs_zero, Real.rpow_two, zero_pow (by norm_num : (2:ℕ) ≠ 0)]
      exact integrable_zero _ _ _
  have hB (s : ℝ) (y : X) : (∫ ω, |U ((s,ω),y)|^(2:ℝ) ∂P) ≤ mass := by
    by_cases hs : s ∈ Ioc (0 : ℝ) (T:ℝ)
    · exact (lm s hs y).2
    · simpa only [HorizonScalarMoments.field, indicator_of_notMem hs, abs_zero, Real.rpow_two,
        zero_pow (by norm_num : (2:ℕ) ≠ 0), integral_zero] using hm
  have h := terminal_ae μ p heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n T x hT
  have hsamples := integral_congr_ae (h.fun_comp (fun z₀ : ℝ ↦ z₀^2))
  have he := ColoredWeightedMixedExpectation.terminal_second_eq_bracket μ hRK D basis E
  have hmix := ColoredWeightedMixedExpectation.bracket_expectation μ hRK D T G hmG U hmU mass hi hB hGfin
  change (∫ ω, ColoredScalarTerms.value basis E ω ^ 2 ∂P) =
    (∫ ω, OriginalScalarBDG.Colored.bracket (K := RK) μ T Φ ω ∂P) at he
  simp only [sq_abs]
  refine hsamples.trans (he.trans (hmix.trans ?_))
  rw [GivenScalarIntegral.timeMeasure, ← restrict_Ioo_eq_restrict_Ioc, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  have hwindow : ∀ ω y, U ((s,ω),y) = raw ((s,ω),y) := fun ω y ↦
    HorizonScalarMoments.field_eq T raw ((s,ω),y) ⟨hs.1,hs.2.le⟩
  simp only [AdditiveHeatConvolution.kernel, ite_eq_left hs, hwindow,
    RieszConvolution.factor_covariance μ γ hγ p heat.measurable heat.nonneg heat.symmetric heat.chapman]
  ring

end BCCK.ColoredPicardTerminalRecurrence

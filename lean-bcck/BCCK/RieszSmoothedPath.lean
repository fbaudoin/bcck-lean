module

public import BCCK.RieszHeatRowsJointContinuity
public import BCCK.RieszTemporalRealization
public import BCCK.WhiteSmoothedPath
public import BCCK.AdmissibleJointCorrespondence
public import BCCK.SourceHeatKernelProperties

/-! # Actual spatially smoothed original diffusion paths in the full Riesz noise space -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace BCCK.RieszSmoothedPath

variable {X A : Type*} [MeasurableSpace X] [TopologicalSpace X] [FirstCountableTopology X]
  [SecondCountableTopology X] [BorelSpace X] [MeasurableSpace A]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)
  (hp : Continuous (fun q : {t : ℝ // 0 < t} × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (r C : ℝ) (hC : 0 ≤ C) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2 * γ < r)
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (T ε : ℝ) (hT : 0 < T) (hε : 0 < ε)

local instance sigmaFiniteTime : SigmaFinite TemporalNoise.timeMeasure :=
  inferInstanceAs (SigmaFinite (volume.restrict (Ioi (0 : ℝ))))
local notation "dt" => TemporalNoise.timeMeasure
local notation "RK" => RieszKernel.kernel γ p
local notation "hK" => RieszKernel.measurable γ p k.measurable
local notation "H" => RieszSobolev.Sobolev μ γ p k.measurable
local notation "R" => RieszHeatRows.row μ p k.measurable k.nonneg k.mass k.symmetric k.chapman
  r C hu γ hγ hγr ε hε
local notation "M" => C * Real.Gamma (r - 2 * γ) / Real.Gamma r * (2 * ε) ^ (2 * γ - r)
local notation "F" => WhiteSmoothedPath.raw p B T ε

def directionRaw (q : A × ℝ) : H :=
  (Ioo 0 T).indicator (fun t ↦ R (B (T-t).toNNReal q.1)) q.2

include hp hC hB in
theorem stronglyMeasurable_raw : StronglyMeasurable
    (directionRaw μ p k r C hu γ hγ hγr B T ε hε) := by
  have hc : Continuous R :=
    (RieszHeatRowsJointContinuity.continuous_row p k.measurable k.nonneg hp r C hC hu μ
      k.mass k.symmetric k.chapman γ hγ hγr).comp
      (show Continuous (fun x : X ↦ ((⟨ε,hε⟩ : {t : ℝ // 0 < t}), x)) by fun_prop)
  have hBt : Measurable (fun q : A × ℝ ↦ B (T-q.2).toNNReal q.1) :=
    hB.comp (((measurable_const.sub measurable_snd).real_toNNReal).prodMk measurable_fst)
  exact (hc.stronglyMeasurable.comp_measurable hBt).indicator
    (measurable_snd measurableSet_Ioo)

include hC in
omit [TopologicalSpace X] [FirstCountableTopology X] [SecondCountableTopology X] [BorelSpace X] [MeasurableSpace A] in
theorem norm_raw_sq_le (a : A) (t : ℝ) :
    ‖directionRaw μ p k r C hu γ hγ hγr B T ε hε (a,t)‖ ^ 2 ≤
      (Ioo 0 T).indicator (fun _ ↦ M) t := by
  by_cases h : t ∈ Ioo 0 T
  · simp only [directionRaw, indicator_of_mem h]
    exact RieszHeatRows.norm_row_sq_le μ p k.measurable k.nonneg k.mass k.symmetric k.chapman
      r C hu γ hγ hγr hC ε hε (B (T-t).toNNReal a)
  · simp [directionRaw, indicator_of_notMem h]

include hp hC hB in
theorem memLp_raw (a : A) :
    MemLp (fun t ↦ directionRaw μ p k r C hu γ hγ hγr B T ε hε (a,t)) 2 dt := by
  have hm := (stronglyMeasurable_raw μ p k hp r C hC hu γ hγ hγr B hB T ε hε).comp_measurable
    ((measurable_const (a := a)).prodMk measurable_id)
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  have hf : Integrable (fun t : ℝ ↦ (Ioo 0 T).indicator (fun _ ↦ M) t) dt := by
    rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn, TemporalNoise.timeMeasure,
      Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (show Ioo (0 : ℝ) T ⊆ Ioi 0 from fun _ h ↦ h.1)]
    exact integrableOn_const (Real.volume_Ioo.trans_lt ENNReal.ofReal_lt_top).ne
  refine hf.mono' ((hm.norm.measurable.pow_const 2).aestronglyMeasurable) ?_
  exact Eventually.of_forall (fun t ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact norm_raw_sq_le μ p k r C hC hu γ hγ hγr B T ε hε a t)

def direction (a : A) : RieszTemporalRealization.Space μ γ p k.measurable :=
  (memLp_raw μ p k hp r C hC hu γ hγ hγr B hB T ε hε a).toLp
    (fun t ↦ directionRaw μ p k r C hu γ hγ hγr B T ε hε (a,t))
local notation "D" => direction μ p k hp r C hC hu γ hγ hγr B hB T ε hε
local notation "J" => RieszTemporalRealization.realization μ γ p k.measurable

theorem realizes (a : A) : AdmissibleJointCorrespondence.Realizes dt μ hK
    (fun q ↦ F (a,q)) (D a) := by
  filter_upwards [(memLp_raw μ p k hp r C hC hu γ hγ hγr B hB T ε hε a).coeFn_toLp]
    with t ht
  by_cases h : t ∈ Ioo 0 T
  · have he : (fun z ↦ F (a,(t,z))) = p ε (B (T-t).toNNReal a) := by
      funext z
      exact indicator_of_mem h _
    simp only [he]
    refine ⟨RieszHeatRows.mem_testSpace_row μ p k.measurable k.nonneg k.mass k.symmetric
      k.chapman r C hu γ hγ hγr ε hε _, ?_⟩
    exact ht.trans (indicator_of_mem h _)
  · have he : (fun z ↦ F (a,(t,z))) = (0 : X → ℝ) := by
      funext z
      exact indicator_of_notMem h _
    simp only [he]
    refine ⟨(AdmissibleTests.space μ hK).zero_mem, ?_⟩
    exact (ht.trans (indicator_of_notMem h _)).trans (map_zero _).symm

theorem physical_ae (a : A) : J (D a) =ᵐ[(dt).prod μ]
    AdmissibleJointFields.physical μ (K := RK) (fun q ↦ F (a,q)) :=
  (AdmissibleJointCorrespondence.physical_eq_product dt μ hK
    ((WhiteSmoothedPath.measurable_raw p k.measurable B hB T ε).comp measurable_prodMk_left)
    (realizes μ p k hp r C hC hu γ hγ hγr B hB T ε hε a)).symm

/-- The physical representative of the actual smoothed direction is a shifted Riesz heat row. -/
def shiftedRaw (q : A × (ℝ × X)) : ℝ :=
  (Ioo 0 T).indicator
    (fun t ↦ (RieszHeatConvolution.shifted γ p ε q.2.2 (B (T-t).toNNReal q.1)).toReal) q.2.1

include k hB in
omit [TopologicalSpace X] [FirstCountableTopology X] [SecondCountableTopology X] [BorelSpace X]
  [SigmaFinite μ] in
theorem measurable_shiftedRaw : Measurable (shiftedRaw p γ B T ε) := by
  change Measurable (({q : A × (ℝ × X) | q.2.1 ∈ Ioo 0 T}).indicator _)
  apply Measurable.indicator _ (measurable_snd.fst measurableSet_Ioo)
  have hm : Measurable (fun q : A × (ℝ × X) ↦ B (T-q.2.1).toNNReal q.1) :=
    hB.comp (((measurable_const.sub measurable_snd.fst).real_toNNReal).prodMk measurable_fst)
  exact ((RieszHeatConvolution.measurable γ p k.measurable ε).comp
    (measurable_snd.snd.prodMk hm)).ennreal_toReal

include k hC hu hγ hγr hε in
omit [TopologicalSpace X] [FirstCountableTopology X] [SecondCountableTopology X] [BorelSpace X]
  [MeasurableSpace A] in
theorem physical_eq_shifted (a : A) (q : ℝ × X) :
    AdmissibleJointFields.physical μ (K := RK) (fun q ↦ F (a,q)) q =
      shiftedRaw p γ B T ε (a,q) := by
  by_cases h : q.1 ∈ Ioo 0 T
  · let z := B (T-q.1).toNNReal a
    have he : (fun y ↦ F (a,(q.1,y))) = p ε z := by
      funext y
      exact indicator_of_mem h _
    have hpot : AdmissibleTests.absolutePotential μ RK (p ε z) q.2 =
        RieszHeatConvolution.shifted γ p ε q.2 z :=
      RieszHeatRows.absolutePotential_row μ p k.measurable k.nonneg k.symmetric k.chapman γ ε hε z q.2
    have hf : AdmissibleTests.absolutePotential μ RK (p ε z) q.2 < ∞ :=
      hpot.trans_lt (RieszHeatConvolution.shifted_lt_top p k.measurable k.nonneg γ r C
        hγ (by linarith) hC hu ε hε q.2 z)
    have hn := AdmissiblePotential.integral_norm_row μ
      (RieszKernel.measurable γ p k.measurable) (f := p ε z)
      (k.measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))) hf
    rw [hpot] at hn
    change AdmissiblePotential.potential μ RK (fun y ↦ F (a,(q.1,y))) q.2 = _
    rw [he]
    simpa only [AdmissiblePotential.potential, shiftedRaw, indicator_of_mem h, norm_mul,
      Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg (k.nonneg ε hε z _)] using hn
  · have he : (fun y ↦ F (a,(q.1,y))) = (0 : X → ℝ) := by
      funext y
      exact indicator_of_notMem h _
    change AdmissiblePotential.potential μ RK (fun y ↦ F (a,(q.1,y))) q.2 = _
    rw [he]
    simp [AdmissiblePotential.potential, shiftedRaw, indicator_of_notMem h]

theorem shifted_ae (a : A) :
    J (D a) =ᵐ[(dt).prod μ] fun q ↦ shiftedRaw p γ B T ε (a,q) :=
  (physical_ae μ p k hp r C hC hu γ hγ hγr B hB T ε hε a).trans
    (Eventually.of_forall (physical_eq_shifted μ p k r C hC hu γ hγ hγr B T ε hε a))

theorem stronglyMeasurable_direction [IsSeparable ((dt).prod μ)] : StronglyMeasurable D := by
  let Q : A × (ℝ × X) → ℝ :=
    AdmissibleJointFields.physical μ (K := RK)
      (fun q : (A × ℝ) × X ↦ F (q.1.1,(q.1.2,q.2))) ∘ (fun q ↦ ((q.1,q.2.1),q.2.2))
  have hm : Measurable Q := (AdmissibleJointFields.measurable_physical μ hK
    ((WhiteSmoothedPath.measurable_raw p k.measurable B hB T ε).comp (by fun_prop))).comp
      (by fun_prop)
  have hf (a : A) : MemLp (fun q ↦ Q (a,q)) 2 ((dt).prod μ) :=
    (Lp.memLp (J (D a))).ae_eq (physical_ae μ p k hp r C hC hu γ hγ hγr B hB T ε hε a)
  let L := HilbertFieldRange.recover dt μ (RieszSobolev.realization μ γ p k.measurable)
  have he (a : A) : L (JointL2Sections.field ((dt).prod μ) Q hf a) = D a := by
    have hQ : JointL2Sections.field ((dt).prod μ) Q hf a = J (D a) :=
      Lp.ext ((hf a).coeFn_toLp.trans
        (physical_ae μ p k hp r C hC hu γ hγ hγr B hB T ε hε a).symm)
    rw [hQ]
    exact HilbertFieldRange.recover_product dt μ (RieszSobolev.realization μ γ p k.measurable) (D a)
  rw [show D = fun a ↦ L (JointL2Sections.field ((dt).prod μ) Q hf a) from funext (fun a ↦ (he a).symm)]
  exact L.continuous.comp_stronglyMeasurable
    (JointL2Sections.stronglyMeasurable_section ((dt).prod μ) Q hm hf)

include hT in
theorem norm_direction_le (a : A) : ‖D a‖ ≤ Real.sqrt (T * M) := by
  have hbound : (∫ t, ‖directionRaw μ p k r C hu γ hγ hγr B T ε hε (a,t)‖ ^ 2 ∂dt) ≤
      ∫ t, (Ioo 0 T).indicator (fun _ ↦ M) t ∂dt := by
    have hi := (memLp_two_iff_integrable_sq_norm
      (memLp_raw μ p k hp r C hC hu γ hγ hγr B hB T ε hε a).aestronglyMeasurable).mp
        (memLp_raw μ p k hp r C hC hu γ hγ hγr B hB T ε hε a)
    have hf : Integrable (fun t : ℝ ↦ (Ioo 0 T).indicator (fun _ ↦ M) t) dt := by
      rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn, TemporalNoise.timeMeasure,
        Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (show Ioo (0 : ℝ) T ⊆ Ioi 0 from fun _ h ↦ h.1)]
      exact integrableOn_const (Real.volume_Ioo.trans_lt ENNReal.ofReal_lt_top).ne
    exact integral_mono hi hf (fun t ↦ norm_raw_sq_le μ p k r C hC hu γ hγ hγr B T ε hε a t)
  rw [integral_indicator measurableSet_Ioo, TemporalNoise.timeMeasure,
    Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (show Ioo (0 : ℝ) T ⊆ Ioi 0 from fun _ h ↦ h.1),
    setIntegral_const, Real.volume_real_Ioo, sub_zero, smul_eq_mul, max_eq_left hT.le] at hbound
  rw [← Real.sqrt_sq (norm_nonneg (D a))]
  apply Real.sqrt_le_sqrt
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine Eq.trans_le (integral_congr_ae ?_) hbound
  filter_upwards [(memLp_raw μ p k hp r C hC hu γ hγ hγr B hB T ε hε a).coeFn_toLp] with t ht
  change (D a) t = _ at ht
  rw [ht, real_inner_self_eq_norm_sq]

end BCCK.RieszSmoothedPath

module
public import BCCK.SourceRieszSpectralAgreement
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! # Original finite time cutoffs converge to the actual spectral inverse -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1800000

namespace BCCK.SourceRieszSpectralAgreement

open HeatResolventComplexification

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (s : SourceHeatKernelProperties.SemigroupData μ p)

local notation "hc" => SourceHeatGeneratorIdentification.orbitContinuous μ p
  k.measurable k.nonneg k.mass k.symmetric r C hu s

/-- The finite Bochner truncation uses the actual given heat and original Gamma normalization. -/
def timeCutoff (γ : ℝ) (f : Lp ℝ 2 μ) (R : ℝ) : Lp ℝ 2 μ :=
  (Real.Gamma γ)⁻¹ • ∫ t in (0 : ℝ)..R, t ^ (γ-1) • s.operator t.toNNReal f

/-- The original L² and L¹ heat estimates give convergence of the whole family of positive time cutoffs. -/
theorem timeCutoff_tendsto (γ : ℝ) (hγ : 0 < γ) (hγr : γ < r/2)
    (f : Lp ℝ 2 μ) (hf : Integrable (f : X → ℝ) μ) :
    ∃ hd : ofReal μ f ∈ (inverse μ p k r C hu s γ hγ).domain,
      Tendsto (timeCutoff μ p s γ f) atTop
        (𝓝 (realPart μ (inverse μ p k r C hu s γ hγ ⟨ofReal μ f,hd⟩))) := by
  have htime := HeatL1Gamma.norm_time_integrable μ p k.measurable k.nonneg k.mass k.symmetric
    r C hu hc k.chapman γ hγ hγr f hf
  have hactual : IntegrableOn (fun t : ℝ ↦ t ^ (γ-1) * ‖s.operator t.toNNReal f‖) (Ioi 0) := by
    simpa only [evolution_eq μ p k r C hu s] using htime
  have hweight := OriginalInverseReal.weightedHeat_integrable μ p k.measurable k.nonneg k.mass
    k.symmetric r C hu hc γ f htime
  have hI : IntegrableOn (fun t : ℝ ↦ t ^ (γ-1) • s.operator t.toNNReal f) (Ioi 0) := by
    change IntegrableOn (fun t : ℝ ↦ t ^ (γ-1) •
      HeatL2Decay.evolution μ p k.measurable k.nonneg k.mass k.symmetric r C hu t f) (Ioi 0) at hweight
    simpa only [evolution_eq μ p k r C hu s] using hweight
  obtain ⟨hd,heq⟩ := bochner_gamma μ p k r C hu s (by linarith) γ hγ f hactual
  refine ⟨hd,?_⟩
  rw [heq,HeatResolventComplexification.realPart_ofReal]
  exact (intervalIntegral_tendsto_integral_Ioi 0 hI tendsto_id).const_smul _

/-- A subsequence in the actual Hilbert space gives an almost everywhere limit of the cutoff classes. -/
theorem timeCutoff_subsequence (γ : ℝ) (hγ : 0 < γ) (hγr : γ < r/2)
    (f : Lp ℝ 2 μ) (hf : Integrable (f : X → ℝ) μ) :
    ∃ hd : ofReal μ f ∈ (inverse μ p k r C hu s γ hγ).domain,
      ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂μ,
        Tendsto (fun n ↦ timeCutoff μ p s γ f (ns n : ℝ) x) atTop
          (𝓝 (realPart μ (inverse μ p k r C hu s γ hγ ⟨ofReal μ f,hd⟩) x)) := by
  obtain ⟨hd,h⟩ := timeCutoff_tendsto μ p k r C hu s γ hγ hγr f hf
  refine ⟨hd,?_⟩
  have hseq := h.comp tendsto_natCast_atTop_atTop
  exact (tendstoInMeasure_of_tendsto_Lp hseq).exists_seq_tendsto_ae

variable [SigmaFinite μ]

include k hu in

/-- The finite heat integral in the actual L² space has the literal time-integrated kernel row as representative. -/
theorem timeCutoff_ae_row (γ : ℝ) (hγ : 0 < γ) (hγr : γ < r/2)
    (f : Lp ℝ 2 μ) (hf : Integrable (f : X → ℝ) μ) (R : ℝ) (hR : 0 ≤ R) :
    (timeCutoff μ p s γ f R : X → ℝ) =ᵐ[μ] fun x ↦
      (Real.Gamma γ)⁻¹ * ∫ t in (0 : ℝ)..R, HeatWeightedPairing.density μ p γ f t x := by
  let S := Ioc (0:ℝ) R
  let U := OriginalInverseReal.weightedHeat μ p k.measurable k.nonneg k.mass k.symmetric r C hu γ f
  let F := HeatWeightedPairing.density μ p γ f
  let v := ∫ t in S, U t
  let row := fun x ↦ ∫ t in S, F t x
  have hsub : S ⊆ Ioi (0:ℝ) := Ioc_subset_Ioi_self
  have htime := HeatL1Gamma.norm_time_integrable μ p k.measurable k.nonneg k.mass k.symmetric
    r C hu hc k.chapman γ hγ hγr f hf
  have hU : IntegrableOn U (Ioi 0) := OriginalInverseReal.weightedHeat_integrable μ p k.measurable
    k.nonneg k.mass k.symmetric r C hu hc γ f htime
  have hV : IntegrableOn U S := hU.mono_set hsub
  have hprod (g : Lp ℝ 2 μ) : Integrable (fun q : ℝ × X ↦ F q.1 q.2 * g q.2)
      ((volume.restrict S).prod μ) :=
    (HeatWeightedPairing.integrable_density_pair μ p k.measurable k.nonneg k.mass k.symmetric
      r C hu γ f g hU).mono_measure
        (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
  have hpair (g : Lp ℝ 2 μ) :
      inner ℝ g v = ∫ x, row x * g x ∂μ := by
    have hi := (innerSL ℝ g).integral_comp_comm hV
    simp only [innerSL_apply_apply] at hi
    rw [show v = ∫ t in S, U t from rfl, ← hi]
    calc
      _ = ∫ t in S, ∫ x, F t x*g x ∂μ := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro t ht
        dsimp only
        rw [PAM.L2Pairing.inner_eq_integral_mul]
        apply integral_congr_ae
        filter_upwards [HeatWeightedPairing.coeFn_weightedHeat μ p k.measurable
          k.nonneg k.mass k.symmetric r C hu γ f t (hsub ht)] with x hx
        change U t x = F t x at hx
        rw [hx,mul_comm]
      _ = ∫ x, (∫ t in S, F t x*g x) ∂μ := integral_integral_swap (hprod g)
      _ = _ := by simp only [integral_mul_const,row]
  have htest (A : Set X) (hA : MeasurableSet A) (hAμ : μ A < ⊤) :
      IntegrableOn row A μ ∧ (∫ x in A, v x ∂μ) = ∫ x in A, row x ∂μ := by
    let g := indicatorConstLp 2 hA hAμ.ne (1:ℝ)
    have hg : (g : X → ℝ) =ᵐ[μ] A.indicator (fun _ ↦ (1:ℝ)) := indicatorConstLp_coeFn
    have he : (fun x ↦ row x*g x) =ᵐ[μ] A.indicator row := by
      filter_upwards [hg] with x hx
      by_cases hh : x ∈ A <;> simp [hx,hh]
    have hI : Integrable (fun x ↦ row x*g x) μ := by
      simpa only [integral_mul_const,row] using (hprod g).integral_prod_right
    refine ⟨(integrable_indicator_iff hA).mp (hI.congr he),?_⟩
    have h := (MeasureTheory.L2.inner_indicatorConstLp_one hA hAμ.ne v).symm
    change (∫ x in A, v x ∂μ) = inner ℝ g v at h
    rw [h,hpair g,integral_congr_ae he,integral_indicator hA]
  have hrep : (v : X → ℝ) =ᵐ[μ] row :=
    ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun _ _ h ↦ integrableOn_Lp_of_measure_ne_top v (by norm_num) h.ne)
      (fun A hA h ↦ (htest A hA h).1) (fun A hA h ↦ (htest A hA h).2)
  have heq : timeCutoff μ p s γ f R = (Real.Gamma γ)⁻¹ • v := by
    unfold timeCutoff
    rw [intervalIntegral.integral_of_le hR]
    congr 1
    apply integral_congr_ae
    filter_upwards with t
    dsimp only [U,OriginalInverseReal.weightedHeat]
    rw [evolution_eq μ p k r C hu s]
  rw [heq]
  filter_upwards [Lp.coeFn_smul ((Real.Gamma γ)⁻¹) v,hrep] with x hx hx'
  rw [hx,Pi.smul_apply,smul_eq_mul,hx',intervalIntegral.integral_of_le hR]

/-- Both limiting mechanisms identify the actual original inverse at almost every spatial point. -/
theorem timeCutoff_identifies_subsequence (γ : ℝ) (hγ : 0 < γ) (hγr : γ < r/2)
    (f : Lp ℝ 2 μ) (hf : Integrable (f : X → ℝ) μ) (hb : MemLp (f : X → ℝ) ∞ μ) :
    ∃ hd : ofReal μ f ∈ (inverse μ p k r C hu s γ hγ).domain,
      ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂μ,
        let a := fun n ↦ (Real.Gamma γ)⁻¹ *
          ∫ t in (0 : ℝ)..(ns n : ℝ), HeatWeightedPairing.density μ p γ f t x
        let y := realPart μ (inverse μ p k r C hu s γ hγ ⟨ofReal μ f,hd⟩) x
        let z := ∫ y, (RieszKernel.kernel γ p x y).toReal * f y ∂μ
        Tendsto a atTop (𝓝 y) ∧ Tendsto a atTop (𝓝 z) ∧ y = z := by
  obtain ⟨hd,ns,hns,h⟩ := timeCutoff_subsequence μ p k r C hu s γ hγ hγr f hf
  have hR : ∀ n, (timeCutoff μ p s γ f (ns n : ℝ) : X → ℝ) =ᵐ[μ] fun x ↦ (Real.Gamma γ)⁻¹ *
      ∫ t in (0 : ℝ)..(ns n : ℝ), HeatWeightedPairing.density μ p γ f t x :=
    fun n ↦ timeCutoff_ae_row μ p k r C hu s γ hγ hγr f hf _ (Nat.cast_nonneg _)
  refine ⟨hd,ns,hns,?_⟩
  filter_upwards [h,ae_all_iff.mpr hR] with x hx hxR
  dsimp only
  have hfirst := hx.congr (fun n ↦ hxR n)
  have hi : IntegrableOn (fun t ↦ HeatWeightedPairing.density μ p γ f t x) (Ioi 0) := by
    have hp := (RieszSignedTime.integrable_row μ p k.measurable k.nonneg k.mass r C hu γ hγ
      (by linarith) (Lp.stronglyMeasurable f).measurable hf hb x).integral_prod_left
    simp_rw [mul_assoc,integral_const_mul] at hp
    exact hp
  have hl := intervalIntegral_tendsto_integral_Ioi 0 hi (tendsto_natCast_atTop_atTop.comp hns.tendsto_atTop)
  have hsecond := hl.const_mul ((Real.Gamma γ)⁻¹)
  change Tendsto (fun n ↦ (Real.Gamma γ)⁻¹ * ∫ t in (0 : ℝ)..(ns n : ℝ),
    HeatWeightedPairing.density μ p γ f t x) atTop
      (𝓝 ((Real.Gamma γ)⁻¹ * ∫ t in Ioi (0 : ℝ), t ^ (γ-1) * ∫ y, p t x y * f y ∂μ)) at hsecond
  rw [← RieszSignedTime.potential_eq_time μ p k.measurable k.nonneg k.mass r C hu γ hγ
      (by linarith) (Lp.stronglyMeasurable f).measurable hf hb x] at hsecond
  exact ⟨hfirst,hsecond,tendsto_nhds_unique hfirst hsecond⟩

end BCCK.SourceRieszSpectralAgreement

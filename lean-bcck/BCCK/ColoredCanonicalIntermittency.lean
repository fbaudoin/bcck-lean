module
public import BCCK.ColoredCanonicalQuantitativeRate
public import BCCK.MomentRateConvexity
public import BCCK.SourceFirstMomentRate

/-! # Intermittency for the canonical positive-order rates -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter UniformSpace
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredCanonicalIntermittency
open FundamentalWhiteJoint ColoredNonnegativeKernel

variable {X A Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mA : MeasurableSpace A] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  (Q : X → Measure A) [∀ x, IsProbabilityMeasure (Q x)]
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (hcont : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hlaw : ∀ t : ℝ≥0, 0 < t → ∀ x, ∀ E : Set X, MeasurableSet E →
    (Q x).real (B t ⁻¹' E) = ∫ y in E, p t x y ∂μ)
  (ℱ : Filtration ℝ≥0 mA) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState Q ℱ B)
  (hPath : ∀ x, ∀ᵐ ω ∂Q x, Continuous (fun t ↦ B t ω))
  (hstart : ∀ x, ∀ᵐ ω ∂Q x, B 0 ω = x)
  (r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hD : 0 < 1+2*γ-r)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p heat.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p heat.measurable)))

variable (dh CV cv : ℝ) (hCV : 0 < CV) (hcv : 0 < cv)
  (hLower : ∀ x : X, ∀ R > 0, ENNReal.ofReal (cv*R^dh) ≤ μ (Metric.ball x R))
  (hUpper : ∀ x : X, ∀ R > 0, μ (Metric.ball x R) ≤ ENNReal.ofReal (CV*R^dh))

local notation "ub" => FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu
local notation "one" => (fun _ : X ↦ (1:ℝ))
local notation "NN" => (memLp_top_of_bound aestronglyMeasurable_const 1
  (ae_of_all μ (fun _ ↦ norm_one.le)) : MemLp one ⊤ μ)
local notation "W" => fun b f hf hb ↦
  ColoredChaosJointField.field μ p heat r C ub γ hγ h2γr hC.le hD f hf hb b D basis
local notation "M" => fun β ↦ ColoredProfileMoments.moment μ p heat β r dw c C hdw hc hC
  γ hγ h2γr hD hl hu D basis
local notation "K" => fun β ↦ ColoredNonnegativeKernel.kernel μ p heat β r dw c C hdw hc hC
  γ hγ h2γr hD hl hu D basis

variable (hdim : dw*r = dh) (hAdm : Parameters.Admissible dh dw γ)

include s hB hcont hlaw hadapt hsmp hPath hstart hdw hl hCV hcv hLower hUpper hdim hAdm in
/-- The same canonical colored rate family is convex, strictly normalized and divergent. -/
theorem exists_family (o : X) (β : ℝ) (hβ : 0 < β) :
    ∃ Λ : ℝ → ℝ, Λ 1 = 0 ∧ ConvexOn ℝ (Ici 1) Λ ∧
      StrictMonoOn (fun q ↦ Λ q/q) (Ici 1) ∧ Tendsto (fun q ↦ Λ q/q) atTop atTop ∧
      ∀ q ≥ 1, ∀ (x : X) (u₀ : X → ℝ) (hu₀ : Measurable u₀) (hb : MemLp u₀ ⊤ μ),
        0 ≤ᵐ[μ] u₀ → ¬ u₀ =ᵐ[μ] 0 →
        Tendsto (fun t ↦ Real.log (∫ ω, W β u₀ hu₀ hb ((t,x),ω)^q ∂P)/t) atTop (𝓝 (Λ q)) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  obtain ⟨K₁,K₂,hK₁,_hK₂,h⟩ := ColoredCanonicalQuantitativeRate.bounds μ p heat s Q B hB hcont
    hlaw ℱ hadapt hsmp hPath hstart r dw c C hdw hc hC γ hγ h2γr hD hl hu D basis
    dh CV cv hCV hcv hLower hUpper hdim hAdm o
  let Λ (q : ℝ) := if hq : 1 ≤ q then (h β hβ q hq).choose else 0
  have hSpec (q : ℝ) (hq : 1 ≤ q) := (h β hβ q hq).choose_spec
  have hΛ (q : ℝ) (hq : 1 ≤ q) : Λ q = (h β hβ q hq).choose := dite_eq_left hq
  have hRate (q : ℝ) (hq : 1 ≤ q) :
      ∀ (x : X) (u₀ : X → ℝ) (hu₀ : Measurable u₀) (hb : MemLp u₀ ⊤ μ),
        0 ≤ᵐ[μ] u₀ → ¬ u₀ =ᵐ[μ] 0 →
        Tendsto (fun t ↦ Real.log (∫ ω, W β u₀ hu₀ hb ((t,x),ω)^q ∂P)/t) atTop (𝓝 (Λ q)) := by
    rw [hΛ q hq]
    exact (hSpec q hq).2.1
  have hLowerQ (q : ℝ) (hq : 1 < q) :
      K₁*q*(β^2*(q-1))^(dw/((1+2*γ)*dw-dh)) ≤ Λ q := by
    rw [hΛ q hq.le]
    exact (hSpec q hq.le).2.2.1 hq
  have hpos (q : ℝ) (hq : 1 < q) : 0 < Λ q :=
    (mul_pos (mul_pos hK₁ (zero_lt_one.trans hq))
      (Real.rpow_pos_of_pos (mul_pos (sq_pos_of_pos hβ) (sub_pos.mpr hq)) _)).trans_le (hLowerQ q hq)
  have hOne : ¬ (one : X → ℝ) =ᵐ[μ] 0 := by
    intro hOne
    have hμ : μ (Metric.ball o 1) ≠ 0 := by
      apply ne_of_gt
      refine (ENNReal.ofReal_pos.mpr ?_).trans_le (hLower o 1 zero_lt_one)
      simpa only [Real.one_rpow,mul_one] using hcv
    have hzero : μ Set.univ = 0 := by
      apply ae_iff.mp at hOne
      simpa using hOne
    exact hμ (measure_mono_null (Set.subset_univ _) hzero)
  let Z (t : ℝ) (ω : Ω) := W β one measurable_const NN ((t,o),ω)
  let Y (t : ℝ) (ω : Ω) := max 0 (Z t ω)
  have hZ (t : ℝ) : Measurable (Z t) :=
    (ColoredChaosJointField.measurable_field μ p heat r C ub γ hγ h2γr hC.le hD
      one measurable_const NN β D basis).comp (measurable_const.prodMk measurable_id)
  have hm (t : ℝ) : Measurable (Y t) := measurable_const.max (hZ t)
  have hn (t : ℝ) (ω : Ω) : 0 ≤ Y t ω := le_max_left _ _
  have hAE (t : ℝ) (ht : 0 < t) : Y t =ᵐ[P] Z t := by
    let T : ℝ≥0 := ⟨t,ht.le⟩
    have hn' := RieszWickNonneg.chaos_ae_nonneg μ p heat hcont s r C hC.le ub γ hγ h2γr hD
      Q B hB hlaw ℱ hadapt hsmp one measurable_const NN (ae_of_all μ (fun _ ↦ zero_le_one))
      β hβ.le T ht o (hstart o) D basis
    have he := ColoredChaosJointField.field_ae μ p heat r C ub γ hγ h2γr hC.le hD
      one measurable_const NN β D basis t ht o
    have hn' : 0 ≤ᵐ[P] Z t := by
      filter_upwards [hn',he] with ω hn he
      change 0 ≤ ColoredChaosJointField.field μ p heat r C ub γ hγ h2γr hC.le hD
        one measurable_const NN β D basis ((t,o),ω)
      rw [he]
      exact hn
    exact hn'.mono (fun ω hω ↦ max_eq_right hω)
  have hi (t : ℝ) (ht : 0 < t) (q : ℝ) (hq : 1 ≤ q) : Integrable (fun ω ↦ Y t ω^q) P := by
    let flat : X → ℝ≥0∞ := fun _ ↦ 1
    have hf := ColoredProfileMoments.finite μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
      D basis o flat measurable_const 1 ENNReal.one_ne_top (ae_of_all _ (fun _ ↦ le_rfl)) q hq t ht
    have hr := ColoredKernelRepresentation.initial μ p heat s Q B hB hcont hlaw ℱ hadapt hsmp hstart
      β r dw c C hdw hc hC γ hγ h2γr hD hβ.le hl hu D basis t ht o
      one measurable_const NN (ae_of_all μ (fun _ ↦ zero_le_one))
    have hr' : (fun ω ↦ NonnegativeKernelOperator.apply μ (K β 0 t le_rfl ht) flat (o,ω)) =ᵐ[P]
        fun ω ↦ ENNReal.ofReal (Y t ω) := by
      simp only [ENNReal.ofReal_one] at hr
      exact hr.trans ((hAE t ht).mono (fun _ h ↦ congrArg ENNReal.ofReal h.symm))
    rw [ColoredProfileMoments.moment_of_pos μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
       D basis o flat q t ht,
       lintegral_congr_ae (hr'.mono (fun _ h ↦ congrArg (· ^ q) h))] at hf
    refine ⟨((hm t).pow_const q).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    apply lt_top_iff_ne_top.mpr
    have hx (ω : Ω) : ‖Y t ω^q‖ₑ = ENNReal.ofReal (Y t ω)^q := by
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (hn t ω) _),
        ENNReal.ofReal_rpow_of_nonneg (hn t ω) (zero_le_one.trans hq)]
    simpa only [hx] using hf
  have hMean (t : ℝ) (ht : 0 < t) : (∫ ω, Y t ω ∂P) = 1 := by
    rw [integral_congr_ae (hAE t ht)]
    change (∫ ω, W β one measurable_const NN ((t,o),ω) ∂P) = 1
    rw [SourceFirstMomentRate.colored_mean μ p heat r C hC.le ub one measurable_const NN
      β γ hγ h2γr hD D basis t ht o]
    rw [HeatInitialProfile.value,ite_eq_left ht,HeatSpatialSmoothing.average]
    simp only [mul_one,heat.mass t ht o]
  have hYPos (t : ℝ) (ht : 0 < t) (q : ℝ) (hq : 1 ≤ q) : 0 < ∫ ω, Y t ω^q ∂P := by
    have hh := PAM.LogMomentConvexity.moment_le_moment_rpow (μ := P) (p := (1:ℝ))
      (q := q) (hn t) zero_lt_one hq (hi t ht q hq)
    simp only [Real.rpow_one,hMean t ht] at hh
    have hnonneg : 0 ≤ ∫ ω, Y t ω^q ∂P :=
      integral_nonneg (fun ω ↦ Real.rpow_nonneg (hn t ω) q)
    by_contra! hnot
    rw [le_antisymm hnot hnonneg,Real.zero_rpow (one_div_pos.mpr (zero_lt_one.trans_le hq)).ne'] at hh
    norm_num at hh
  have hFlat (q : ℝ) (hq : 1 ≤ q) :
      Tendsto (fun t ↦ Real.log (∫ ω, Y t ω^q ∂P)/t) atTop (𝓝 (Λ q)) := by
    apply (hRate q hq o one measurable_const NN (ae_of_all μ (fun _ ↦ zero_le_one)) hOne).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact congrArg (fun m : ℝ ↦ Real.log m/t) (integral_congr_ae
      ((hAE t ht).symm.mono (fun _ h ↦ congrArg (·^q) h)))
  have h1 : Λ 1 = 0 := by
    have he : Tendsto (fun _ : ℝ ↦ (0:ℝ)) atTop (𝓝 (Λ 1)) := by
      apply (hFlat 1 le_rfl).congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      simp only [Real.rpow_one,hMean t ht,Real.log_one,zero_div]
    exact tendsto_nhds_unique he tendsto_const_nhds
  have hv := MomentRateConvexity.convex P Y hm hn hi hYPos Λ hFlat
  refine ⟨Λ,h1,hv,?_,?_,hRate⟩
  · intro q hq r _hrr hqr
    rcases hq.eq_or_lt with rfl | hq
    · change Λ 1/1 < Λ r/r
      rw [h1,zero_div]
      exact div_pos (hpos r hqr) (zero_lt_one.trans hqr)
    · have hc := MomentRateConvexity.strict_normalized Λ hv h1 q r hq hqr (hpos q hq)
      exact hc.2.trans_le hc.1
  · exact MomentRateConvexity.diverges Λ K₁ β (dw/((1+2*γ)*dw-dh)) hK₁ hβ
      (div_pos (zero_lt_one.trans hdw) (Parameters.growth_denominator_pos
        (zero_lt_one.trans hdw) hAdm)) hLowerQ

end BCCK.ColoredCanonicalIntermittency

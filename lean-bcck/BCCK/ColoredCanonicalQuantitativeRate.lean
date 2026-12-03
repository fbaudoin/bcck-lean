module
public import BCCK.ColoredCanonicalLyapunov
public import BCCK.ColoredChaosMomentRate
public import BCCK.RieszMomentLowerRate

/-! # Exact quantitative bounds for the canonical positive-order rates -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter UniformSpace
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredCanonicalQuantitativeRate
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
local notation "M" => fun b ↦ ColoredChaosMomentRate.moment μ p heat r C ub
  γ hγ h2γr hC.le hD one measurable_const NN b D basis
local notation "crit" => ColoredChaosHigherMoments.critical γ r C

include s hB hcont hlaw hadapt hsmp hstart in
/-- The actual canonical flat-data rate is bounded by the critical positive-order damping. -/
theorem upper_critical (β : ℝ) (hβ : 0 ≤ β) (q : ℝ) (hq : 2 ≤ q) (x : X)
    (ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (hRate : Tendsto (fun t ↦ Real.log (∫ ω, W β one measurable_const NN ((t,x),ω)^q ∂P)/t)
      atTop (𝓝 ℓ)) : ℓ ≤ q*crit β q/2 := by
  have hCrt := ColoredChaosHigherMoments.critical_nonneg γ r C β q hq hγ h2γr hC.le hD
  rcases hℓ.eq_or_lt with he | hpos
  · rw [← he]
    positivity
  have hNN : Tendsto (fun T : ℝ≥0 ↦ Real.log (M β q T x)/(T:ℝ)) atTop (𝓝 ℓ) := by
    apply (hRate.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ≥0)] with T hT
    have hT' : 0 < (T:ℝ) := NNReal.coe_pos.mpr hT
    rw [ColoredChaosMomentRate.moment, dite_eq_left hT']
    apply congrArg (fun v : ℝ ↦ Real.log v/(T:ℝ))
    apply integral_congr_ae
    have hn := RieszWickNonneg.chaos_ae_nonneg μ p heat hcont s r C hC.le ub γ hγ h2γr hD
      Q B hB hlaw ℱ hadapt hsmp one measurable_const NN (ae_of_all μ (fun _ ↦ zero_le_one))
      β hβ T hT' x (hstart x) D basis
    have he := ColoredChaosJointField.field_ae μ p heat r C ub γ hγ h2γr hC.le hD
      one measurable_const NN β D basis T hT' x
    filter_upwards [hn,he] with ω hn he
    simp only [id_eq, he, abs_of_nonneg hn]
  have hM (T : ℝ≥0) : 0 ≤ M β q T x := by
    dsimp only
    by_cases hT : 0 < (T:ℝ)
    · rw [ColoredChaosMomentRate.moment, dite_eq_left hT]
      exact integral_nonneg (fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
    · rw [ColoredChaosMomentRate.moment, dite_eq_right hT]
  have hpositive : ∀ᶠ T in atTop, 0 < M β q T x := by
    filter_upwards [hNN.eventually (eventually_gt_nhds hpos)] with T hT
    by_contra! h
    have hz := le_antisymm h (hM T)
    rw [hz, Real.log_zero, zero_div] at hT
    exact (lt_irrefl 0) hT
  have hExp : PAM.FiniteMomentExponent.HasExponent (fun T ↦ M β q T x) ℓ := ⟨hpositive,hNN⟩
  have hUpper := ColoredChaosMomentRate.upperRate_le_critical μ p heat r C ub γ hγ h2γr
    hC.le hD one measurable_const NN β D basis q hq x
  rw [PAM.MomentUpperRate.upperRate_of_hasExponent hExp] at hUpper
  exact EReal.coe_le_coe_iff.mp hUpper

variable (hdim : dw*r = dh) (hAdm : Parameters.Admissible dh dw γ)

include s hB hcont hlaw hadapt hsmp hPath hstart hdw hl hCV hcv hLower hUpper hdim hAdm in
/-- Rate constants are chosen before coupling and moment order, using the same original canonical family. -/
theorem bounds (o : X) :
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧ ∀ β > 0, ∀ q ≥ 1, ∃ ℓ : ℝ, 0 ≤ ℓ ∧
      (∀ (x : X) (u₀ : X → ℝ) (hu₀ : Measurable u₀) (hb : MemLp u₀ ⊤ μ),
        0 ≤ᵐ[μ] u₀ → ¬ u₀ =ᵐ[μ] 0 →
        Tendsto (fun t ↦ Real.log (∫ ω, W β u₀ hu₀ hb ((t,x),ω)^q ∂P)/t) atTop (𝓝 ℓ)) ∧
      (1 < q → K₁*q*(β^2*(q-1))^(dw/((1+2*γ)*dw-dh)) ≤ ℓ) ∧
      (2 ≤ q → ℓ ≤ K₂*q*(β^2*(q-1))^(dw/((1+2*γ)*dw-dh))) := by
  have hr : 0 ≤ r := (lt_trans (by positivity : 0 < 2*γ) h2γr).le
  obtain ⟨K₁,hK₁,hLowerRate⟩ := RieszMomentLowerRate.lower μ p heat s Q B hB hcont hlaw ℱ
    hadapt hsmp hPath hstart r dw c C hdw hc hC hr γ hγ h2γr hD hl hu dh cv CV hcv hCV hdim
    hLower hUpper D basis hAdm
  let a := (1+2*γ-r)⁻¹
  let J := ColoredChaosHigherMoments.constant γ r C
  let K₂ := 1+J^a/2
  have hJ : 0 ≤ J := ColoredChaosHigherMoments.constant_nonneg γ r C hγ h2γr hC.le hD
  have hJa := Real.rpow_nonneg hJ a
  have hK₂ : 0 < K₂ := by dsimp only [K₂]; linarith
  have he : dw/((1+2*γ)*dw-dh) = a := by
    rw [← hdim, show (1+2*γ)*dw-dw*r = dw*(1+2*γ-r) by ring, mul_comm dw]
    exact div_mul_cancel_right₀ (ne_of_gt (zero_lt_one.trans hdw)) _
  refine ⟨K₁,K₂,hK₁,hK₂,?_⟩
  intro β hβ q hq
  obtain ⟨ℓ,hℓ,hRate⟩ := ColoredCanonicalLyapunov.exists_rate μ p heat s Q B hB hcont hlaw ℱ
    hadapt hsmp hstart β r dw c C hdw hc hC γ hγ h2γr hD hβ.le hl hu D basis
    dh CV cv hCV hcv hLower hUpper o q hq
  have hOne : ¬ (one : X → ℝ) =ᵐ[μ] 0 := by
    have hμ : μ (Metric.ball o 1) ≠ 0 := by
      apply ne_of_gt
      refine (ENNReal.ofReal_pos.mpr ?_).trans_le (hLower o 1 zero_lt_one)
      simpa only [Real.one_rpow, mul_one] using hcv
    intro h
    have hm : μ Set.univ = 0 := by
      apply ae_iff.mp at h
      simpa using h
    exact hμ (measure_mono_null (Set.subset_univ _) hm)
  have hFlat := hRate o one measurable_const NN (ae_of_all μ (fun _ ↦ zero_le_one)) hOne
  refine ⟨ℓ,hℓ,hRate,fun hq' ↦ hLowerRate β hβ q hq' o ℓ hFlat,?_⟩
  intro hq'
  have h := upper_critical μ p heat s Q B hB hcont hlaw ℱ hadapt hsmp hstart r dw c C hc hC
    γ hγ h2γr hD hu D basis β hβ.le q hq' o ℓ hℓ hFlat
  have hB : 0 ≤ β^2*(q-1) := mul_nonneg (sq_nonneg _) (by linarith)
  rw [he]
  calc
    _ ≤ q*crit β q/2 := h
    _ = (J^a/2)*q*(β^2*(q-1))^a := by
      unfold ColoredChaosHigherMoments.critical
      change q*(J*(q-1)*β^2)^a/2 = _
      rw [show J*(q-1)*β^2 = J*(β^2*(q-1)) by ring, Real.mul_rpow hJ hB]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hB a)
      apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hq)
      dsimp only [K₂]
      linarith

end BCCK.ColoredCanonicalQuantitativeRate

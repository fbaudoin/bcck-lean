module
public import BCCK.BoundedRestartField
public import BCCK.RestartTargetSubtraction
public import BCCK.TimeWeightedColoredFiniteTerm

/-! Damped uniqueness on the actual bounded-second-moment post-restart mild class. -/

@[expose] public section
open MeasureTheory Filter Set
open scoped NNReal ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredBoundedRestart

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2*γ < r) (hD : 0 < 1+2*γ-r) (hC : 0 ≤ C)
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p heat.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p heat.measurable)))
  (β a b : ℝ)

local notation "Term" => ColoredScalarTerms.Term μ (RieszKernel.measurable γ p heat.measurable) D
local notation "F" => BoundedRestartField.Field (X := X) P D.filtration a b
local notation "V" => ColoredScalarTerms.value basis
local notation "Φ" => fun T x u ↦ RandomCovarianceEnergy.temporalWeighted (AdditiveHeatConvolution.kernel p T x) u

/-- The actual same-noise mild relation with a random restart profile. -/
def Solves (u : F) (g : X × Ω → ℝ) : Prop :=
  ∀ T : ℝ≥0, (T:ℝ) ∈ Ioc a b → ∀ x, ∃ e : Term,
    e.horizon = T ∧ e.field = Φ T x u.value ∧
      (fun ω ↦ u.value (((T:ℝ),ω),x)) =ᵐ[P]
        (fun ω ↦ BoundedRestartField.heatInitial μ p g a T x ω + β*V e ω)

private theorem term_ext (e f : Term) (h₁ : e.horizon = f.horizon) (h₂ : e.field = f.field) :
    e = f := by
  cases e
  cases f
  dsimp only at h₁ h₂
  cases h₁
  cases h₂
  rfl

include hu hγ hγr hD hC in
/-- The source bounded-moment zero-profile difference vanishes at each fixed terminal and endpoint. -/
theorem zero (ha : 0 ≤ a) (u : F) (hmild : Solves μ p heat γ D basis β a b u 0) :
    ∀ t ∈ Ioc a b, ∀ x, (fun ω ↦ u.value ((t,ω),x)) =ᵐ[P] 0 := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  obtain ⟨ρ,hρ₁,hk⟩ := ColoredHeatDamping.exists_damping γ r C β 1 hD zero_lt_one
  have hρ : 0 < ρ := zero_lt_one.trans_le hρ₁
  let k := ColoredHeatChainEnergy.lagConstant γ r C ρ β
  have hk₀ : 0 ≤ k := ColoredHeatChainEnergy.lagConstant_nonneg r C γ hγ hγr hC β ρ hρ hD
  let R := HeatExponentialEnergy.coefficient γ r C
  have hR : 0 ≤ R := HeatExponentialEnergy.coefficient_nonneg γ r C hγ hγr hC
  let M := fun t x ↦ ∫ ω, u.value ((t,ω),x)^2 ∂P
  have hM₀ : ∀ t x, 0 ≤ M t x := fun _ _ ↦ integral_nonneg (fun _ ↦ sq_nonneg _)
  obtain ⟨K,hKc,hMb⟩ := u.bounded_second
  have step (B : ℝ) (hB : 0 ≤ B) (hEnv : ∀ t ∈ Ioc a b, ∀ x, M t x ≤ B*Real.exp (ρ*t))
      (t : ℝ) (ht : t ∈ Ioc a b) (x : X) : M t x ≤ (k*B)*Real.exp (ρ*t) := by
    have ht₀ : 0 < t := ha.trans_lt ht.1
    let T : ℝ≥0 := ⟨t,ht₀.le⟩
    let N := fun s : ℝ ↦ B*Real.exp (ρ*s)
    have hN (s : ℝ) : 0 ≤ N s := mul_nonneg hB (Real.exp_pos _).le
    have hsecond (s : ℝ) (hs : s ∈ Ioo (0:ℝ) T) (y : X) :
        (∫⁻ ω, ENNReal.ofReal (u.value ((s,ω),y)^2) ∂P) ≤ ENNReal.ofReal (N s) := by
      by_cases hsa : s ≤ a
      · simp only [u.zero_before s hsa,zero_pow (by decide : (2:ℕ) ≠ 0),ENNReal.ofReal_zero,lintegral_zero,zero_le]
      · have hsb : s ∈ Ioc a b := ⟨lt_of_not_ge hsa,hs.2.le.trans ht.2⟩
        rw [← ofReal_integral_eq_lintegral_ofReal (u.square_memLp s hsb y).integrable_sq
          (Eventually.of_forall fun _ ↦ sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hEnv s hsb y)
    have hE := HeatExponentialEnergy.integral_le (2*γ-r) ρ R B t (by linarith)
      hρ hR hB ht₀
    have hfin := hE.trans_lt ENNReal.ofReal_lt_top
    have hA : ∀ᵐ s ∂GivenScalarIntegral.timeMeasure T, ∀ᵐ y ∂μ,
        AEStronglyMeasurable[D.filtration s.toNNReal] (fun ω ↦ u.value ((s,ω),y)) P :=
      Eventually.of_forall fun s ↦ Eventually.of_forall (u.adapted_value s)
    obtain ⟨f,hfT,hfW,hBound⟩ := TimeWeightedColoredFiniteTerm.exists_term μ p heat r C hu
      γ hγ hγr hC D basis T x u.value u.measurable_value N hN hsecond hA hfin
    obtain ⟨e,heT,heW,he⟩ := hmild T ht x
    have hef : e = f := term_ext μ p heat γ D e f (heT.trans hfT.symm) (heW.trans hfW.symm)
    have hTco : (T:ℝ) = t := rfl
    have hpoint : (fun ω ↦ u.value ((t,ω),x)) =ᵐ[P] (fun ω ↦ β*V f ω) := by
      rw [hef] at he
      change (fun ω ↦ u.value (((T:ℝ),ω),x)) =ᵐ[P] _ at he
      rw [hTco] at he
      simpa only [BoundedRestartField.heatInitial, Pi.zero_apply, mul_zero, integral_zero, zero_add] using he
    let J := B * R * Real.exp (ρ*t) * ((1/ρ)^((2*γ-r)+1)*Real.Gamma ((2*γ-r)+1))
    have hJ : 0 ≤ J := mul_nonneg (mul_nonneg (mul_nonneg hB hR) (Real.exp_pos _).le)
      (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.Gamma_pos_of_pos (by linarith)).le)
    have hlp := (ENNReal.ofReal_le_ofReal_iff hJ).mp (hBound.trans hE)
    calc
      M t x = ∫ ω, (β*V f ω)^2 ∂P := integral_congr_ae
        (hpoint.mono (fun _ h ↦ congrArg (fun z : ℝ ↦ z^2) h))
      _ = β^2 * ∫ ω, (V f ω)^2 ∂P := by simp_rw [mul_pow, integral_const_mul]
      _ ≤ β^2 * J := mul_le_mul_of_nonneg_left hlp (sq_nonneg _)
      _ = (k*B)*Real.exp (ρ*t) := by
        dsimp only [J,k,R,ColoredHeatChainEnergy.lagConstant]
        ring
  have hz := BoundedRestartContraction.vanishes M a b ρ k K ha hρ hk₀ hk hKc
    (fun t _ x ↦ hM₀ t x) hMb step
  intro t ht x
  have h := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall (fun ω ↦
    sq_nonneg (u.value ((t,ω),x)))) (u.square_memLp t ht x).integrable_sq).mp (hz t ht x)
  exact h.mono (fun _ hw ↦ sq_eq_zero_iff.mp hw)


include hu hγ hγr hD hC in
/-- Two actual mild fields in the same bounded window, with the same random initial profile and noise,
    agree at every fixed terminal and endpoint. -/
theorem unique (ha : 0 ≤ a) (u v : F) (g : X × Ω → ℝ)
    (hu₀ : Solves μ p heat γ D basis β a b u g) (hv₀ : Solves μ p heat γ D basis β a b v g) :
    ∀ t ∈ Ioc a b, ∀ x,
      (fun ω ↦ u.value ((t,ω),x)) =ᵐ[P] fun ω ↦ v.value ((t,ω),x) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let w := BoundedRestartField.sub u v
  have hw : Solves μ p heat γ D basis β a b w 0 := by
    intro T hT x
    have ht₀ : 0 < (T:ℝ) := ha.trans_lt hT.1
    obtain ⟨K,hK,hEnvelope⟩ := w.bounded_second
    let N := fun s : ℝ ↦ K*Real.exp (1*s)
    have hN (s : ℝ) : 0 ≤ N s := mul_nonneg hK (Real.exp_pos _).le
    have hSecond (s : ℝ) (hs : s ∈ Ioo (0:ℝ) T) (y : X) :
        (∫⁻ ω, ENNReal.ofReal (w.value ((s,ω),y)^2) ∂P) ≤ ENNReal.ofReal (N s) := by
      by_cases hsa : s ≤ a
      · simp only [w.zero_before s hsa,zero_pow (by decide : (2:ℕ) ≠ 0),ENNReal.ofReal_zero,lintegral_zero,zero_le]
      · have hsb : s ∈ Ioc a b := ⟨lt_of_not_ge hsa,hs.2.le.trans hT.2⟩
        rw [← ofReal_integral_eq_lintegral_ofReal (w.square_memLp s hsb y).integrable_sq
          (Eventually.of_forall fun _ ↦ sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ((hEnvelope s hsb y).trans ?_)
        exact le_mul_of_one_le_right hK (Real.one_le_exp (mul_nonneg zero_le_one hs.1.le))
    let R := HeatExponentialEnergy.coefficient γ r C
    have hR : 0 ≤ R := HeatExponentialEnergy.coefficient_nonneg γ r C hγ hγr hC
    have hfin := (HeatExponentialEnergy.integral_le (2*γ-r) 1 R K T (by linarith)
      zero_lt_one hR hK ht₀).trans_lt ENNReal.ofReal_lt_top
    have hA : ∀ᵐ s ∂GivenScalarIntegral.timeMeasure T, ∀ᵐ y ∂μ,
        AEStronglyMeasurable[D.filtration s.toNNReal] (fun ω ↦ w.value ((s,ω),y)) P :=
      Eventually.of_forall fun s ↦ Eventually.of_forall (w.adapted_value s)
    obtain ⟨e,heT,heW,_⟩ := TimeWeightedColoredFiniteTerm.exists_term μ p heat r C hu
      γ hγ hγr hC D basis T x w.value w.measurable_value N hN hSecond hA hfin
    obtain ⟨f,hfT,hfW,hf⟩ := hu₀ T hT x
    obtain ⟨j,hjT,hjW,hj⟩ := hv₀ T hT x
    have heq (q : (ℝ × Ω) × X) : f.field q - j.field q = e.field q := by
      rw [hfW,hjW,heW]
      exact (mul_sub _ _ _).symm
    have hI := RestartScalarSubtraction.colored_sub μ (RieszKernel.measurable γ p heat.measurable) D basis f j e (hfT.trans heT.symm)
      (hjT.trans heT.symm) heq
    refine ⟨e,heT,heW,?_⟩
    filter_upwards [hf,hj,hI] with ω hf₀ hj₀ hI₀
    change u.value (((T:ℝ),ω),x) - v.value (((T:ℝ),ω),x) = _
    simp only [hf₀,hj₀,BoundedRestartField.heatInitial,Pi.zero_apply,mul_zero,integral_zero,zero_add]
    linear_combination β * hI₀
  intro t ht x
  have hz := zero μ p heat r C hu γ hγ hγr hD hC D basis β a b ha w hw t ht x
  exact hz.mono (fun _ h ↦ sub_eq_zero.mp h)

end BCCK.ColoredBoundedRestart

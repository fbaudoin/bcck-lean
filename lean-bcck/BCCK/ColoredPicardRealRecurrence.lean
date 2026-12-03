module
public import BCCK.ColoredPicardRealRow
public import BCCK.ColoredPicardTerminalRecurrence
public import BCCK.SourcePicardMomentSupremum
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The real canonical colored Volterra inequality under measurable running moments -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.ColoredPicardRealRecurrence

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [Nonempty X] (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2*γ < r) (hC : 0 ≤ C) (hD : 0 < 1+2*γ-r)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (β : ℝ)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p heat.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p heat.measurable)))

local notation "Ksrc" => ColoredSourceChaosSum.kernels μ p heat r C hu γ hγ hγr hC hD u₀ h₀ hb β
local notation "I" => HilbertWienerTransport.integral D basis
local notation "coeff" => ColoredSourceTimeSections.coefficient μ p heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis
local notation "Msrc" => SourcePicardMomentSupremum.moment
local notation "R" => HeatExponentialEnergy.coefficient γ r C

/-- The actual real spatial supremum, extended by zero at nonpositive times. -/
def momentAt (n : ℕ) (s : ℝ) : ℝ :=
  if hs : 0 < s then Msrc (fun y ↦ I n (Ksrc s hs y n)) else 0

local notation "M" => momentAt μ p heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] [Nonempty X] in
theorem momentAt_of_pos (n : ℕ) (s : ℝ) (hs : 0 < s) :
    M n s = Msrc (fun y ↦ I n (Ksrc s hs y n)) := dite_eq_left hs

local notation "G" => RieszKernel.kernel (2*γ) p

/-- The actual mixed second moment of the original signed coefficient. -/
def mixed (n : ℕ) (q : ℝ × (X × X)) : ℝ :=
  ∫ ω, coeff n ((q.1,ω),q.2.1) * coeff n ((q.1,ω),q.2.2) ∂P

local notation "F" => mixed μ p heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis

omit [Nonempty X] in
theorem measurable_mixed (n : ℕ) : Measurable (F n) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have h₁ : Measurable (fun q : (ℝ × (X × X)) × Ω ↦ ((q.1.1,q.2),q.1.2.1)) :=
    (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd.fst
  have h₂ : Measurable (fun q : (ℝ × (X × X)) × Ω ↦ ((q.1.1,q.2),q.1.2.2)) :=
    (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd.snd
  have hm := ColoredSourceTimeSections.measurable_coefficient μ p heat r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis n
  exact (((hm.comp h₁).mul (hm.comp h₂)).stronglyMeasurable.integral_prod_right' (ν := P)).measurable

omit [Nonempty X] in
theorem mixed_abs_le (n : ℕ) (s : ℝ) (hs : 0 < s) (y z : X) :
    |F n (s,(y,z))| ≤ M n s := by
  let a := I n (Ksrc s hs y n)
  let b := I n (Ksrc s hs z n)
  have hy : (fun ω ↦ coeff n ((s,ω),y)) =ᵐ[P] a := by
    simpa only [ColoredSourceTimeSections.coefficient,dite_eq_left hs] using
      ColoredChaosJointField.termField_ae μ p heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n
        (⟨(s,y),hs⟩ : ColoredChaosJointField.Parameter X)
  have hz : (fun ω ↦ coeff n ((s,ω),z)) =ᵐ[P] b := by
    simpa only [ColoredSourceTimeSections.coefficient,dite_eq_left hs] using
      ColoredChaosJointField.termField_ae μ p heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n
        (⟨(s,z),hs⟩ : ColoredChaosJointField.Parameter X)
  have hval : F n (s,(y,z)) = inner ℝ a b := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hy,hz] with ω ha hb'
    change coeff n ((s,ω),y) * coeff n ((s,ω),z) = inner ℝ (a ω) (b ω)
    rw [ha,hb', RCLike.inner_apply,conj_trivial]
    exact mul_comm _ _
  have hbound (x : X) := ColoredSourceChaosSum.norm_integral_sq_le μ p heat r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis 1 (by norm_num) s hs x n
  have hm (x : X) : ‖I n (Ksrc s hs x n)‖^2 ≤ M n s := by
    rw [momentAt_of_pos μ p heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n s hs]
    exact (SourcePicardMomentSupremum.sampleSecond_eq _).symm.trans_le
      (SourcePicardMomentSupremum.sampleSecond_le _ _ hbound x)
  have ha : ‖a‖^2 ≤ M n s := hm y
  have hb' : ‖b‖^2 ≤ M n s := hm z
  rw [hval]
  refine (abs_real_inner_le_norm a b).trans ?_
  nlinarith only [ha, hb', sq_nonneg (‖a‖ - ‖b‖)]

theorem momentAt_nonneg (n : ℕ) (s : ℝ) (hs : 0 < s) : 0 ≤ M n s := by
  let x : X := Classical.choice inferInstance
  exact (abs_nonneg (F n (s,(x,x)))).trans
    (mixed_abs_le μ p heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n s hs x x)

local notation "lag" => fun n (T s : ℝ) ↦ (T-s)^(2*γ-r) * M n s

/-- With the measurable actual supremum, its original lag kernel is integrable on the full interval. -/
theorem integrable_lag (n : ℕ) (T : ℝ) (hMeas : Measurable (M n)) :
    IntegrableOn (lag n T) (Ioo 0 T) := by
  let B := (lpNorm u₀ ∞ μ)^2 * (ColoredHeatChainEnergy.lagConstant γ r C 1 β)^n
  have hB : 0 ≤ B := mul_nonneg (sq_nonneg _) (pow_nonneg
    (ColoredHeatChainEnergy.lagConstant_nonneg r C γ hγ hγr hC β 1 (by norm_num) hD) _)
  have hT' : IntervalIntegrable (fun s : ℝ ↦ s^(2*γ-r)) volume 0 T :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hpw : IntegrableOn (fun s : ℝ ↦ (T-s)^(2*γ-r)) (Ioo 0 T) := by
    have hr : IntervalIntegrable (fun s : ℝ ↦ (T-s)^(2*γ-r)) volume 0 T := by
      simpa only [sub_self,sub_zero] using (hT'.comp_sub_left T).symm
    exact hr.1.mono_set Ioo_subset_Ioc_self
  refine (hpw.mul_const (B*Real.exp T)).mono'
    ((((measurable_const.sub measurable_id).pow_const _).mul hMeas).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hM₀ := momentAt_nonneg μ p heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n s hs.1
  have hbnd (x : X) := ColoredSourceChaosSum.norm_integral_sq_le μ p heat r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis 1 (by norm_num) s hs.1 x n
  have hMd := SourcePicardMomentSupremum.moment_le _ _ hbnd
  change Msrc (fun x ↦ I n (Ksrc s hs.1 x n)) ≤ B * Real.exp (1*s) at hMd
  have hMbound : M n s ≤ B*Real.exp T := by
    rw [momentAt_of_pos μ p heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n s hs.1]
    refine hMd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB)
    linarith [hs.2]
  change ‖(T-s)^(2*γ-r) * M n s‖ ≤ (T-s)^(2*γ-r) * (B*Real.exp T)
  have hlag := Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) (2*γ-r)
  rw [Real.norm_of_nonneg (mul_nonneg hlag hM₀)]
  exact mul_le_mul_of_nonneg_left hMbound hlag

local notation "Q" => fun n (T s : ℝ) (x : X) ↦ ∫ y, ∫ z,
  p (T-s) x y * p (T-s) x z * (G y z).toReal * F n (s,(y,z)) ∂μ ∂μ

omit [Nonempty X] in
theorem measurable_Q (n : ℕ) (T : ℝ) (x : X) : Measurable (fun s ↦ Q n T s x) := by
  let Ψ : (ℝ × X) × X → ℝ := fun q ↦
    p (T-q.1.1) x q.1.2 * p (T-q.1.1) x q.2 * (G q.1.2 q.2).toReal * F n (q.1.1,(q.1.2,q.2))
  have h₁ : Measurable (fun q : (ℝ × X) × X ↦ (T-q.1.1,(x,q.1.2))) := by fun_prop
  have h₂ : Measurable (fun q : (ℝ × X) × X ↦ (T-q.1.1,(x,q.2))) := by fun_prop
  have hc : Measurable (fun q : (ℝ × X) × X ↦ (q.1.2,q.2)) := by fun_prop
  have hm : Measurable (fun q : (ℝ × X) × X ↦ (q.1.1,(q.1.2,q.2))) := by fun_prop
  have hΨ : Measurable Ψ :=
    (((heat.measurable.comp h₁).mul (heat.measurable.comp h₂)).mul
      (((RieszKernel.measurable (2*γ) p heat.measurable).comp hc).ennreal_toReal)).mul
      ((measurable_mixed μ p heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n).comp hm)
  exact (hΨ.stronglyMeasurable.integral_prod_right' (ν := μ) |>.integral_prod_right' (ν := μ)).measurable

/-- P084-03 in real integrals, once the actual running moment is measurable. -/
theorem moment_succ_le (n : ℕ) (T : ℝ≥0) (hT : 0 < (T:ℝ)) (hMeas : Measurable (M n)) :
    M (n+1) T ≤ R * β^2 * ∫ s in Ioo (0:ℝ) T, (T-s)^(2*γ-r) * M n s := by
  have hLag := integrable_lag μ p heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n T hMeas
  have hRow (x : X) (s : ℝ) (hs : s ∈ Ioo (0:ℝ) T) :
      |Q n T s x| ≤ R * lag n T s := by
    have hF : Measurable (fun q : X × X ↦ F n (s,q)) :=
      (measurable_mixed μ p heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n).comp
        (measurable_const.prodMk measurable_id)
    have h := ColoredPicardRealRow.abs_integral_le μ p heat r C hu γ hγ hγr hC
      (T-s) (sub_pos.mpr hs.2) x (fun q ↦ F n (s,q)) hF (M n s)
      (momentAt_nonneg μ p heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n s hs.1)
      (fun q ↦ mixed_abs_le μ p heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n s hs.1 q.1 q.2)
    exact h.trans_eq (by ring)
  rw [momentAt_of_pos μ p heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis (n+1) T hT]
  apply ciSup_le
  intro x
  have h2 := ColoredPicardTerminalRecurrence.second_moment μ p heat r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis n T x hT
  change SourcePicardMomentSupremum.sampleSecond (I (n+1) (Ksrc T hT x (n+1))) =
      β^2 * (∫ s in Ioo (0:ℝ) T, Q n T s x) at h2
  rw [h2, mul_comm R (β^2), mul_assoc (β^2) R]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg β)
  have hi : IntegrableOn (fun s ↦ Q n T s x) (Ioo (0:ℝ) T) := by
    apply (hLag.const_mul R).mono'
      (measurable_Q μ p heat r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n T x).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hRow x s hs
  rw [← integral_const_mul]
  apply integral_mono_ae hi (hLag.const_mul R)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact (le_abs_self _).trans (hRow x s hs)

end BCCK.ColoredPicardRealRecurrence

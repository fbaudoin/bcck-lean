module
public import BCCK.GasketUniformCutoff
public import BCCK.GasketHeatLocalLower

/-! # A uniform positive-time diagonal lower bound for the original gasket -/

@[expose] public section
open MeasureTheory Set Function Filter
open scoped NNReal ENNReal Topology BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketHeatUnitDiagonal
open GasketDilationSpace GasketNormalizedMeasure GasketRegularDirichletForm
open GasketHeatEvaluation GasketHeatKernel GasketHeatLocalLower
open GasketDimensions GasketLocalResistance

local notation "μ" => normalized
local notation "D" => GasketEnergyHilbert.Domain
local notation "j" => GasketEnergyHilbert.inclusion
local notation "E" => ClosedFormAssociation.energy j
local notation "B" => GasketBallVolume.ball
local notation "R" => GasketUniformCutoff.radius

/-- The literal compactly supported cutoff gives a uniform bounded-energy, bounded-L² form test. -/
theorem uniform_form_test :
    ∃ M : ℝ, 0 < M ∧ ∀ x : Space, ∃ u : D,
      evaluation x u = 1 ∧ E u u ≤ 147 ∧ ‖j u‖^2 ≤ M := by
  let : IsFiniteMeasureOnCompacts μ := GasketEnergyDensity.finiteOnCompacts
  have hR : 0 < R := GasketUniformCutoff.radius_pos
  obtain ⟨c,C,hc,hC,ha⟩ := GasketBallVolume.ahlfors
  let M := C * R ^ hausdorff
  have hM : 0 < M := mul_pos hC (Real.rpow_pos_of_pos hR _)
  refine ⟨M,hM,fun x ↦ ?_⟩
  obtain ⟨f,hf,hE,hrange,hx,hsupport⟩ := GasketUniformCutoff.exists_unit_cutoff x
  have hmem : MemLp f 2 μ := f.continuous.memLp_of_hasCompactSupport hf
  have henergy : GasketInfiniteEnergy.energy f < ∞ := hE.trans_lt ENNReal.ofReal_lt_top
  let u : D := show D from
    (⟨hmem.toLp f,⟨f,hmem,f.continuous,henergy,rfl⟩⟩ : GasketEnergyLinearDomain.submodule)
  have hv : values u = f := values_of_representative f f.continuous hmem henergy
  refine ⟨u,?_,?_,?_⟩
  · change values u x = 1
    rwa [hv]
  · rw [GasketRegularDirichletForm.diagonal,hv]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hE).trans_eq
      (ENNReal.toReal_ofReal (by norm_num))
  · have hae : (j u : Space → ℝ) =ᵐ[μ] f := by
      filter_upwards [evaluation_ae u] with y hy
      exact hy.trans (congrFun hv y)
    have hdom : (fun y ↦ j u y * j u y) ≤ᵐ[μ]
        (B x R).indicator (fun _ : Space ↦ (1:ℝ)) := by
      filter_upwards [hae] with y hy
      change j u y = f y at hy
      rw [hy]
      by_cases hyR : y ∈ B x R
      · rw [indicator_of_mem hyR]
        simpa only [one_mul] using mul_le_mul (hrange y).2 (hrange y).2 (hrange y).1 zero_le_one
      · rw [indicator_of_notMem hyR]
        have hne : y ∉ support f := fun h ↦ hyR (hsupport h)
        rw [notMem_support.mp hne,mul_zero]
    have hI := integral_mono_ae (PAM.L2Pairing.integrable_mul (j u) (j u))
      ((integrable_indicator_iff (ball_measurable x R)).mpr
        (integrableOn_const (ball_finite x R hR))) hdom
    rw [← PAM.L2Pairing.inner_eq_integral_mul,real_inner_self_eq_norm_sq] at hI
    change ‖j u‖^2 ≤ ∫ y, (B x R).indicator (1 : Space → ℝ) y ∂μ at hI
    rw [integral_indicator_one (ball_measurable x R)] at hI
    exact hI.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top ((ha x R hR).2)).trans_eq
      (ENNReal.toReal_ofReal hM.le))

private theorem exists_small_radius :
    ∃ r : ℝ, 0 < r ∧ 2 * coefficient r * Real.sqrt 147 ≤ 1/4 := by
  have hp : 0 < resistanceExponent/2 := half_pos resistanceExponent_pos
  have hC : ContinuousAt (fun s : ℝ ↦ 2 * coefficient s * Real.sqrt 147) 0 := by
    unfold coefficient
    exact ((continuousAt_const.mul
      (continuousAt_const.mul (Real.continuousAt_rpow_const 0 _ (.inr hp.le)))).mul
        continuousAt_const)
  have hz : 2 * coefficient 0 * Real.sqrt 147 = 0 := by
    rw [coefficient,Real.zero_rpow hp.ne',mul_zero,mul_zero,zero_mul]
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp hC (1/4) (by norm_num)
  let r := δ/2
  have hr : 0 < r := half_pos hδ
  refine ⟨r,hr,?_⟩
  have hδr : dist r 0 < δ := by rw [Real.dist_eq,sub_zero,abs_of_pos hr]; dsimp [r]; linarith
  have ht := h hδr
  rw [hz,Real.dist_eq,sub_zero,
    abs_of_nonneg (by positivity [coefficient_nonneg r hr.le])] at ht
  exact ht.le

variable (S : Semigroup)

/-- Every diagonal is uniformly bounded below throughout one fixed positive time interval. -/
theorem diagonal_small_time :
    ∃ T c : ℝ, 0 < T ∧ 0 < c ∧ ∀ t : ℝ, 0 < t → t ≤ T → ∀ x : Space,
      c ≤ kernel S t x x := by
  obtain ⟨M,hM,hU⟩ := uniform_form_test
  obtain ⟨r,hr,hrb⟩ := exists_small_radius
  obtain ⟨a,b,ha,hb,hvol⟩ := GasketBallVolume.ahlfors
  let V := a*r^hausdorff
  have hV : 0 < V := mul_pos ha (Real.rpow_pos_of_pos hr _)
  let T := V/(32*147)
  have hT : 0 < T := div_pos hV (by norm_num)
  refine ⟨T,1/(4*M),hT,by positivity,fun t ht hTt x ↦ ?_⟩
  obtain ⟨u,hux,huE,huM⟩ := hU x
  let s : ℝ≥0 := ⟨t/2,(half_pos ht).le⟩
  have hs : 0 < s := half_pos ht
  have hst : 2 * (s:ℝ) = t := by change 2*(t/2)=t; ring
  have hvolr : V ≤ (μ).real (B x r) := by
    have h := ENNReal.toReal_mono (ball_finite x r hr) (hvol x r hr).1
    change (ENNReal.ofReal V).toReal ≤ (μ).real (B x r) at h
    rwa [ENNReal.toReal_ofReal hV.le] at h
  have hJ : 0 ≤ E u u := nonnegative u
  have hroot : 0 < Real.sqrt ((μ).real (B x r)) :=
    Real.sqrt_pos.mpr (hV.trans_le hvolr)
  have hsmall : Real.sqrt (2*(s:ℝ)) / Real.sqrt ((μ).real (B x r)) *
      Real.sqrt (E u u) ≤ 1/4 := by
    have hc : t * (E u u) ≤ ((μ).real (B x r)) / 16 := by
      calc
        _ ≤ T * 147 := mul_le_mul hTt huE hJ hT.le
        _ ≤ _ := by
          have he : T*147 = V/32 := by unfold T; ring
          rw [he]
          linarith
    rw [hst, div_mul_eq_mul_div₀,div_le_iff₀ hroot]
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt ht.le,Real.sq_sqrt hJ,
      Real.sq_sqrt (hV.trans_le hvolr).le]
    linarith
  have hRterm : 2*coefficient r*Real.sqrt (E u u) ≤ 1/4 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt huE)
      (mul_nonneg (by norm_num) (coefficient_nonneg r hr.le))).trans hrb
  have htest :
      (Real.sqrt (2*(s:ℝ)) / Real.sqrt ((μ).real (B x r)) + 2*coefficient r) *
        Real.sqrt (E u u) ≤ 1/2 := by rw [add_mul]; linarith
  have hl := diagonal_from_test S s hs x u r hr hux htest
  rw [hst] at hl
  have hp := nonnegative_kernel S t ht x x
  rw [div_le_iff₀ (by positivity : 0 < 4*M)]
  nlinarith [hl.trans (mul_le_mul_of_nonneg_left huM hp)]

end BCCK.GasketHeatUnitDiagonal

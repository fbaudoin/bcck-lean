module
public import BCCK.ColoredChaosHigherMoments
public import PAM.MomentUpperRate
public import PAM.LpMomentComparison
/-! # Original colored heat-chaos absolute moments and critical logarithmic upper rate

The genuine original Lq bound gives integrable absolute moments and uniform
bounds on bounded positive-time intervals. The literal ENNReal logarithm and
EReal limsup retain zero moments; strict damping rates approach the exact
colored Gamma threshold. These are heat-chaos statements, not an unproved
colored mild-solution identification. The auxiliary moment is zero at time
zero solely to define a rate function on nonnegative time.
-/

@[expose] public section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredChaosMomentRate
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2*γ < r) (hC : 0 ≤ C) (hD : 0 < 1+2*γ-r)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (β : ℝ)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
local notation "Hγ" => RieszSobolev.Sobolev μ γ p k.measurable
variable (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p k.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ
    (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p k.measurable)))
local notation "V" => ColoredSourceChaosSum.value μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis
local notation "crit" => ColoredChaosHigherMoments.critical γ r C β
local notation "R" => ColoredChaosHigherMoments.ratio γ r C β
local notation "A" => (fun q ρ : ℝ ↦ lpNorm u₀ ∞ μ * ∑' n : ℕ, (Real.sqrt (R q ρ))^n)

/-- The ORIGINAL positive-time absolute moment; zero at 0 is only an auxiliary rate extension. -/
def moment (q : ℝ) (T : ℝ≥0) (x : X) : ℝ :=
  if hT : 0 < (T : ℝ) then ∫ ω, |V T hT x ω|^q ∂P else 0
local notation "M" => moment μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis

/-- Actual absolute-moment integrability precedes its exact exponential bound. -/
theorem moment_le_exp (q : ℝ) (hq : 2 ≤ q) (ρ : ℝ) (hρ : crit q < ρ)
    (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X) :
    Integrable (fun ω ↦ |V T hT x ω|^q) P ∧
      M q T x ≤ (A q ρ)^q * Real.exp ((q*ρ/2)*(T : ℝ)) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hρ0 := (ColoredChaosHigherMoments.critical_nonneg γ r C β q hq hγ hγr hC hD).trans_lt hρ
  have hratio := (ColoredChaosHigherMoments.ratio_lt_one_iff γ r C β q ρ hq hρ0
    hγ hγr hC hD).mpr hρ
  obtain ⟨hm,hbound⟩ := ColoredChaosHigherMoments.lpNorm_value_le μ p k r C hu γ hγ hγr
    hC hD u₀ h₀ hb β D basis q hq ρ hρ0 hratio T hT x
  refine ⟨PAM.LpMomentComparison.integrable_abs_rpow (by linarith) hm,?_⟩
  rw [moment,dite_eq_left hT,PAM.LpMomentComparison.integral_abs_rpow_eq (by linarith) hm]
  have hA : 0 ≤ A q ρ := mul_nonneg lpNorm_nonneg
    (tsum_nonneg (fun _ ↦ pow_nonneg (Real.sqrt_nonneg _) _))
  calc
    _ ≤ (A q ρ * Real.exp (ρ*T/2))^q := by
      apply Real.rpow_le_rpow lpNorm_nonneg _ (by linarith)
      simpa only [mul_right_comm,ColoredChaosHigherMoments.ratio] using hbound
    _ = _ := by
      rw [Real.mul_rpow hA (Real.exp_pos _).le,← Real.exp_mul]
      congr 2
      ring

/-- One finite constant bounds EVERY positive time up to T and every spatial point. -/
theorem finite_time_moments (q : ℝ) (hq : 2 ≤ q) (T : ℝ≥0) :
    ∃ B : ℝ, ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ x : X, M q t x ≤ B := by
  let ρ := crit q + 1
  have hρ : crit q < ρ := by dsimp [ρ]; linarith
  have hρ0 := (ColoredChaosHigherMoments.critical_nonneg γ r C β q hq hγ hγr hC hD).trans_lt hρ
  refine ⟨(A q ρ)^q * Real.exp ((q*ρ/2)*(T : ℝ)),?_⟩
  intro t ht htT x
  apply (moment_le_exp μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis q hq ρ hρ t
    (NNReal.coe_pos.mpr ht) x).2.trans
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg ?_ _)
  · exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr htT) (by positivity)
  · exact mul_nonneg lpNorm_nonneg (tsum_nonneg (fun _ ↦ pow_nonneg (Real.sqrt_nonneg _) _))

/-- Every strict colored damping rate bounds the literal extended logarithmic limsup. -/
theorem upperRate_le_damping (q : ℝ) (hq : 2 ≤ q) (ρ : ℝ) (hρ : crit q < ρ) (x : X) :
    PAM.MomentUpperRate.upperRate (fun T ↦ ENNReal.ofReal (M q T x)) ≤
      ((q*ρ/2 : ℝ) : EReal) := by
  have hA : 0 ≤ A q ρ := mul_nonneg lpNorm_nonneg
    (tsum_nonneg (fun _ ↦ pow_nonneg (Real.sqrt_nonneg _) _))
  apply PAM.MomentUpperRate.le_of_exp_bound _ ((A q ρ)^q) _ (Real.rpow_nonneg hA _)
  intro T
  apply ENNReal.ofReal_le_ofReal
  by_cases hT : 0 < (T : ℝ)
  · exact (moment_le_exp μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis q hq ρ hρ T hT x).2
  · rw [moment,dite_eq_right hT]
    exact mul_nonneg (Real.rpow_nonneg hA _) (Real.exp_pos _).le

/-- The ORIGINAL colored heat-chaos upper rate is at most q/2 times its exact critical rate. -/
theorem upperRate_le_critical (q : ℝ) (hq : 2 ≤ q) (x : X) :
    PAM.MomentUpperRate.upperRate (fun T ↦ ENNReal.ofReal (M q T x)) ≤
      ((q*crit q/2 : ℝ) : EReal) := by
  let a := crit q
  let ρ : ℕ → ℝ := fun n ↦ a + 1 / ((n : ℝ) + 1)
  have hpos (n : ℕ) : a < ρ n := lt_add_of_pos_right a (by positivity)
  have ht : Tendsto ρ atTop (𝓝 a) := by
    simpa only [ρ,add_zero] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ht' : Tendsto (fun n ↦ ((q*ρ n/2 : ℝ) : EReal)) atTop (𝓝 ((q*a/2 : ℝ) : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp ((ht.const_mul q).div_const 2)
  exact ge_of_tendsto ht' (Eventually.of_forall (fun n ↦
    upperRate_le_damping μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis q hq (ρ n) (hpos n) x))
end BCCK.ColoredChaosMomentRate

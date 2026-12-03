module
public import BCCK.WhiteChaosHigherMoments
public import PAM.MomentUpperRate
public import PAM.LpMomentComparison

/-! # White real-order finite-time moments and logarithmic upper rates

The exact geometric norm estimate bounds the original absolute moments over
every bounded positive-time interval. The extended logarithm handles zero
moments and the limit over strict damping rates gives the sharp rate threshold.
-/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace BCCK.WhiteChaosMomentRate
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧ (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x, p t x x ≤ C * t ^ (-r))
  (hr : r < 1) (hC : 0 ≤ C) (β : ℝ)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))



variable (u : WhiteMildCompetitor.Solution μ p hp D basis u₀ β)
local notation "crit" => (fun q : ℝ ↦
  (WhiteChaosHigherMoments.whiteConstant r C * (q-1) * β^2) ^ (1-r)⁻¹)
local notation "R" => (fun q ρ : ℝ ↦ (q-1) * (β^2 * WhiteHeatChainEnergy.lagConstant r C ρ))
local notation "A" => (fun q ρ : ℝ ↦ lpNorm u₀ ∞ μ * (∑' n : ℕ, (Real.sqrt (R q ρ))^n))
local notation "moment" => (fun (q : ℝ) (T : ℝ≥0) (x : X) ↦ ∫ ω, |u.value ((T,x),ω)| ^ q ∂P)

theorem critical_nonneg (q : ℝ) (hq : 2 ≤ q) (hr : r < 1) (hC : 0 ≤ C) :
    0 ≤ crit q := by
  apply Real.rpow_nonneg
  unfold WhiteChaosHigherMoments.whiteConstant
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (by norm_num) _))
    (Real.Gamma_pos_of_pos (by linarith)).le) (by linarith)) (sq_nonneg _)

include hn hmass hsym hCK hu hr hC h₀ hb in
theorem moment_le_exp (q : ℝ) (hq : 2 ≤ q) (ρ : ℝ) (hρ : crit q < ρ)
    (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X) :
    Integrable (fun ω ↦ |u.value ((T,x),ω)| ^ q) P ∧
      moment q T x ≤ (A q ρ)^q * Real.exp ((q*ρ/2)*(T : ℝ)) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hρ0 := (critical_nonneg r C β q hq hr hC).trans_lt hρ
  have hratio := (WhiteChaosHigherMoments.ratio_lt_one_iff r C β q hq ρ hρ0 hr hC).mpr hρ
  obtain ⟨hm, hbnd⟩ := WhiteChaosHigherMoments.solution_lpNorm_le μ p hp hn hmass hsym hCK r C hu hr hC
    β u₀ h₀ hb D basis u q hq ρ hρ0 hratio T hT x
  refine ⟨PAM.LpMomentComparison.integrable_abs_rpow (by linarith) hm, ?_⟩
  change (∫ ω, |u.value ((T,x),ω)| ^ q ∂P) ≤ _
  rw [PAM.LpMomentComparison.integral_abs_rpow_eq (by linarith) hm]
  have hA : 0 ≤ A q ρ := mul_nonneg lpNorm_nonneg
    (tsum_nonneg (fun _ ↦ pow_nonneg (Real.sqrt_nonneg _) _))
  calc
    _ ≤ (A q ρ * Real.exp (ρ*T/2))^q := by
      apply Real.rpow_le_rpow lpNorm_nonneg _ (by linarith)
      simpa only [mul_right_comm] using hbnd
    _ = _ := by
      rw [Real.mul_rpow hA (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2
      ring


include hn hmass hsym hCK hu hr hC h₀ hb in
/-- A finite uniform bound applies on every positive bounded time interval. -/
theorem finite_time_moments (q : ℝ) (hq : 2 ≤ q) (T : ℝ≥0) :
    ∃ B : ℝ, ∀ t : ℝ≥0, 0 < t → t ≤ T → ∀ x : X, moment q t x ≤ B := by
  let ρ := crit q + 1
  have hρ : crit q < ρ := by dsimp [ρ]; linarith
  have hρ0 := (critical_nonneg r C β q hq hr hC).trans_lt hρ
  refine ⟨(A q ρ)^q * Real.exp ((q*ρ/2)*(T : ℝ)), ?_⟩
  intro t ht htT x
  apply (moment_le_exp μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb
    D basis u q hq ρ hρ t (NNReal.coe_pos.mpr ht) x).2.trans
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg ?_ _)
  · exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr htT) (by positivity)
  · exact mul_nonneg lpNorm_nonneg (tsum_nonneg (fun _ ↦ pow_nonneg (Real.sqrt_nonneg _) _))

include hn hmass hsym hCK hu hr hC h₀ hb in
/-- Every strict damping rate bounds the literal extended logarithmic upper rate. -/
theorem upperRate_le_damping (q : ℝ) (hq : 2 ≤ q) (ρ : ℝ) (hρ : crit q < ρ) (x : X) :
    PAM.MomentUpperRate.upperRate (fun T ↦ ENNReal.ofReal (moment q T x)) ≤
      ((q*ρ/2 : ℝ) : EReal) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hA : 0 ≤ A q ρ := mul_nonneg lpNorm_nonneg
    (tsum_nonneg (fun _ ↦ pow_nonneg (Real.sqrt_nonneg _) _))
  have hqA : 0 ≤ (A q ρ)^q := Real.rpow_nonneg hA _
  have hx : 0 ≤ |u₀ x| ^ q := Real.rpow_nonneg (abs_nonneg _) _
  apply PAM.MomentUpperRate.le_of_exp_bound _ ((A q ρ)^q + |u₀ x|^q) _ (add_nonneg hqA hx)
  intro T
  apply ENNReal.ofReal_le_ofReal
  by_cases hT : 0 < T
  · exact (moment_le_exp μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb
      D basis u q hq ρ hρ T (NNReal.coe_pos.mpr hT) x).2.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hx) (Real.exp_pos _).le)
  · have ht : T = 0 := le_antisymm (le_of_not_gt hT) bot_le
    subst T
    have he := WhiteMildCompetitor.initial_ae μ p hp D basis u₀ β u x
    have hm : moment q 0 x = |u₀ x|^q := by
      calc
        _ = ∫ _ : Ω, |u₀ x|^q ∂P :=
          integral_congr_ae (he.mono (fun _ h ↦ congrArg (fun z : ℝ ↦ |z|^q) h))
        _ = _ := by simp
    rw [hm]
    simpa only [NNReal.coe_zero, mul_zero, Real.exp_zero, mul_one] using le_add_of_nonneg_left hqA

include hn hmass hsym hCK hu hr hC h₀ hb in
/-- The true logarithmic limsup is bounded by half the order times the white critical rate. -/
theorem upperRate_le_critical (q : ℝ) (hq : 2 ≤ q) (x : X) :
    PAM.MomentUpperRate.upperRate (fun T ↦ ENNReal.ofReal (moment q T x)) ≤
      ((q*crit q/2 : ℝ) : EReal) := by
  let a := crit q
  let ρ : ℕ → ℝ := fun n ↦ a + 1 / ((n : ℝ) + 1)
  have hpos (n : ℕ) : a < ρ n := lt_add_of_pos_right a (by positivity)
  have ht : Tendsto ρ atTop (𝓝 a) := by
    simpa only [ρ, add_zero] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ht' : Tendsto (fun n ↦ ((q*ρ n/2 : ℝ) : EReal)) atTop (𝓝 ((q*a/2 : ℝ) : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp ((ht.const_mul q).div_const 2)
  exact ge_of_tendsto ht' (Eventually.of_forall (fun n ↦
    upperRate_le_damping μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis u
      q hq (ρ n) (hpos n) x))

end BCCK.WhiteChaosMomentRate

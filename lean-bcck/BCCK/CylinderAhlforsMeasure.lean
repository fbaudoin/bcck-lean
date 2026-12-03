module
public import BCCK.CylinderCovering

/-! # An Ahlfors measure on the ambient anisotropic time–space metric -/

@[expose] public section
open MeasureTheory Set Metric
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 700000

namespace BCCK.CylinderAhlforsMeasure

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [SigmaFinite μ]
  (θt θx : ℝ) (ht : 0 < θt) (ht1 : θt ≤ 1) (hx : 0 < θx) (hx1 : θx ≤ 1)

local notation "M" => AnisotropicCylinderMetric.Space X θt θx ht ht1 hx hx1
local notation "κ" => AnisotropicCylinderMetric.original X θt θx ht ht1 hx hx1

local instance measurableAmbient : MeasurableSpace M := borel M
local instance borelAmbient : BorelSpace M := ⟨rfl⟩

/-- This ambient measure is the original Lebesgue by space product in the exact metric. -/
def ambient : Measure M := (volume.prod μ).map (κ).symm

variable (d c C : ℝ) (hd : 0 < d) (hc : 0 < c) (hC : 0 < C)
  (hl : ∀ x : X, ∀ r > 0, ENNReal.ofReal (c*r^d) ≤ μ (ball x r))
  (hu : ∀ x : X, ∀ r > 0, μ (ball x r) ≤ ENNReal.ofReal (C*r^d))

private theorem power_cancel {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) :
    (a^(1/θ))^θ = a := by
  rw [← Real.rpow_mul ha.le, one_div, inv_mul_cancel₀ hθ.ne', Real.rpow_one]

omit [MeasurableSpace X] [BorelSpace X] in
private theorem dist_original (x y : M) :
    dist x y = dist (κ x).1 (κ y).1^θt + dist (κ x).2 (κ y).2^θx := by
  simpa only [Homeomorph.symm_apply_apply, Real.dist_eq] using
    AnisotropicCylinderMetric.dist_eq X θt θx ht ht1 hx hx1 (κ x) (κ y)

include hd hc hC hl hu in
/-- The exponent in both Ahlfors inequalities is the exact source covering exponent. -/
theorem bounds :
    let D := 1/θt+d/θx
    let a := 2*c*(1/2:ℝ)^D
    let b := 2*C
    0 < a ∧ 0 < b ∧ 0 < D ∧
      (∀ x : M, ∀ r > 0, ENNReal.ofReal (a*r^D) ≤ (ambient μ θt θx ht ht1 hx hx1) (ball x r)) ∧
      (∀ x : M, ∀ r > 0, (ambient μ θt θx ht ht1 hx hx1) (ball x r) ≤ ENNReal.ofReal (b*r^D)) := by
  let D := 1/θt+d/θx
  let a := 2*c*(1/2:ℝ)^D
  let b := 2*C
  have hD : 0 < D := add_pos (div_pos one_pos ht) (div_pos hd hx)
  have ha : 0 < a := by dsimp only [a]; positivity
  have hb : 0 < b := by dsimp only [b]; positivity
  have hmeasure (x : M) (r : ℝ) :
      (ambient μ θt θx ht ht1 hx hx1) (ball x r) = (volume.prod μ) ((κ).symm ⁻¹' ball x r) :=
    Measure.map_apply (κ).symm.continuous.measurable measurableSet_ball
  have lower_include (x : M) (r : ℝ) (hr : 0 < r) :
      ball (κ x).1 ((r/2)^(1/θt)) ×ˢ ball (κ x).2 ((r/2)^(1/θx)) ⊆ (κ).symm ⁻¹' ball x r := by
    intro y hy
    have hhalf : 0 < r/2 := by positivity
    have h₁ : dist y.1 (κ x).1 ^ θt < r/2 := by
      rw [← power_cancel hhalf ht]
      exact Real.rpow_lt_rpow dist_nonneg hy.1 ht
    have h₂ : dist y.2 (κ x).2 ^ θx < r/2 := by
      rw [← power_cancel hhalf hx]
      exact Real.rpow_lt_rpow dist_nonneg hy.2 hx
    change dist ((κ).symm y) x < r
    rw [dist_original θt θx ht ht1 hx hx1, Homeomorph.apply_symm_apply]
    linarith
  have upper_include (x : M) (r : ℝ) (hr : 0 < r) :
      (κ).symm ⁻¹' ball x r ⊆ ball (κ x).1 (r^(1/θt)) ×ˢ ball (κ x).2 (r^(1/θx)) := by
    intro y hy
    change dist ((κ).symm y) x < r at hy
    rw [dist_original θt θx ht ht1 hx hx1, Homeomorph.apply_symm_apply] at hy
    have h₁ : dist y.1 (κ x).1 ^ θt < r :=
      lt_of_le_of_lt (le_add_of_nonneg_right (Real.rpow_nonneg dist_nonneg _)) hy
    have h₂ : dist y.2 (κ x).2 ^ θx < r :=
      lt_of_le_of_lt (le_add_of_nonneg_left (Real.rpow_nonneg dist_nonneg _)) hy
    refine ⟨?_,?_⟩
    · exact (Real.rpow_lt_rpow_iff dist_nonneg (Real.rpow_nonneg hr.le _) ht).mp
        (by rwa [power_cancel hr ht])
    · exact (Real.rpow_lt_rpow_iff dist_nonneg (Real.rpow_nonneg hr.le _) hx).mp
        (by rwa [power_cancel hr hx])
  have rectangle (x : M) (s : ℝ) :
      (volume.prod μ) (ball (κ x).1 (s^(1/θt)) ×ˢ ball (κ x).2 (s^(1/θx))) =
        ENNReal.ofReal (2*s^(1/θt)) * μ (ball (κ x).2 (s^(1/θx))) := by
    rw [Measure.prod_prod, Real.volume_ball]
  have combine (e : ℝ) (s : ℝ) (hs : 0 < s) :
      ENNReal.ofReal (2*s^(1/θt))*ENNReal.ofReal (e*(s^(1/θx))^d) =
        ENNReal.ofReal (2*e*s^D) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_mul hs.le]
    have hex : 1/θx*d = d/θx := by ring
    rw [hex]
    congr 1
    calc
      2*s^(1/θt)*(e*s^(d/θx)) = 2*e*(s^(1/θt)*s^(d/θx)) := by ring
      _ = _ := by rw [← Real.rpow_add hs]
  refine ⟨ha,hb,hD,?_,?_⟩
  · intro x r hr
    have hhalf : 0 < r/2 := by positivity
    rw [hmeasure x r]
    refine le_trans ?_ (measure_mono (lower_include x r hr))
    rw [rectangle x _]
    have factor : 2*c*(r/2)^D = a*r^D := by
      dsimp only [a]
      rw [show r/2 = (1/2)*r by ring, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) hr.le]
      ring
    rw [← factor, ← combine c _ hhalf]
    exact mul_le_mul' le_rfl (hl (κ x).2 _ (Real.rpow_pos_of_pos hhalf _))
  · intro x r hr
    rw [hmeasure x r]
    refine (measure_mono (upper_include x r hr)).trans ?_
    rw [rectangle x r]
    change _ ≤ ENNReal.ofReal (2*C*r^D)
    rw [← combine C r hr]
    exact mul_le_mul' le_rfl (hu (κ x).2 _ (Real.rpow_pos_of_pos hr _))

end BCCK.CylinderAhlforsMeasure

module
public import BCCK.GasketTransition
public import BCCK.GasketHeatPointwiseUpper

/-! # Transition moments from the source sub-Gaussian heat-kernel upper bound -/

@[expose] public section
open MeasureTheory Set
open scoped NNReal ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketTransitionMoments
open GasketDilationSpace GasketDimensions GasketIntrinsicMetric GasketNormalizedMeasure
open GasketHeatPointwiseUpper GasketTransition GasketHeatEvaluation

local notation "μ" => normalized
local notation "d" => distance

/-- Strict positive exponent dominates a power factor in the annular sum. -/
private theorem summable_annular (h c : ℝ) (hc : 0 < c) :
    Summable (fun n : ℕ ↦ ((n:ℝ)+1)^h * Real.exp (-c*(n:ℝ))) := by
  obtain ⟨k,hk⟩ := exists_nat_ge h
  have hs := ((summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul k hc)).mul_left
    (Real.exp c)
  apply hs.of_nonneg_of_le (fun _ ↦ by positivity)
  intro n
  have hp := Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_left (Nat.cast_nonneg n) : (1:ℝ) ≤ (n:ℝ)+1) hk
  rw [Real.rpow_natCast] at hp
  push_cast
  have he : Real.exp c * (((n:ℝ)+1)^k * Real.exp (-c*((n:ℝ)+1))) =
      ((n:ℝ)+1)^k * Real.exp (-c*(n:ℝ)) := by
    rw [mul_left_comm,← Real.exp_add]
    congr 2
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le

private theorem travel_at_radius (t : ℝ) (ht : 0 < t) (x y : Space) :
    travelExponent t x y = (d x y/t^(1/walk))^(walk/(walk-1)) := by
  let R := t^(1/walk)
  have hR : 0 < R := Real.rpow_pos_of_pos ht _
  have hRt : R^walk = t := by
    unfold R
    rw [← Real.rpow_mul ht.le,one_div_mul_cancel positive_walk.ne',Real.rpow_one]
  have hD : 0 ≤ d x y := ENNReal.toReal_nonneg
  change ((d x y)^walk/t)^(1/(walk-1)) = (d x y/R)^(walk/(walk-1))
  rw [← hRt,← Real.div_rpow hD hR.le,← Real.rpow_mul (div_nonneg hD hR.le)]
  change (d x y/R)^(walk*(1/(walk-1))) = (d x y/R)^(walk/(walk-1))
  rw [mul_one_div]

private theorem time_factor (t p : ℝ) (ht : 0 < t) :
    t^(-hausdorff/walk)*((t^(1/walk))^p*(t^(1/walk))^hausdorff) = t^(p/walk) := by
  rw [← Real.rpow_mul ht.le,← Real.rpow_mul ht.le,← Real.rpow_add ht,← Real.rpow_add ht]
  congr 1
  ring

/-- The sub-Gaussian upper bound yields positive-power moment bounds in the original ambient metric,
uniformly in the starting point and at every positive time. -/
theorem row_moment_of_subgaussian
    (A c : ℝ) (hA : 0 < A) (hc : 0 < c)
    (hUpper : ∀ t > 0, ∀ x y : Space,
      GasketCanonicalHeat.kernel t x y ≤ A*t^(-hausdorff/walk)*Real.exp (-c*travelExponent t x y))
    (p : ℝ) (hp : 0 < p) :
    ∃ C : ℝ≥0, ∀ (t : ℝ≥0), 0 < t → ∀ x : Space,
      (∫⁻ y, edist x y^p ∂transition t x) ≤
        (C : ℝ≥0∞)*(t : ℝ≥0∞)^(p/walk) := by
  obtain ⟨V,W,_,hW,hMass⟩ := GasketBallVolume.ahlfors
  let a (n : ℕ) : ℝ := ((n:ℝ)+1)^(p+hausdorff)*Real.exp (-c*(n:ℝ))
  have ha (n : ℕ) : 0 ≤ a n := by dsimp [a]; positivity
  have hsum : Summable a := summable_annular (p+hausdorff) c hc
  have hsum_nonneg : 0 ≤ ∑' n, a n := tsum_nonneg ha
  let C : ℝ≥0 := (A*W*(∑' n, a n)).toNNReal
  refine ⟨C,fun t ht x ↦ ?_⟩
  have ht' : 0 < (t:ℝ) := ht
  let R := (t:ℝ)^(1/walk)
  have hR : 0 < R := Real.rpow_pos_of_pos ht' _
  let X (n : ℕ) : Set Space := {y | (n:ℝ)*R ≤ d x y ∧ d x y < ((n:ℝ)+1)*R}
  have hX (n : ℕ) : MeasurableSet (X n) :=
    ((measurableSet_le measurable_const (distance_left_continuous x).measurable).inter
      (measurableSet_lt (distance_left_continuous x).measurable measurable_const))
  have hu : (⋃ n : ℕ, X n) = univ := by
    apply eq_univ_of_forall
    intro y
    let q := d x y / R
    have hq : 0 ≤ q := div_nonneg ENNReal.toReal_nonneg hR.le
    refine Set.mem_iUnion.mpr ⟨⌊q⌋₊,?_⟩
    exact ⟨(le_div_iff₀ hR).mp (Nat.floor_le hq),
      (div_lt_iff₀ hR).mp (Nat.lt_floor_add_one q)⟩
  have hsub (n : ℕ) : X n ⊆ GasketBallVolume.ball x (((n:ℝ)+1)*R) := by
    intro y hy
    change d y x < _
    rw [distance_comm]
    exact hy.2
  let f (y : Space) : ℝ≥0∞ := density t x y * edist x y^p
  have hf : Measurable (fun y : Space ↦ edist x y^p) :=
    (measurable_const.edist measurable_id).pow_const p
  rw [transition_pos t ht x,lintegral_withDensity_eq_lintegral_mul _ (density_row t x) hf]
  have hloc (n : ℕ) : (∫⁻ y in X n, f y ∂μ) ≤ ENNReal.ofReal (A*W*(t:ℝ)^(p/walk)*a n) := by
    let r := ((n:ℝ)+1)*R
    have hr : 0 < r := by dsimp [r]; positivity
    let K := A*(t:ℝ)^(-hausdorff/walk)*Real.exp (-c*(n:ℝ))
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hq (y : Space) (hy : y ∈ X n) : (n:ℝ) ≤ travelExponent t x y := by
      have hy₀ : 0 ≤ d x y/R := div_nonneg ENNReal.toReal_nonneg hR.le
      have hy₁ : (n:ℝ) ≤ d x y/R := (le_div_iff₀ hR).mpr hy.1
      rw [travel_at_radius _ ht']
      change (n:ℝ) ≤ (d x y/R)^(walk/(walk-1))
      by_cases hN : n = 0
      · rw [hN,Nat.cast_zero]
        exact Real.rpow_nonneg hy₀ _
      · have hwalk : 0 < walk-1 :=
          sub_pos.mpr ((by norm_num : (1:ℝ)<2).trans_le two_le_walk)
        have hq₀ : 1 ≤ walk/(walk-1) := (le_div_iff₀ hwalk).mpr (by linarith)
        have hq₁ : 1 ≤ d x y/R := (show (1:ℝ) ≤ (n:ℝ) by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN).trans hy₁
        exact hy₁.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hq₁ hq₀)
    have hpoint (y : Space) (hy : y ∈ X n) : f y ≤ ENNReal.ofReal (K*r^p) := by
      have hd : density t x y ≤ ENNReal.ofReal K := by
        apply ENNReal.ofReal_le_ofReal
        apply (hUpper _ ht' x y).trans
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left (hq y hy) (neg_nonpos.mpr hc.le))) (by positivity)
      have he : edist x y^p ≤ ENNReal.ofReal (r^p) := by
        rw [edist_dist,← ENNReal.ofReal_rpow_of_nonneg hr.le hp.le]
        exact ENNReal.rpow_le_rpow
          (ENNReal.ofReal_le_ofReal ((euclidean_le x y).trans hy.2.le)) hp.le
      rw [ENNReal.ofReal_mul hK]
      exact mul_le_mul' hd he
    calc
      _ ≤ ∫⁻ _ in X n, ENNReal.ofReal (K*r^p) ∂μ :=
        setLIntegral_mono' (hX n) hpoint
      _ = ENNReal.ofReal (K*r^p) * μ (X n) := by rw [lintegral_const,Measure.restrict_apply_univ]
      _ ≤ ENNReal.ofReal (K*r^p)*ENNReal.ofReal (W*r^hausdorff) :=
        mul_le_mul' le_rfl ((measure_mono (hsub n)).trans (hMass x r hr).2)
      _ = _ := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hK (Real.rpow_nonneg hr.le _))]
        congr 1
        unfold K r a
        rw [Real.mul_rpow (by positivity : 0 ≤ (n:ℝ)+1) hR.le,
          Real.mul_rpow (by positivity : 0 ≤ (n:ℝ)+1) hR.le]
        have hpow : ((n:ℝ)+1)^p*((n:ℝ)+1)^hausdorff = ((n:ℝ)+1)^(p+hausdorff) :=
          (Real.rpow_add (by positivity : 0 < (n:ℝ)+1) _ _).symm
        calc
          _ = A*W*((t:ℝ)^(-hausdorff/walk)*(R^p*R^hausdorff))*
              (((n:ℝ)+1)^p*((n:ℝ)+1)^hausdorff*Real.exp (-c*(n:ℝ))) := by ring
          _ = _ := by rw [time_factor (t:ℝ) p ht',hpow]
  change (∫⁻ y, f y ∂μ) ≤ _
  calc
    _ = ∫⁻ y in (⋃ n : ℕ, X n), f y ∂μ := by rw [hu,Measure.restrict_univ]
    _ ≤ ∑' n, ∫⁻ y in X n, f y ∂μ := lintegral_iUnion_le X f
    _ ≤ ∑' n, ENNReal.ofReal (A*W*(t:ℝ)^(p/walk)*a n) := tsum_le_tsum hloc
    _ = _ := by
      simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ A*W*(t:ℝ)^(p/walk))]
      rw [ENNReal.tsum_mul_left,← ENNReal.ofReal_tsum_of_nonneg ha hsum]
      change _ = ENNReal.ofReal (A*W*(∑' n, a n))*(t:ℝ≥0∞)^(p/walk)
      rw [← ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_rpow_of_nonneg t.coe_nonneg
        (div_nonneg hp.le positive_walk.le),← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity [hsum_nonneg])]
      congr 1
      ring

end BCCK.GasketTransitionMoments

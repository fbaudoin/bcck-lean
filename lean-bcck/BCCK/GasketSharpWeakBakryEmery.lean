module
public import BCCK.GasketSharpL2Heat
public import BCCK.SignedHeatRegularity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Sharp weak Bakry–Émery estimate on the actual normalized gasket -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketSharpWeakBakryEmery
open GasketDilationSpace GasketNormalizedMeasure GasketIntrinsicMetric
open GasketLocalResistance GasketDimensions GasketHeatEvaluation

local notation "ρ" => resistanceExponent
local notation "μ" => normalized
local notation "p" => GasketCanonicalHeat.kernel
local notation "P" => HeatSpatialSmoothing.average normalized GasketCanonicalHeat.kernel

/-- The source inequality for every signed essentially bounded observable and the actual intrinsic metric. -/
theorem intrinsic_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ t > 0, ∀ f : Space → ℝ, MemLp f ∞ μ →
      ∀ x y : Space, |P t f x-P t f y| ≤ C*(distance x y)^ρ*t^(-(ρ/walk))*lpNorm f ∞ μ := by
  obtain ⟨C,hC,h⟩ := GasketSharpL2Heat.exists_bound
  refine ⟨C,hC,fun t ht f hf x y ↦ ?_⟩
  obtain ⟨g,hgm,hga,hgb⟩ := SignedHeatRegularity.bounded_representative μ f hf
  rw [← HeatSpatialSmoothing.average_congr μ p t hga x,
    ← HeatSpatialSmoothing.average_congr μ p t hga y]
  let B := lpNorm f ∞ μ
  have hB : 0 ≤ B := lpNorm_nonneg
  let o := GasketInfinitePaths.zero
  let K (n : ℕ) := GasketBallVolume.ball o ((n:ℝ)+1)
  let gₙ (n : ℕ) := (K n).indicator g
  have hKm (n : ℕ) : MeasurableSet (K n) := ball_measurable o ((n:ℝ)+1)
  have hKf (n : ℕ) : μ (K n) ≠ ∞ :=
    ball_finite o ((n:ℝ)+1) (by positivity)
  have hgmN (n : ℕ) : Measurable (gₙ n) := hgm.indicator (hKm n)
  have hgbN (n : ℕ) (z : Space) : |gₙ n z| ≤ B := by
    by_cases hz : z ∈ K n
    · rw [show gₙ n z = g z from indicator_of_mem hz _]
      exact Real.norm_eq_abs _ ▸ hgb z
    · rw [show gₙ n z = 0 from indicator_of_notMem hz _,abs_zero]
      exact hB
  have hLp (n : ℕ) : MemLp (gₙ n) 2 μ := by
    apply (memLp_indicator_iff_restrict (hKm n).nullMeasurableSet).mpr
    let : IsFiniteMeasure ((μ).restrict (K n)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (hKf n).lt_top⟩
    exact MemLp.of_bound hgm.aestronglyMeasurable B (Eventually.of_forall hgb)
  have hconv (z : Space) : Tendsto (fun n ↦ gₙ n z) atTop (𝓝 (g z)) := by
    apply tendsto_const_nhds.congr'
    obtain ⟨N,hN⟩ := exists_nat_gt (distance z o)
    filter_upwards [eventually_ge_atTop N] with n hn
    symm
    apply indicator_of_mem
    change distance z o < (n:ℝ)+1
    have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hlim (a : Space) : Tendsto (fun n ↦ P t (gₙ n) a) atTop (𝓝 (P t g a)) := by
    have hp : Measurable (p t a) :=
      GasketCanonicalHeat.measurable_kernel.comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hi := (GasketCanonicalHeat.integrable_row t ht a).mul_const B
    exact tendsto_integral_filter_of_dominated_convergence (fun z ↦ p t a z*B)
      (Eventually.of_forall fun n ↦ (hp.mul (hgmN n)).aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun z ↦ by
        rw [norm_mul,Real.norm_eq_abs (p t a z),
          abs_of_nonneg (GasketCanonicalHeat.nonnegative_kernel t ht a z),
          Real.norm_eq_abs (gₙ n z)]
        exact mul_le_mul_of_nonneg_left (hgbN n z) (GasketCanonicalHeat.nonnegative_kernel t ht a z))
      hi (Eventually.of_forall fun z ↦ tendsto_const_nhds.mul (hconv z))
  apply le_of_tendsto ((hlim x).sub (hlim y)).abs
  exact Eventually.of_forall fun n ↦ h t ht (gₙ n) (hgmN n) (hLp n) B (hgbN n) x y

/-- The same exponent is available for the established heat-smoothing interface,
whose distance here is the inherited Euclidean metric of the same state space. -/
theorem weakBakryEmery :
    ∃ C : ℝ, 0 < C ∧ HeatSpatialSmoothing.WeakBakryEmery μ p (walk-hausdorff) walk C := by
  obtain ⟨A,hA,h⟩ := intrinsic_bound
  obtain ⟨D,hD,hcmp⟩ := GasketMetricComparison.comparable
  refine ⟨A*D^ρ,mul_pos hA (Real.rpow_pos_of_pos hD _),?_⟩
  rw [← exponent_eq]
  intro t ht f hf x y
  have hb := Real.rpow_le_rpow ENNReal.toReal_nonneg (hcmp x y).2 resistanceExponent_pos.le
  rw [Real.mul_rpow hD.le (dist_nonneg (x := x) (y := y))] at hb
  apply (h t ht f hf x y).trans
  rw [show -ρ/walk = -(ρ/walk) by rw [neg_div]]
  calc
    _ ≤ A*(D^ρ*dist x y^ρ)*t^(-(ρ/walk))*lpNorm f ∞ μ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hA.le)
          (Real.rpow_nonneg ht.le _)) lpNorm_nonneg
    _ = _ := by ring

/-- The original Section 5.2 estimate, instantiated with the exact gasket exponent. -/
theorem exact_exponent :
    (walk-hausdorff) = Real.log (5/3) / Real.log 2 ∧
    ∃ C : ℝ, 0 < C ∧ ∀ t > 0, ∀ f : Space → ℝ, MemLp f ∞ μ →
      ∀ x y : Space, |P t f x-P t f y| ≤
        C*(distance x y)^(walk-hausdorff)*t^(-(walk-hausdorff)/walk)*lpNorm f ∞ μ := by
  refine ⟨exponent_eq.symm.trans rfl,?_⟩
  rw [← exponent_eq,neg_div]
  exact intrinsic_bound

end BCCK.GasketSharpWeakBakryEmery

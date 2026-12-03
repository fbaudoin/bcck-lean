module

public import BCCK.RieszHeatRows
public import BCCK.SourceHeatKernelProperties

/-! # Spatial heat smoothing from the source's explicit bounded-observable wBE condition

The condition below concerns actual heat averages of every original L∞
observable. Applying it to the bounded original half-time column and genuine
CK proves the pointwise kernel estimate. Existence of a structural wBE exponent
from Dirichlet geometry is a separate open obligation.
-/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace BCCK.HeatSpatialSmoothing

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : ℝ → X → X → ℝ)

/-- Actual original kernel averages, also for bounded observables outside spatial L¹ or L². -/
def average (t : ℝ) (f : X → ℝ) (x : X) : ℝ := ∫ y, p t x y * f y ∂μ

/-- The bounded-observable average is independent of its original L∞ representative. -/
theorem average_congr (t : ℝ) {f g : X → ℝ} (hfg : f =ᵐ[μ] g) (x : X) :
    average μ p t f x = average μ p t g x :=
  integral_congr_ae (hfg.mono (fun _ h ↦ congrArg (p t x _ * ·) h))

variable (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)

include hmass in
/-- Original row mass makes each actual bounded-observable kernel integrand integrable. -/
theorem integrable_average (t : ℝ) (ht : 0 < t) (f : X → ℝ) (hf : MemLp f ∞ μ) (x : X) :
    Integrable (fun y ↦ p t x y * f y) μ :=
  (HeatL2Operator.integrable_kernel_row μ (p t) (hmass t ht) x).mul_bdd
    hf.aestronglyMeasurable (ae_le_lpNorm_exponent_top hf)

include hn hmass in
/-- The actual average is a contraction on the original essential bounded-observable norm. -/
theorem norm_average_le (t : ℝ) (ht : 0 < t) (f : X → ℝ) (hf : MemLp f ∞ μ) (x : X) :
    ‖average μ p t f x‖ ≤ lpNorm f ∞ μ := by
  calc
    _ ≤ ∫ y, p t x y * lpNorm f ∞ μ ∂μ := by
      apply norm_integral_le_of_norm_le
        ((HeatL2Operator.integrable_kernel_row μ (p t) (hmass t ht) x).mul_const _)
      filter_upwards [ae_le_lpNorm_exponent_top hf] with y hy
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hn t ht x y)]
      exact mul_le_mul_of_nonneg_left hy (hn t ht x y)
    _ = _ := by rw [integral_mul_const, hmass t ht x, one_mul]

variable [MetricSpace X]

/-- Literal source wBE: all actual bounded-observable heat averages, not a kernel Hölder premise. -/
def WeakBakryEmery (κ dw B : ℝ) : Prop :=
  ∀ t > 0, ∀ f : X → ℝ, MemLp f ∞ μ → ∀ x y,
    |average μ p t f x - average μ p t f y| ≤
      B * dist x y ^ κ * t ^ (-κ / dw) * lpNorm f ∞ μ

/-- The exact structural kernel coefficient obtained by the actual half-time calculation. -/
def coefficient (κ dw r B C : ℝ) : ℝ := B * C * 2 ^ (κ / dw + r)

/-- Positive original structural coefficients give a fixed positive kernel coefficient. -/
theorem coefficient_pos (κ dw r B C : ℝ) (hB : 0 < B) (hC : 0 < C) :
    0 < coefficient κ dw r B C :=
  mul_pos (mul_pos hB hC) (Real.rpow_pos_of_pos two_pos _)

variable (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hC : 0 ≤ C) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))

include hp hn hu hC in
omit [MetricSpace X] in
/-- The actual half-time column is an essentially bounded observable with exact bound. -/
theorem column_bound (a : ℝ) (ha : 0 < a) (z : X) :
    MemLp (fun u ↦ p a u z) ∞ μ ∧ lpNorm (fun u ↦ p a u z) ∞ μ ≤ C * a ^ (-r) := by
  have hm : Measurable (fun u ↦ p a u z) :=
    hp.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  have hb : ∀ᵐ u ∂μ, ‖p a u z‖ ≤ C * a ^ (-r) := Eventually.of_forall fun u ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hn a ha u z)]
    exact hu a ha u z
  have hf := memLp_top_of_bound hm.aestronglyMeasurable _ hb
  refine ⟨hf, ?_⟩
  rw [← toReal_eLpNorm, eLpNorm_exponent_top hf.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound hb)).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hC (Real.rpow_nonneg ha.le _)))

include hp hn hCK hu hC in
/-- Explicit source wBE and the original heat bound derive all-point spatial kernel smoothing. -/
theorem kernel_bound (κ dw B : ℝ) (hB : 0 ≤ B) (hw : WeakBakryEmery μ p κ dw B)
    (t : ℝ) (ht : 0 < t) (x y z : X) :
    |p t x z - p t y z| ≤ coefficient κ dw r B C * dist x y ^ κ * t ^ (-r - κ / dw) := by
  have ha : 0 < t / 2 := half_pos ht
  obtain ⟨hf, hfnorm⟩ := column_bound μ p hn hp r C hC hu (t / 2) ha z
  have he (w : X) : average μ p (t / 2) (fun u ↦ p (t / 2) u z) w = p t w z := by
    simpa only [average, add_halves] using (hCK (t / 2) ha (t / 2) ha w z).2
  have hw' := hw (t / 2) ha _ hf x y
  rw [he x, he y] at hw'
  have htime : (t / 2) ^ (-κ / dw) * (t / 2) ^ (-r) =
      2 ^ (κ / dw + r) * t ^ (-r - κ / dw) := by
    rw [← Real.rpow_add ha, Real.div_rpow ht.le (by norm_num), div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show -(-κ / dw + -r) = κ / dw + r by ring,
      show -κ / dw + -r = -r - κ / dw by ring]
    ring
  calc
    _ ≤ B * dist x y ^ κ * (t / 2) ^ (-κ / dw) * lpNorm (fun u ↦ p (t / 2) u z) ∞ μ := hw'
    _ ≤ B * dist x y ^ κ * (t / 2) ^ (-κ / dw) * (C * (t / 2) ^ (-r)) :=
      mul_le_mul_of_nonneg_left hfnorm (mul_nonneg
        (mul_nonneg hB (Real.rpow_nonneg dist_nonneg _)) (Real.rpow_nonneg ha.le _))
    _ = coefficient κ dw r B C * dist x y ^ κ * t ^ (-r - κ / dw) := by
      calc
        _ = (B * C * dist x y ^ κ) * ((t / 2) ^ (-κ / dw) * (t / 2) ^ (-r)) := by ring
        _ = _ := by rw [htime]; dsimp [coefficient]; ring

end BCCK.HeatSpatialSmoothing

namespace BCCK.SourceHeatSpatialSmoothing

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] (μ : Measure X)
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (dh dw C : ℝ) (hC : 0 < C)
  (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-(dh / dw)))

omit [MetricSpace X] in
/-- These literal kernel averages agree a.e. with the given original L² semigroup operators. -/
theorem average_eq_given_operator (s : SourceHeatKernelProperties.SemigroupData μ p)
    (t : ℝ) (ht : 0 < t) (f : Lp ℝ 2 μ) :
    (fun x ↦ HeatSpatialSmoothing.average μ p t f x) =ᵐ[μ]
      (s.operator t.toNNReal f : X → ℝ) := by
  have he := s.kernel t.toNNReal (Real.toNNReal_pos.mpr ht) f
  simpa only [HeatSpatialSmoothing.average, Real.coe_toNNReal t ht.le] using he.symm

include k hu hC in
/-- Under the main Hölder theorem's explicit wBE hypothesis, the exact source spatial estimate. -/
theorem bound (κ B : ℝ) (hB : 0 < B) (hw : HeatSpatialSmoothing.WeakBakryEmery μ p κ dw B) :
    ∃ A : ℝ, 0 < A ∧ ∀ t > 0, ∀ x y z,
      |p t x z - p t y z| ≤ A * dist x y ^ κ * t ^ (-(κ + dh) / dw) := by
  refine ⟨HeatSpatialSmoothing.coefficient κ dw (dh / dw) B C,
    HeatSpatialSmoothing.coefficient_pos κ dw (dh / dw) B C hB hC, ?_⟩
  intro t ht x y z
  have hb := HeatSpatialSmoothing.kernel_bound μ p k.nonneg k.measurable k.chapman
    (dh / dw) C hC.le hu κ dw B hB.le hw t ht x y z
  rw [show -(dh / dw) - κ / dw = -(κ + dh) / dw by ring] at hb
  exact hb

end BCCK.SourceHeatSpatialSmoothing

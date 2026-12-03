module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-! # Genuine metric dyadic annuli and original measure integrals -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace BCCK.MetricDyadicAnnuli

variable {X : Type*} [MetricSpace X]

/-- The original open-ball annulus, with its inner boundary retained. -/
def annulus (x : X) (R : ℝ) (n : ℕ) : Set X :=
  Metric.ball x ((2 : ℝ) ^ (n + 1) * R) \ Metric.ball x ((2 : ℝ) ^ n * R)

/-- Literal annulus membership is the half-open radial interval. -/
theorem mem_annulus (x y : X) (R : ℝ) (n : ℕ) :
    y ∈ annulus x R n ↔ 2 ^ n * R ≤ dist y x ∧ dist y x < 2 ^ (n + 1) * R := by
  simp only [annulus, Set.mem_sdiff, Metric.mem_ball, not_lt]
  exact and_comm

/-- Different original dyadic annuli are disjoint, including their radial boundaries. -/
theorem disjoint (x : X) (R : ℝ) (hR : 0 ≤ R) :
    Pairwise (fun n m : ℕ ↦ Disjoint (annulus x R n) (annulus x R m)) := by
  have haux : ∀ n m : ℕ, n < m → Disjoint (annulus x R n) (annulus x R m) := by
    intro n m hnm
    apply Set.disjoint_left.mpr
    intro y hyn hym
    have hn := (mem_annulus x y R n).mp hyn
    have hm := (mem_annulus x y R m).mp hym
    have hp := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_iff.mpr hnm)) hR
    exact (not_lt_of_ge (hp.trans hm.1)) hn.2
  intro n m hnm
  rcases lt_or_gt_of_ne hnm with h | h
  · exact haux n m h
  · exact (haux m n h).symm

/-- Every point outside the original radius-R open ball belongs to exactly one annulus. -/
theorem iUnion_annulus (x : X) (R : ℝ) (hR : 0 < R) :
    (⋃ n : ℕ, annulus x R n) = (Metric.ball x R)ᶜ := by
  ext y
  constructor
  · intro hy
    obtain ⟨n, hn⟩ := mem_iUnion.mp hy
    have hd := (mem_annulus x y R n).mp hn
    have hp : R ≤ (2 : ℝ) ^ n * R := le_mul_of_one_le_left hR.le (one_le_pow₀ (by norm_num))
    exact not_lt.mpr (hp.trans hd.1)
  · intro hy
    have hdist : R ≤ dist y x := le_of_not_gt hy
    have hp : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n * R) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const hR
    have hex : ∃ n : ℕ, dist y x < 2 ^ n * R := (hp.eventually_gt_atTop _).exists
    have hzero : Nat.find hex ≠ 0 := by
      intro hz
      have hf := Nat.find_spec hex
      rw [hz, pow_zero, one_mul] at hf
      linarith
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hzero
    apply mem_iUnion.mpr
    refine ⟨n, (mem_annulus x y R n).mpr ⟨?_, ?_⟩⟩
    · exact le_of_not_gt (Nat.find_min hex (by rw [hn]; exact Nat.lt_succ_self n))
    · simpa only [hn] using Nat.find_spec hex

variable [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Original annuli are Borel measurable without any geometric volume premise. -/
theorem measurableSet_annulus (x : X) (R : ℝ) (n : ℕ) : MeasurableSet (annulus x R n) :=
  measurableSet_ball.diff measurableSet_ball

omit [OpensMeasurableSpace X] in
/-- An actual original ball-volume upper bound controls each annulus volume. -/
theorem measure_annulus_le (μ : Measure X) (dh A : ℝ)
    (hv : ∀ x : X, ∀ r > 0, μ (Metric.ball x r) ≤ ENNReal.ofReal (A * r ^ dh))
    (x : X) (R : ℝ) (hR : 0 < R) (n : ℕ) :
    μ (annulus x R n) ≤ ENNReal.ofReal (A * ((2 : ℝ) ^ (n + 1) * R) ^ dh) :=
  (measure_mono sdiff_subset).trans (hv x _ (by positivity))

/-- Countable additivity gives the exact original heat-tail integral decomposition. -/
theorem integral_sum (μ : Measure X) (f : X → ℝ) (hf : Integrable f μ)
    (x : X) (R : ℝ) (hR : 0 < R) :
    ∫ y in (Metric.ball x R)ᶜ, f y ∂μ = ∑' n : ℕ, ∫ y in annulus x R n, f y ∂μ := by
  rw [← iUnion_annulus x R hR]
  exact integral_iUnion (measurableSet_annulus x R) (disjoint x R hR.le) hf.integrableOn

/-- The original integrable function gives actual summability of its annular integrals. -/
theorem summable_integrals (μ : Measure X) (f : X → ℝ) (hf : Integrable f μ)
    (x : X) (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun n : ℕ ↦ ∫ y in annulus x R n, f y ∂μ) :=
  (hasSum_integral_iUnion (measurableSet_annulus x R) (disjoint x R hR) hf.integrableOn).summable


omit [OpensMeasurableSpace X] in
/-- Original ball volume and a literal annular bound control the real annulus integral. -/
theorem integral_le_volume (μ : Measure X) (dh A : ℝ) (hA : 0 ≤ A)
    (hv : ∀ x : X, ∀ r > 0, μ (Metric.ball x r) ≤ ENNReal.ofReal (A * r ^ dh))
    (f : X → ℝ) (M : ℝ) (hM : 0 ≤ M) (x : X) (R : ℝ) (hR : 0 < R) (n : ℕ)
    (hb : ∀ y ∈ annulus x R n, ‖f y‖ ≤ M) :
    ∫ y in annulus x R n, f y ∂μ ≤ M * (A * ((2 : ℝ) ^ (n + 1) * R) ^ dh) := by
  have hv' := measure_annulus_le μ dh A hv x R hR n
  have hfin : μ (annulus x R n) < ⊤ := hv'.trans_lt ENNReal.ofReal_lt_top
  have hreal : μ.real (annulus x R n) ≤ A * ((2 : ℝ) ^ (n + 1) * R) ^ dh := by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hv').trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hA (Real.rpow_nonneg (by positivity) _)))
  have hle : (∫ y in annulus x R n, f y ∂μ) ≤ ‖∫ y in annulus x R n, f y ∂μ‖ := by
    rw [Real.norm_eq_abs]
    exact le_abs_self _
  exact hle.trans ((norm_setIntegral_le_of_norm_le_const hfin hb).trans
    (mul_le_mul_of_nonneg_left hreal hM))

end BCCK.MetricDyadicAnnuli

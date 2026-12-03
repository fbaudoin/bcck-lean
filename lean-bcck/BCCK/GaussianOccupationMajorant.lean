module

public import BCCK.WhiteRegularizedWick
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-! # Exact factorial majorant for the original diffusion occupation series -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace BCCK.GaussianOccupationMajorant

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
  (μ : Measure X) (p : ℝ → X → X → ℝ)
  (k : SourceHeatKernelProperties.Properties μ p)
  (Q : Measure A) [IsProbabilityMeasure Q] (x : X)
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (hlaw : ∀ t : ℝ≥0, 0 < t → ∀ E : Set X, MeasurableSet E →
    Q.real (B t ⁻¹' E) = ∫ y in E, p t x y ∂μ)
  (u V Vabs : X → ℝ) (hu : Measurable u) (hV : Measurable V)
  (hu₀ : MemLp u ∞ μ) (hVa : MemLp Vabs ∞ μ)
  (hdom : ∀ᵐ y ∂μ, ‖V y‖ ≤ ‖Vabs y‖)
  (T : ℝ≥0) (hT : 0 < T) (β : ℝ) (hβ : 0 ≤ β)

local notation "time" => volume.restrict (Ioo (0 : ℝ) (T : ℝ))
local notation "U" => lpNorm u ∞ μ
local notation "M" => lpNorm Vabs ∞ μ

/-- The potential is integrated along the original unsmoothed path. -/
def occupation (a : A) : ℝ := ∫ s, V (B s.toNNReal a) ∂time

/-- The exact kth Taylor term, with the original terminal weight. -/
def term (n : ℕ) (a : A) : ℝ :=
  u (B T a) * (β * occupation B V T a) ^ n / n.factorial

include hB hV in
theorem measurable_occupation : Measurable (occupation B V T) := by
  have hpath : Measurable (fun z : ℝ × A ↦ B z.1.toNNReal z.2) :=
    hB.comp (measurable_fst.real_toNNReal.prodMk measurable_snd)
  have hf : Measurable (Function.uncurry (fun (s : ℝ) (a : A) ↦ V (B s.toNNReal a))) := hV.comp hpath
  exact hf.stronglyMeasurable.integral_prod_left.measurable

include hB hV k hlaw hVa hdom in
/-- The heat transition transfers the essential spatial bound to almost
every actual path and almost every occupation time. -/
theorem ae_path_bound :
    ∀ᵐ a ∂Q, ∀ᵐ s ∂time, ‖V (B s.toNNReal a)‖ ≤ M := by
  have hpath : Measurable (fun z : ℝ × A ↦ B z.1.toNNReal z.2) :=
    hB.comp (measurable_fst.real_toNNReal.prodMk measurable_snd)
  apply (Measure.ae_ae_comm (μ := time) (ν := Q)
    (measurableSet_le (hV.comp hpath).norm measurable_const)).mp
  filter_upwards [ae_restrict_mem (μ := volume)
    (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) T))] with s hs
  have hpos : 0 < s.toNNReal := Real.toNNReal_pos.mpr hs.1
  have hsec : Measurable (B s.toNNReal) := hB.comp (measurable_const.prodMk measurable_id)
  have hspatial : ∀ᵐ y ∂μ, ‖V y‖ ≤ M := by
    filter_upwards [hdom, ae_le_lpNorm_exponent_top hVa] with y h₁ h₂
    exact h₁.trans h₂
  exact ae_of_ae_map hsec.aemeasurable
    ((WhiteRegularizedWick.law_ac μ p k Q B hB s.toNNReal
      (NNReal.coe_pos.mpr hpos) x (hlaw _ hpos)).ae_le hspatial)

include hB hV k hlaw hVa hdom in
theorem ae_norm_occupation :
    ∀ᵐ a ∂Q, ‖occupation B V T a‖ ≤ (T : ℝ) * M := by
  let : IsFiniteMeasure time := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  filter_upwards [ae_path_bound μ p k Q x B hB hlaw V Vabs hV hVa hdom T] with a ha
  have hi := norm_integral_le_of_norm_le_const (μ := time) ha
  have ht : (time).real univ = (T : ℝ) := by
    rw [Measure.real, Measure.restrict_apply_univ, ← Measure.real, Real.volume_real_Ioo,
      sub_zero, max_eq_left T.coe_nonneg]
  rw [ht, mul_comm] at hi
  exact hi

include hB hV k hlaw hu₀ hVa hdom hT hβ in
/-- The majorant retains the original (L^\infty) norms and exact factorial. -/
theorem ae_term_bound (n : ℕ) :
    ∀ᵐ a ∂Q, ‖term B u V T β n a‖ ≤ U * (β * (T : ℝ) * M) ^ n / n.factorial := by
  have hsec : Measurable (B T) := hB.comp (measurable_const.prodMk measurable_id)
  have hinit := ae_of_ae_map hsec.aemeasurable
    ((WhiteRegularizedWick.law_ac μ p k Q B hB T (NNReal.coe_pos.mpr hT) x
      (hlaw T hT)).ae_le (ae_le_lpNorm_exponent_top hu₀))
  filter_upwards [hinit, ae_norm_occupation μ p k Q x B hB hlaw V Vabs hV hVa hdom T] with a hua hva
  simp only [term, norm_div, norm_mul, norm_pow, Real.norm_of_nonneg hβ, Real.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [mul_assoc β]
  exact mul_le_mul hua (pow_le_pow_left₀ (mul_nonneg hβ (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hva hβ) n) (pow_nonneg (mul_nonneg hβ (norm_nonneg _)) _)
    lpNorm_nonneg

include hB hV k hlaw hu hu₀ hVa hdom hT hβ in
theorem integrable_term (n : ℕ) : Integrable (term B u V T β n) Q := by
  have hstart : Measurable (u ∘ B T) :=
    hu.comp (hB.comp (measurable_const.prodMk measurable_id))
  refine Integrable.of_bound ?_ _ (ae_term_bound μ p k Q x B hB hlaw
    u V Vabs hV hu₀ hVa hdom T hT β hβ n)
  exact ((hstart.mul (((measurable_occupation B hB V hV T).const_mul β).pow_const n)).div_const
    (n.factorial : ℝ)).aestronglyMeasurable

include hB hV k hlaw hu₀ hVa hdom hT hβ in
/-- The term-by-term absolute path integral has the exact source majorant. -/
theorem integral_norm_le (n : ℕ) :
    (∫ a, ‖term B u V T β n a‖ ∂Q) ≤ U * (β * (T : ℝ) * M) ^ n / n.factorial := by
  have hbound := ae_term_bound μ p k Q x B hB hlaw u V Vabs hV hu₀ hVa hdom T hT β hβ n
  have h := norm_integral_le_of_norm_le_const (f := fun a ↦ ‖term B u V T β n a‖)
    (by simpa only [norm_norm] using hbound)
  simpa only [norm_norm, probReal_univ, mul_one] using (le_abs_self _).trans h

include hB hV k hlaw hu hu₀ hVa hdom hT hβ in
/-- Absolute summability justifies interchanging the exponential series and
the original starting-law expectation. -/
theorem tsum_integral :
    (∑' n, ∫ a, term B u V T β n a ∂Q) =
      ∫ a, u (B T a) * Real.exp (β * occupation B V T a) ∂Q := by
  have hs : Summable (fun n : ℕ ↦ ∫ a, ‖term B u V T β n a‖ ∂Q) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _))
      (integral_norm_le μ p k Q x B hB hlaw u V Vabs hV hu₀ hVa hdom T hT β hβ) ?_
    simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial (β * (T : ℝ) * M)).mul_left U
  rw [integral_tsum_of_summable_integral_norm
    (integrable_term μ p k Q x B hB hlaw u V Vabs hu hV hu₀ hVa hdom T hT β hβ) hs]
  apply integral_congr_ae
  apply ae_of_all
  intro a
  simp only [term, mul_div_assoc, tsum_mul_left]
  congr 1
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  simp only [div_eq_inv_mul, smul_eq_mul]

end BCCK.GaussianOccupationMajorant

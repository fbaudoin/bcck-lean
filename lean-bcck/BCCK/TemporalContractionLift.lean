module

public import BCCK.TemporalNoise
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Strongly continuous spatial contractions lift to the actual temporal noise space -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace BCCK.TemporalContractionLift

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
local notation "Q" => TemporalNoise.Space H
local notation "ν" => TemporalNoise.timeMeasure
local instance two_ge_one : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

def operator (S : H →L[ℝ] H) : Q →L[ℝ] Q := S.compLpL 2 ν

theorem operator_ae (S : H →L[ℝ] H) (f : Q) :
    operator S f =ᵐ[ν] fun t ↦ S (f t) := ContinuousLinearMap.coeFn_compLp' S f

theorem norm_operator_le (S : H →L[ℝ] H) : ‖operator S‖ ≤ ‖S‖ :=
  ContinuousLinearMap.norm_compLpL_le S

theorem operator_id : operator (ContinuousLinearMap.id ℝ H) = ContinuousLinearMap.id ℝ Q := by
  ext f
  exact operator_ae (ContinuousLinearMap.id ℝ H) f

theorem norm_sub_sq (S L : H →L[ℝ] H) (f : Q) :
    ‖operator S f - operator L f‖ ^ 2 = ∫ t, ‖S (f t) - L (f t)‖ ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (operator S f) (operator L f),
    operator_ae S f, operator_ae L f] with t hs hS hL
  rw [hs, Pi.sub_apply, hS, hL, real_inner_self_eq_norm_sq]

theorem continuous_orbit (S : ℝ≥0 → H →L[ℝ] H) (hS : ∀ t, ‖S t‖ ≤ 1)
    (hc : ∀ u, Continuous (fun t ↦ S t u)) (f : Q) :
    Continuous (fun t ↦ operator (S t) f) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hi : Integrable (fun t ↦ (2 * ‖f t‖) ^ 2) ν := by
    simpa only [mul_pow] using
      ((memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp
        (Lp.memLp f)).const_mul (2 ^ (2 : ℕ))
  have hmeas (a : ℝ≥0) : AEStronglyMeasurable
      (fun t ↦ ‖S a (f t) - S s (f t)‖ ^ 2) ν :=
    (((S a - S s).continuous.comp_aestronglyMeasurable
      (Lp.memLp f).aestronglyMeasurable).norm).pow 2
  have hbound (a : ℝ≥0) (t : ℝ) :
      ‖‖S a (f t) - S s (f t)‖ ^ 2‖ ≤ (2 * ‖f t‖) ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    calc
      ‖S a (f t) - S s (f t)‖ ≤ ‖S a (f t)‖ + ‖S s (f t)‖ := norm_sub_le _ _
      _ ≤ 1 * ‖f t‖ + 1 * ‖f t‖ := add_le_add
        ((S a).le_of_opNorm_le (hS a) _) ((S s).le_of_opNorm_le (hS s) _)
      _ = _ := by ring
  have hlim (t : ℝ) : Tendsto (fun a ↦ ‖S a (f t) - S s (f t)‖ ^ 2)
      (𝓝 s) (𝓝 ((0 : ℝ) ^ (2 : ℕ))) := by
    have hconst : Tendsto (fun _ : ℝ≥0 ↦ S s (f t)) (𝓝 s) (𝓝 (S s (f t))) :=
      tendsto_const_nhds
    have ht := (((hc (f t)).tendsto s).sub hconst).norm.pow 2
    simpa only [sub_self, norm_zero] using ht
  have h := tendsto_integral_filter_of_dominated_convergence
    (f := fun _ ↦ (0 : ℝ) ^ (2 : ℕ)) _ (Eventually.of_forall hmeas)
    (Eventually.of_forall (fun a ↦ Eventually.of_forall (hbound a))) hi
    (Eventually.of_forall hlim)
  simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), integral_zero] at h
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp h
  simpa only [Function.comp_def, Real.sqrt_zero, ← norm_sub_sq,
    Real.sqrt_sq (norm_nonneg _)] using hsqrt

end BCCK.TemporalContractionLift

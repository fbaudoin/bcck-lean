module
public import BCCK.SharpSectionMoments
public import BCCK.RandomCovarianceEnergy

/-! # The fixed spatial L² square of a signed white weighted section -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.WhiteFixedSectionMoment
open SharpSectionMoments

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (P : Measure Ω) [IsProbabilityMeasure P]
  (p : ℝ) (hp : 2 ≤ p) (U : Ω × X → ℝ) (hU : Measurable U)
  (hi : ∀ y, Integrable (fun ω ↦ |U (ω,y)| ^ p) P)
  (h : X → ℝ) (hh : Measurable h) (hH : MemLp h 2 μ)
  (C : ℝ)
  (hb : ∀ y, lpNorm (fun ω ↦ U (ω,y)) (ENNReal.ofReal p) P ≤ C)

private theorem lpNorm_two_sq_eq {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {v : Y → ℝ} (hv : Measurable v) :
    (lpNorm v 2 ν)^2 = ∫ y, (v y)^2 ∂ν := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (by norm_num : (2:ℝ≥0∞) ≠ ⊤) hv.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
  norm_num

local notation "m" => sectionNorm P p U
local notation "N" => normalize P p U
local notation "Q" => fun ω ↦ ∫ y, (h y * U (ω,y))^2 ∂μ
local notation "R" => fun y ↦ lpNorm (fun ω ↦ U (ω,y)) (ENNReal.ofReal p) P

include hp hU hi hh hH hb in
/-- Both literal inequalities for a fixed signed white section, including its a.e. spatial L² membership. -/
theorem bounds :
    (∀ᵐ ω ∂P, MemLp (fun y ↦ h y * U (ω,y)) 2 μ) ∧
    lpNorm (fun ω ↦ (lpNorm (fun y ↦ h y * U (ω,y)) 2 μ)^2) (ENNReal.ofReal (p/2)) P ≤
      ∫ y, (h y)^2 * (R y)^2 ∂μ ∧
    (∫ y, (h y)^2 * (R y)^2 ∂μ) ≤ C^2 * (lpNorm h 2 μ)^2 := by
  have hp₀ : 0 < p := by linarith
  have hR : m = R := funext (sectionNorm_eq P p U hp₀ hU)
  have hn := measurable_normalize P p U hU
  have hm := measurable_sectionNorm P p U hU
  have hb' (y : X) : m y ≤ C := hR ▸ hb y
  let A (y : X) := (h y)^2 * (m y)^2
  let B (q : X × Ω) := (N (q.2,q.1))^2
  have hmA : Measurable A := (hh.pow_const 2).mul (hm.pow_const 2)
  have hnA (y : X) : 0 ≤ A y := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hmajor (y : X) : A y ≤ (h y)^2 * C^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sectionNorm_nonneg P p U y) (hb' y) 2)
      (sq_nonneg _)
  have hAi := hH.integrable_sq.mul_const (C^2)
  have hiA : Integrable A μ :=
    hAi.mono' hmA.aestronglyMeasurable (Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (hnA y)]
      exact hmajor y)
  have hmB : Measurable B := (hn.comp measurable_swap).pow_const 2
  have hnB (q : X × Ω) : 0 ≤ B q := sq_nonneg _
  have hB (y : X) : Integrable (fun ω ↦ B (y,ω)^(p/2)) P ∧
      (∫ ω, B (y,ω)^(p/2) ∂P) ≤ 1 := by
    simpa only [B, WeightedBracketMoments.square_rpow] using
      normalized_moment P p U hp₀ y (hi y)
  have hFirst (y : X) := PositiveAverageMoments.section_first
    (hmB.comp (show Measurable (fun ω : Ω ↦ (y,ω)) from measurable_prodMk_left))
    (fun ω ↦ hnB (y,ω)) (p/2) (by linarith) 1 (hB y).1 (hB y).2
  have hProd := PositiveAverageMoments.integrable_mul hmA hnA hiA hmB hnB 2
    (fun y ↦ (hFirst y).1) (fun y ↦ by simpa only [Function.comp_apply, one_add_one_eq_two] using (hFirst y).2)
  have hAeq : ∀ᵐ ω ∂P, ∀ᵐ y ∂μ, (h y * U (ω,y))^2 = A y * B (y,ω) := by
    have h₁ : Measurable (fun q : X × Ω ↦ (h q.1 * U (q.2,q.1))^2) :=
      ((hh.comp measurable_fst).mul (hU.comp measurable_swap)).pow_const 2
    have h₂ : Measurable (fun q : X × Ω ↦ A q.1 * B q) := (hmA.comp measurable_fst).mul hmB
    apply (Measure.ae_ae_comm (μ := μ) (ν := P) (measurableSet_eq_fun h₁ h₂)).mp
    apply ae_of_all
    intro y
    filter_upwards [reconstruct_ae P p U hp₀ y (hi y)] with ω hω
    rw [hω]
    dsimp only [A,B]
    ring
  have hsample (ω : Ω) : Measurable (fun y ↦ h y * U (ω,y)) :=
    hh.mul (hU.comp measurable_prodMk_left)
  have hmem : ∀ᵐ ω ∂P, MemLp (fun y ↦ h y * U (ω,y)) 2 μ := by
    filter_upwards [hProd.prod_left_ae,hAeq] with ω hω he
    have he' : (fun y ↦ (h y * U (ω,y))^2) =ᵐ[μ] fun y ↦ A y * B (y,ω) := he
    exact (memLp_two_iff_integrable_sq (hsample ω).aestronglyMeasurable).2
      (hω.congr he'.symm)
  have hmeas : Measurable Q := by
    have hq : Measurable (fun q : Ω × X ↦ (h q.2 * U q)^2) :=
      ((hh.comp measurable_snd).mul hU).pow_const 2
    exact (hq.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hQ : ∀ᵐ ω ∂P, 0 ≤ Q ω ∧ Q ω ≤ ∫ y, A y * B (y,ω) ∂μ := by
    filter_upwards [hAeq] with ω hω
    exact ⟨integral_nonneg fun y ↦ sq_nonneg (h y * U (ω,y)), (integral_congr_ae hω).le⟩
  have hNorm := weighted_norm_le P hmA hnA hiA hmB hnB (p/2) (by linarith)
    (fun y ↦ (hB y).1) (fun y ↦ (hB y).2) hmeas.aemeasurable hQ
  have hQeq : (fun ω ↦ (lpNorm (fun y ↦ h y * U (ω,y)) 2 μ)^2) = Q := by
    funext ω
    exact lpNorm_two_sq_eq (hsample ω)
  refine ⟨hmem, ?_, ?_⟩
  · rw [hQeq, ← hR]
    exact hNorm.2
  · rw [← hR, lpNorm_two_sq_eq hh]
    calc
      _ ≤ ∫ y, (h y)^2 * C^2 ∂μ := integral_mono hiA hAi hmajor
      _ = _ := by rw [integral_mul_const, mul_comm]

end BCCK.WhiteFixedSectionMoment

module
public import BCCK.AhlforsCoveringExponent
public import BCCK.AnisotropicCylinderMetric
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # The exact Ahlfors covering exponent of the anisotropic source cylinder -/
@[expose] public section
open MeasureTheory Set Metric
open scoped ENNReal NNReal
noncomputable section
namespace BCCK.CylinderCovering
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (μ : Measure X) (dh c C : ℝ) (hc : 0 < c)
  (hlower : ∀ x : X, ∀ r : ℝ, 0 < r → ENNReal.ofReal (c*r^dh) ≤ μ (ball x r))
  (hupper : ∀ x : X, ∀ r : ℝ, 0 < r → μ (ball x r) ≤ ENNReal.ofReal (C*r^dh))
  (θt θx : ℝ) (ht : 0 < θt) (ht1 : θt ≤ 1) (hx : 0 < θx) (hx1 : θx ≤ 1)

local notation "M" => AnisotropicCylinderMetric.Space X θt θx ht ht1 hx hx1
local notation "κ" => AnisotropicCylinderMetric.original X θt θx ht ht1 hx hx1
local notation "Cyl" => AnisotropicCylinderMetric.cylinder X θt θx ht ht1 hx hx1

private theorem real_dist_le_of_edist_le {Y : Type*} [MetricSpace Y] {x y : Y} {ε : ℝ≥0}
    (h : edist x y ≤ ε) : dist x y ≤ (ε : ℝ) := by
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at h
  exact (ENNReal.ofReal_le_ofReal_iff (NNReal.zero_le_coe)).mp h

include hc hlower hupper in
/-- Small scales in the exact sum metric have the precise source dimensional exponent. -/
theorem exists_small_net (a b : ℝ) (hab : a ≤ b) (o : X) (R : ℝ) (hR : 0 ≤ R)
    (ε : ℝ≥0) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ F : Finset M, (F : Set M) ⊆ Cyl a b o R ∧ IsCover ε (Cyl a b o R) (F : Set M) ∧
      (F.card : ℝ) ≤ (2*((b-a)/2+1))*(C*(R+1)^dh*2^dh/c)*2^(1/θt+dh/θx) *
        (ε:ℝ)^(-(1/θt+dh/θx)) := by
  classical
  let τ : ℝ≥0 := (ε/2)^(1/θt)
  let ξ : ℝ≥0 := (ε/2)^(1/θx)
  have hδ : (0 : ℝ) < (ε:ℝ)/2 := div_pos hε two_pos
  have hδ1 : (ε:ℝ)/2 ≤ 1 := by
    have h := (show (ε:ℝ) ≤ 1 from hε1)
    linarith
  have hτ : 0 < τ := NNReal.rpow_pos (div_pos hε (by norm_num : (0 : ℝ≥0) < 2))
  have hξ : 0 < ξ := NNReal.rpow_pos (div_pos hε (by norm_num : (0 : ℝ≥0) < 2))
  have hτr : (τ:ℝ) = ((ε:ℝ)/2)^(1/θt) := by simp [τ]
  have hξr : (ξ:ℝ) = ((ε:ℝ)/2)^(1/θx) := by simp [ξ]
  have hτ1 : τ ≤ 1 := by
    change (τ:ℝ) ≤ 1
    rw [hτr]
    exact Real.rpow_le_one hδ.le hδ1 (div_nonneg zero_le_one ht.le)
  have hξ1 : ξ ≤ 1 := by
    change (ξ:ℝ) ≤ 1
    rw [hξr]
    exact Real.rpow_le_one hδ.le hδ1 (div_nonneg zero_le_one hx.le)
  have hτpower : (τ:ℝ)^θt = (ε:ℝ)/2 := by
    rw [hτr,← Real.rpow_mul hδ.le,one_div,mul_comm, mul_inv_cancel₀ ht.ne',Real.rpow_one]
  have hξpower : (ξ:ℝ)^θx = (ε:ℝ)/2 := by
    rw [hξr,← Real.rpow_mul hδ.le,one_div,mul_comm, mul_inv_cancel₀ hx.ne',Real.rpow_one]
  have hreal (z r : ℝ) (hr : 0 < r) :
      volume (ball z r) = ENNReal.ofReal ((2:ℝ)*r^(1:ℝ)) := by
    rw [Real.volume_ball,Real.rpow_one]
  obtain ⟨Ft,htsub,htcover,htcard⟩ := AhlforsCoveringExponent.exists_net
    (X := ℝ) volume 1 2 2 (by norm_num) (fun z r hr ↦ (hreal z r hr).ge)
    (fun z r hr ↦ (hreal z r hr).le) ((a+b)/2) ((b-a)/2)
    (by linarith) τ hτ hτ1
  obtain ⟨Fx,hxsub,hxcover,hxcard⟩ := AhlforsCoveringExponent.exists_net
    μ dh c C hc hlower hupper o R hR ξ hξ hξ1
  rw [← Real.Icc_eq_closedBall] at htsub htcover
  let F : Finset M := (Ft.product Fx).image ((κ).symm)
  refine ⟨F,?_,?_,?_⟩
  · intro u hu
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hzt,hzx⟩ := Finset.mem_product.mp hz
    change κ ((κ).symm z) ∈ Icc a b ×ˢ closedBall o R
    rw [Homeomorph.apply_symm_apply]
    exact ⟨htsub hzt,hxsub hzx⟩
  · intro u hu
    change κ u ∈ Icc a b ×ˢ closedBall o R at hu
    obtain ⟨v,hv,hvt⟩ := htcover hu.1
    obtain ⟨y,hy,hyx⟩ := hxcover hu.2
    refine ⟨(κ).symm (v,y),Finset.mem_image.mpr ⟨(v,y),Finset.mem_product.mpr ⟨hv,hy⟩,rfl⟩,?_⟩
    rw [← (κ).symm_apply_apply u]
    change edist ((κ).symm (κ u)) ((κ).symm (v,y)) ≤ (ε : ℝ≥0∞)
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    rw [AnisotropicCylinderMetric.dist_eq, ← Real.dist_eq]
    calc
      _ ≤ (τ:ℝ)^θt + (ξ:ℝ)^θx := add_le_add
        (Real.rpow_le_rpow dist_nonneg (real_dist_le_of_edist_le hvt) ht.le)
        (Real.rpow_le_rpow dist_nonneg (real_dist_le_of_edist_le hyx) hx.le)
      _ = _ := by rw [hτpower,hξpower]; ring
  · have ht' : (Ft.card : ℝ) ≤ 2*((b-a)/2+1)*(τ:ℝ)^(-1 : ℝ) := by
      simpa only [Real.rpow_one, mul_div_cancel_right₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using htcard
    calc
      _ ≤ (Ft.card : ℝ) * (Fx.card : ℝ) := by
        have h : F.card ≤ (Ft ×ˢ Fx).card := Finset.card_image_le
        rw [Finset.card_product] at h
        exact_mod_cast h
      _ ≤ (2*((b-a)/2+1)*(τ:ℝ)^(-1 : ℝ)) *
          ((C*(R+1)^dh*2^dh/c)*(ξ:ℝ)^(-dh)) :=
        mul_le_mul ht' hxcard (Nat.cast_nonneg _) (le_trans (Nat.cast_nonneg _) ht')
      _ = _ := by
        rw [hτr,hξr,← Real.rpow_mul hδ.le,← Real.rpow_mul hδ.le]
        have hm : (1/θt)*(-1) + (1/θx)*(-dh) = -(1/θt+dh/θx) := by ring
        calc
          _ = 2*((b-a)/2+1)*(C*(R+1)^dh*2^dh/c) *
            (((ε:ℝ)/2)^((1/θt)*(-1))*((ε:ℝ)/2)^((1/θx)*(-dh))) := by ring
          _ = _ := by
            rw [← Real.rpow_add hδ,hm,Real.div_rpow (NNReal.zero_le_coe (q := ε)) (by norm_num : (0 : ℝ) ≤ 2),
              Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),div_inv_eq_mul]
            ring

end BCCK.CylinderCovering

namespace BCCK.CylinderCovering

/-- A small-scale bound extends to all scales of a bounded set with the same exponent. -/
theorem hasCoveringExponent_of_small {Y : Type*} [MetricSpace Y] {A : Set Y}
    (hD : ediam A < ∞) (d : ℝ) (hd : 0 < d) (C : ℝ≥0∞) (hC : C < ∞)
    (hsmall : ∀ ε : ℝ≥0, 0 < ε → ε ≤ 1 → (coveringNumber ε A : ℝ≥0∞) ≤ C*(ε : ℝ≥0∞)⁻¹^d) :
    ∃ K : ℝ≥0∞, K < ∞ ∧ HasCoveringExponent A K d := by
  let D : ℝ≥0∞ := max 1 (ediam A)
  let K : ℝ≥0∞ := (C+1)*D^d
  have hD1 : 1 ≤ D := le_max_left _ _
  have hDf : D < ∞ := max_lt (by norm_num) hD
  have hDp : 1 ≤ D^d := by
    simpa only [ENNReal.one_rpow] using ENNReal.rpow_le_rpow hD1 hd.le
  have hK : K < ∞ := ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨hC,by norm_num⟩)
    (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg hd.le hDf.ne))
  have hCK : C ≤ K := calc
    _ ≤ C+1 := le_add_of_nonneg_right zero_le
    _ = (C+1)*1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul' le_rfl hDp
  have hK0 : 0 < K := (by
    have : 1 ≤ C+1 := le_add_of_nonneg_left zero_le
    exact zero_lt_one.trans_le (show (1 : ℝ≥0∞) ≤ K from by
      simpa only [one_mul] using mul_le_mul' this hDp))
  refine ⟨K,hK,⟨hD,?_⟩⟩
  intro ε hε
  by_cases h0 : ε = 0
  · subst ε
    simp only [ENNReal.coe_zero,ENNReal.inv_zero,ENNReal.top_rpow_of_pos hd,ENNReal.mul_top hK0.ne',le_top]
  have hεpos : 0 < ε := pos_iff_ne_zero.mpr h0
  by_cases hε1 : ε ≤ 1
  · exact (hsmall ε hεpos hε1).trans (mul_le_mul' hCK le_rfl)
  have hb := coveringNumber_anti (A := A) (le_of_not_ge hε1)
  have hb' : (coveringNumber ε A : ℝ≥0∞) ≤ coveringNumber 1 A := by exact_mod_cast hb
  have hc : (coveringNumber 1 A : ℝ≥0∞) ≤ C := by simpa using hsmall 1 one_pos le_rfl
  have hDe : (ε : ℝ≥0∞) ≤ D := hε.trans (le_max_right _ _)
  have ho : 1 ≤ D*(ε : ℝ≥0∞)⁻¹ := calc
    _ = (ε:ℝ≥0∞)*(ε:ℝ≥0∞)⁻¹ :=
      (ENNReal.mul_inv_cancel (by exact_mod_cast h0) ENNReal.coe_ne_top).symm
    _ ≤ _ := mul_le_mul' hDe le_rfl
  have hp := ENNReal.rpow_le_rpow ho hd.le
  rw [ENNReal.one_rpow,ENNReal.mul_rpow_of_nonneg _ _ hd.le] at hp
  calc
    _ ≤ C := hb'.trans hc
    _ ≤ C+1 := le_add_of_nonneg_right zero_le
    _ = (C+1)*1 := (mul_one _).symm
    _ ≤ (C+1)*(D^d*(ε:ℝ≥0∞)⁻¹^d) := mul_le_mul' le_rfl hp
    _ = _ := (mul_assoc _ _ _).symm

end BCCK.CylinderCovering

namespace BCCK.CylinderCovering
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  (μ : Measure X) (dh c C : ℝ) (hdh : 0 < dh) (hc : 0 < c)
  (hlower : ∀ x : X, ∀ r : ℝ, 0 < r → ENNReal.ofReal (c*r^dh) ≤ μ (ball x r))
  (hupper : ∀ x : X, ∀ r : ℝ, 0 < r → μ (ball x r) ≤ ENNReal.ofReal (C*r^dh))
  (θt θx : ℝ) (ht : 0 < θt) (ht1 : θt ≤ 1) (hx : 0 < θx) (hx1 : θx ≤ 1)

include hdh hc hlower hupper in
/-- The exact original source cylinder has covering exponent (1/θ_t+d_h/θ_x). -/
theorem covering_exponent (a b : ℝ) (hab : a ≤ b) (o : X) (R : ℝ) (hR : 0 ≤ R)
    (hB : IsCompact (closedBall o R)) :
    ∃ K : ℝ≥0∞, K < ∞ ∧ HasCoveringExponent
      (AnisotropicCylinderMetric.cylinder X θt θx ht ht1 hx hx1 a b o R) K (1/θt+dh/θx) := by
  let d := 1/θt+dh/θx
  let L := (2*((b-a)/2+1))*(C*(R+1)^dh*2^dh/c)*2^d
  have hd : 0 < d := add_pos (div_pos one_pos ht) (div_pos hdh hx)
  have hC : 0 ≤ C := by
    have h := (hlower o 1 one_pos).trans (hupper o 1 one_pos)
    simp only [Real.one_rpow,mul_one] at h
    exact (ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr hc).trans_le h)).le
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hcomp := AnisotropicCylinderMetric.isCompact_cylinder X θt θx ht ht1 hx hx1 a b o R hB
  have hbnd := hcomp.isBounded.ediam_ne_top
  apply hasCoveringExponent_of_small hbnd.lt_top d hd (ENNReal.ofReal L) ENNReal.ofReal_lt_top
  intro ε hε hε1
  obtain ⟨F,hF,hcov,hcard⟩ := exists_small_net μ dh c C hc hlower hupper θt θx ht ht1 hx hx1
    a b hab o R hR ε hε hε1
  have hle := hcov.coveringNumber_le_encard hF
  have hleF : (coveringNumber ε (AnisotropicCylinderMetric.cylinder X θt θx ht ht1 hx hx1 a b o R):ℝ≥0∞) ≤ F.card := by
    rw [Set.encard_coe_eq_coe_finsetCard] at hle
    exact_mod_cast hle
  apply hleF.trans
  have he : ENNReal.ofReal ((ε:ℝ)^(-d)) = (ε:ℝ≥0∞)⁻¹^d := by
    rw [← ENNReal.ofReal_rpow_of_pos (show (0:ℝ) < (ε:ℝ) from hε), ENNReal.ofReal_coe_nnreal,
      ENNReal.rpow_neg,ENNReal.inv_rpow]
  have hcard' : (F.card : ℝ) ≤ L*(ε:ℝ)^(-d) := hcard
  simpa only [ENNReal.ofReal_mul hL,he,ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hcard'

end BCCK.CylinderCovering

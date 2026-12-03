module
public import BCCK.GasketUniformCutoff

/-! # Literal compactly supported cutoffs at every original intrinsic scale -/

@[expose] public section
open Set Function
open scoped ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketScaleCutoff
open GasketDilationSpace GasketInfinitePaths GasketIntrinsicMetric
  GasketEnergyDensity GasketLocalResistance GasketUniformCutoff

local notation "E" => GasketInfiniteEnergy.energy
local notation "B" => GasketBallVolume.ball
local notation "ρ" => resistanceExponent

/-- A uniform energy constant for point cutoffs supported in a prescribed radius. -/
def cutoffConstant : ℝ := 147*(2*radius)^ρ

theorem cutoffConstant_pos : 0 < cutoffConstant :=
  mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity [radius_pos]) _)

private theorem forward_inverse (n : ℤ) (x : Space) : dilation n (dilation (-n) x) = x := by
  simpa only [neg_neg] using dilation_inverse (-n) x

/-- The actual cutoff energy is controlled by the reciprocal resistance scale at every radius. -/
theorem exists_cutoff (x : Space) (r : ℝ) (hr : 0 < r) :
    ∃ u : C(Space,ℝ), HasCompactSupport u ∧ E u ≤ ENNReal.ofReal (cutoffConstant*r^(-ρ)) ∧
      (∀ y, u y ∈ Icc (0:ℝ) 1) ∧ u x = 1 ∧ support u ⊆ B x r := by
  obtain ⟨n,hn₁,hn₂⟩ := exists_mem_Ioc_zpow (x := r/radius) (y := (2:ℝ))
    (div_pos hr radius_pos) (by norm_num)
  let s := (2:ℝ)^n
  have hs : 0 < s := zpow_pos (by norm_num) _
  have hsmall : s*radius < r := (lt_div_iff₀ radius_pos).mp hn₁
  have hlarge : r/(2*radius) ≤ s := by
    apply (div_le_iff₀ (by positivity [radius_pos])).mpr
    have h := (div_le_iff₀ radius_pos).mp hn₂
    rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one] at h
    simpa only [s,mul_assoc] using h
  obtain ⟨f,hf,hE,hrange,hx,hsub⟩ := exists_unit_cutoff (dilation (-n) x)
  let g : C(Space,ℝ) := ⟨f ∘ dilation (-n), f.continuous.comp (lipschitz_dilation (-n)).continuous⟩
  have hsub' : support g ⊆ dilation n '' tsupport f := by
    intro y hy
    refine ⟨dilation (-n) y,subset_closure (show dilation (-n) y ∈ support f from hy),
      forward_inverse n y⟩
  have hg := HasCompactSupport.of_support_subset_isCompact
    (hf.image (lipschitz_dilation n).continuous) hsub'
  have hE' : E g ≤ ENNReal.ofReal (cutoffConstant*r^(-ρ)) := by
    change E (f ∘ dilation (-n)) ≤ _
    rw [GasketInfiniteEnergy.energy_dilation]
    apply le_trans (mul_le_mul' le_rfl hE)
    have he : (5/3:ℝ)^(-n) = s^(-ρ) := by
      change (5/3:ℝ)^(-n) = ((2:ℝ)^n)^(-ρ)
      rw [Real.rpow_neg (zpow_nonneg (by norm_num) _),
        ← Real.rpow_zpow_comm (by norm_num : (0:ℝ) ≤ 2),scale_rpow,zpow_neg]
    have hp := Real.rpow_le_rpow_of_nonpos (div_pos hr (by positivity [radius_pos]))
      hlarge (neg_nonpos.mpr resistanceExponent_pos.le)
    rw [Real.div_rpow hr.le (by positivity [radius_pos]),Real.rpow_neg (by positivity [radius_pos] :
      0 ≤ 2*radius),div_inv_eq_mul] at hp
    rw [he,← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _)]
    apply ENNReal.ofReal_le_ofReal
    unfold cutoffConstant
    calc
      _ ≤ (r^(-ρ)*(2*radius)^ρ)*147 := mul_le_mul_of_nonneg_right hp (by norm_num)
      _ = _ := by ring
  refine ⟨g,hg,hE',fun y ↦ hrange _,hx,?_⟩
  intro y hy
  have hD : dilation (-n) y ∈ B (dilation (-n) x) radius :=
    hsub (show dilation (-n) y ∈ support f from hy)
  change distance (dilation (-n) y) (dilation (-n) x) < radius at hD
  change distance y x < r
  rw [← forward_inverse n y, ← forward_inverse n x, distance_dilation]
  exact (mul_lt_mul_of_pos_left hD hs).trans hsmall

end BCCK.GasketScaleCutoff

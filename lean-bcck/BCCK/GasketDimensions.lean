module
public import BCCK.GasketBallVolume
public import BCCK.GasketNoiseFactors
public import BCCK.HolderSourceExponents
public import BCCK.Parameters

/-! # Source dimension and exponent identities for the original gasket -/

@[expose] public section
noncomputable section

namespace BCCK.GasketDimensions

/-- The exponent of the proved intrinsic ball volume comparison. -/
def hausdorff : ℝ := GasketSetCorollaries.hausdorffExponent

/-- The walk exponent corresponding to the original fivefold time scaling. -/
def walk : ℝ := Real.log 5 / Real.log 2

theorem positive_hausdorff : 0 < hausdorff := GasketSetCorollaries.exponent_pos

theorem positive_walk : 0 < walk :=
  div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

theorem hausdorff_lt_walk : hausdorff < walk := by
  unfold hausdorff GasketSetCorollaries.hausdorffExponent walk
  exact div_lt_div_of_pos_right (Real.log_lt_log (by norm_num) (by norm_num))
    (Real.log_pos (by norm_num))

theorem two_le_walk : 2 ≤ walk := by
  have h : Real.log 4 < Real.log 5 := Real.log_lt_log (by norm_num) (by norm_num)
  rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow] at h
  unfold walk
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr (by simpa using h.le)

theorem ratio : hausdorff / walk = Real.log 3 / Real.log 5 := by
  unfold hausdorff GasketSetCorollaries.hausdorffExponent walk
  field_simp [(Real.log_pos (by norm_num : (1:ℝ)<2)).ne',
    (Real.log_pos (by norm_num : (1:ℝ)<5)).ne']

theorem admissible_iff (α : ℝ) : Parameters.Admissible hausdorff walk α ↔
    0 ≤ α ∧ α < Real.log 3/(2*Real.log 5) := by
  have h : hausdorff / (2*walk) = Real.log 3/(2*Real.log 5) := by
    have he := Parameters.twice_half_ratio (dh := hausdorff) positive_walk
    rw [ratio] at he
    rw [eq_div_iff (by positivity)]
    have h' := (eq_div_iff (Real.log_pos (by norm_num : (1:ℝ)<5)).ne').mp he
    linarith
  have hl : hausdorff / (2*walk) < 1/2 := by
    have he := Parameters.twice_half_ratio (dh := hausdorff) positive_walk
    have htt := (div_lt_one positive_walk).mpr hausdorff_lt_walk
    linarith
  unfold Parameters.Admissible
  constructor
  · rintro ⟨hn,hu,_⟩
    exact ⟨hn,h ▸ hu⟩
  · rintro ⟨hn,hu⟩
    exact ⟨hn,h.symm ▸ hu,by linarith⟩

theorem white_admissible : Parameters.Admissible hausdorff walk 0 :=
  (Parameters.white_admissible_iff positive_hausdorff positive_walk).mpr hausdorff_lt_walk

theorem time_holder (α : ℝ) : HolderSourceExponents.time α walk hausdorff =
    ((1+2*α)*Real.log 5-Real.log 3)/(2*Real.log 5) := by
  unfold HolderSourceExponents.time walk hausdorff GasketSetCorollaries.hausdorffExponent
  field_simp [(Real.log_pos (by norm_num : (1:ℝ)<2)).ne',
    (Real.log_pos (by norm_num : (1:ℝ)<5)).ne']

theorem spatial_holder (α : ℝ) :
    HolderSourceExponents.space α walk hausdorff (walk-hausdorff) =
      min (Real.log (5/3)/Real.log 2)
        (((1+2*α)*Real.log 5-Real.log 3)/(2*Real.log 2)) := by
  unfold HolderSourceExponents.space walk hausdorff GasketSetCorollaries.hausdorffExponent
  rw [Real.log_div (by norm_num : (5:ℝ)≠0) (by norm_num : (3:ℝ)≠0),sub_div]
  congr 1
  field_simp [(Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  ring

theorem growth_exponent (α : ℝ) : walk / ((1+2*α)*walk-hausdorff) =
    Real.log 5 / ((1+2*α)*Real.log 5-Real.log 3) := by
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  unfold walk hausdorff GasketSetCorollaries.hausdorffExponent
  rw [show (1+2*α)*(Real.log 5/Real.log 2)-Real.log 3/Real.log 2 =
    ((1+2*α)*Real.log 5-Real.log 3)/Real.log 2 by ring]
  rw [div_div_div_cancel_right₀ hlog]

end BCCK.GasketDimensions

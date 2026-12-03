module
public import BCCK.ShiftedPowerWindow

/-! # Conversion between exact BCCK exponents and the integral powers -/
@[expose] public section
noncomputable section

namespace BCCK.HolderSourceExponents

/-- The literal time threshold in the source statement. -/
def time (α dw dh : ℝ) : ℝ := ((1+2*α)*dw-dh)/(2*dw)

/-- The literal spatial threshold in the source statement. -/
def space (α dw dh κ : ℝ) : ℝ := min κ (((1+2*α)*dw-dh)/2)

variable (α dw dh κ : ℝ) (hdw : 0 < dw)
include hdw

/-- In the source, the Dalang range makes the time threshold positive and smaller than one. -/
theorem time_range (ha : -1 < 2*α-dh/dw) (hc : 2*α < dh/dw) :
    0 < time α dw dh ∧ time α dw dh < 1 := by
  have he : time α dw dh = (1+2*α-dh/dw)/2 := by
    unfold time
    field_simp [hdw.ne']
  rw [he]
  constructor <;> linarith

/-- The spatial threshold is positive and at most the wBE exponent. -/
theorem space_range (hκ : 0 < κ) (ha : -1 < 2*α-dh/dw) :
    0 < space α dw dh κ ∧ space α dw dh κ ≤ κ := by
  have he : ((1+2*α)*dw-dh)/2 = ((1+2*α-dh/dw)/2)*dw := by
    field_simp [hdw.ne']
  unfold space
  rw [he]
  exact ⟨lt_min hκ (mul_pos (by linarith) hdw),min_le_left _ _⟩

/-- Every literal strict temporal exponent has an integrable earlier-time power. -/
theorem temporal_integrable (θ : ℝ) (hθ : θ < time α dw dh) :
    -1 < 2*α-dh/dw-2*θ := by
  have he : time α dw dh = (1+2*α-dh/dw)/2 := by
    unfold time
    field_simp [hdw.ne']
  rw [he] at hθ
  linarith

/-- The source spatial exponent is exactly the wBE exponent times its interpolation factor. -/
theorem spatial_interpolation (η : ℝ) (hκ : 0 < κ) (hη : 0 < η) (hηmax : η < space α dw dh κ) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ κ*θ = η ∧ -1 < 2*α-dh/dw-2*κ*θ/dw := by
  have hκ' : η < κ := hηmax.trans_le (min_le_left _ _)
  have hη' : η < ((1+2*α)*dw-dh)/2 := hηmax.trans_le (min_le_right _ _)
  let θ := η/κ
  have he : κ*θ = η := by dsimp [θ]; field_simp [hκ.ne']
  refine ⟨θ,div_pos hη hκ,(div_lt_one hκ).mpr hκ',he,?_⟩
  rw [show 2*κ*θ = 2*(κ*θ) by ring,he]
  have hmul := (div_lt_iff₀ hdw).mpr (show 2*η < (1+2*α-dh/dw)*dw by
    have h : (1+2*α-dh/dw)*dw = (1+2*α)*dw-dh := by field_simp [hdw.ne']
    rw [h]
    linarith)
  linarith

end BCCK.HolderSourceExponents

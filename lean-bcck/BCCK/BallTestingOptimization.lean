module
public import PAM.PowerTestingOptimization
public import BCCK.Parameters
public import Mathlib.Tactic.Positivity

/-! # Exact scalar optimizations in the source Gaussian ball test

The literal positive intensity is an actual global quadratic maximizer.
The literal positive radius is an actual global two-power maximizer, with
structural lower-scaling constant fixed before coupling and real moment order.
Only scalar algebra is proved here; no stochastic testing estimate is assumed true.
-/

@[expose] public section
noncomputable section
namespace BCCK.BallTestingOptimization

/-- The literal source Gaussian test intensity. -/
def intensity (c C β q dh R : ℝ) : ℝ := (c/C)*β*(q-1)*R^(-dh)
/-- The positive quadratic contribution before subtracting confinement. -/
def gaussianValue (c C β q dh s R η : ℝ) : ℝ :=
  c*β*η*R^s-C*η^2*R^(dh+s)/(2*(q-1))
/-- Coupling-independent coefficient of the optimized Gaussian contribution. -/
def coefficient (c C : ℝ) : ℝ := c^2/(2*C)

theorem intensity_pos (c C β q dh R : ℝ) (hc : 0 < c) (hC : 0 < C)
    (hβ : 0 < β) (hq : 1 < q) (hR : 0 < R) : 0 < intensity c C β q dh R := by
  unfold intensity
  positivity

theorem intensity_value (c C β q dh s R : ℝ) (hC : 0 < C) (hq : 1 < q) (hR : 0 < R) :
    gaussianValue c C β q dh s R (intensity c C β q dh R) =
      coefficient c C*β^2*(q-1)*R^(s-dh) := by
  unfold gaussianValue intensity coefficient
  rw [Real.rpow_add hR,Real.rpow_sub hR,Real.rpow_neg hR.le]
  field_simp
  ring

theorem intensity_gap (c C β q dh s R η : ℝ) (hC : 0 < C) (hq : 1 < q) (hR : 0 < R) :
    gaussianValue c C β q dh s R (intensity c C β q dh R)-gaussianValue c C β q dh s R η =
      C*R^(dh+s)/(2*(q-1))*(η-intensity c C β q dh R)^2 := by
  unfold gaussianValue intensity
  rw [Real.rpow_add hR,Real.rpow_neg hR.le]
  field_simp
  ring

theorem intensity_maximizes (c C β q dh s R η : ℝ) (hC : 0 < C) (hq : 1 < q)
    (hR : 0 < R) : gaussianValue c C β q dh s R η ≤
      gaussianValue c C β q dh s R (intensity c C β q dh R) := by
  have h := intensity_gap c C β q dh s R η hC hq hR
  have hn : 0 ≤ C*R^(dh+s)/(2*(q-1))*(η-intensity c C β q dh R)^2 := by positivity
  linarith

/-- The source two-power objective after optimizing the intensity. -/
def value (A B w d g R : ℝ) : ℝ := A*g*R^(-d)-B*R^(-w)
/-- Exact radius written with the source dimensional denominator. -/
def radius (A B w d g : ℝ) : ℝ := (w*B/(d*A*g))^(1/(w-d))

theorem radius_pos (A B w d g : ℝ) (hA : 0 < A) (hB : 0 < B) (hw : 0 < w)
    (hd : 0 < d) (hg : 0 < g) : 0 < radius A B w d g := by
  unfold radius
  positivity

theorem value_eq_testing (A B w d g R : ℝ) (hw : 0 < w) (hR : 0 < R) :
    value A B w d g R = PAM.PowerTestingOptimization.value (2*A) B (d/w) g (R^w) := by
  unfold value PAM.PowerTestingOptimization.value
  rw [← Real.rpow_mul hR.le,show w*(-(d/w)) = -d by field_simp]
  simp_rw [Real.rpow_neg hR.le]
  ring

theorem radius_power (A B w d g : ℝ) (hA : 0 < A) (hB : 0 < B) (hw : 0 < w)
    (hd : 0 < d) (hdw : d < w) (hg : 0 < g) :
    radius A B w d g ^ w = PAM.PowerTestingOptimization.time (2*A) B (d/w) g := by
  have hbase : 0 < w*B/(d*A*g) := by positivity
  have hb : w*B/(d*A*g) = 2*B/((2*A)*(d/w)*g) := by field_simp
  have he : (1/(w-d))*w = 1/(1-d/w) := by field_simp
  unfold radius PAM.PowerTestingOptimization.time
  rw [← Real.rpow_mul hbase.le,hb,he]

theorem value_maximizes (A B w d g R : ℝ) (hA : 0 < A) (hB : 0 < B) (hw : 0 < w)
    (hd : 0 < d) (hdw : d < w) (hg : 0 < g) (hR : 0 < R) :
    value A B w d g R ≤ value A B w d g (radius A B w d g) := by
  rw [value_eq_testing A B w d g R hw hR,
    value_eq_testing A B w d g (radius A B w d g) hw (radius_pos A B w d g hA hB hw hd hg),
    radius_power A B w d g hA hB hw hd hdw hg]
  exact PAM.PowerTestingOptimization.value_le_value_time (2*A) B (d/w) g
    (by positivity) hB (div_pos hd hw) ((div_lt_one hw).mpr hdw) hg
    (R^w) (Real.rpow_pos_of_pos hR w)

/-- The radius has the literal source denominator d*A_source, with A_source=A*g. -/
theorem radius_source (A B w d g : ℝ) :
    radius A B w d g = (w*B/(d*(A*g)))^(1/(w-d)) := by
  simp only [radius,mul_assoc]

/-- The strictly positive structural coefficient after optimizing over all positive radii. -/
def constant (A B w d : ℝ) : ℝ :=
  (1-d/w)*A^(w/(w-d))*((d/w)/B)^(d/(w-d))

theorem constant_pos (A B w d : ℝ) (hA : 0 < A) (hB : 0 < B) (hw : 0 < w)
    (hd : 0 < d) (hdw : d < w) : 0 < constant A B w d := by
  unfold constant
  exact mul_pos (mul_pos (sub_pos.mpr ((div_lt_one hw).mpr hdw))
    (Real.rpow_pos_of_pos hA _)) (Real.rpow_pos_of_pos (div_pos (div_pos hd hw) hB) _)

theorem value_radius (A B w d g : ℝ) (hA : 0 < A) (hB : 0 < B) (hw : 0 < w)
    (hd : 0 < d) (hdw : d < w) (hg : 0 < g) :
    value A B w d g (radius A B w d g) = constant A B w d*g^(w/(w-d)) := by
  rw [value_eq_testing A B w d g (radius A B w d g) hw (radius_pos A B w d g hA hB hw hd hg),
    radius_power A B w d g hA hB hw hd hdw hg,
    PAM.PowerTestingOptimization.value_time (2*A) B (d/w) g (by positivity) hB
      (div_pos hd hw) ((div_lt_one hw).mpr hdw) hg]
  have he : 1/(1-d/w)=w/(w-d) := by field_simp
  have he' : (d/w)/(1-d/w)=d/(w-d) := by field_simp
  rw [show 2*A*g/2=A*g by ring,he,he',Real.mul_rpow hA.le hg.le]
  unfold constant
  ring

/-- The exact source structural constant is fixed before coupling and real moment order. -/
theorem source_optimized (c C dh dw α : ℝ) (hc : 0 < c) (hC : 0 < C) (hdw : 0 < dw)
    (hAdm : Parameters.Admissible dh dw α) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ β > 0, ∀ q > 1,
      ∃ R > 0, ∃ η > 0,
        q*(gaussianValue c C β q dh (2*α*dw) R η-C*R^(-dw)) =
          κ*q*(β^2*(q-1))^(dw/((1+2*α)*dw-dh)) := by
  let d := Parameters.spatialDeficit dh dw α
  have hd := (Parameters.spatialDeficit_bounds hdw hAdm).1
  have hdw' := (Parameters.spatialDeficit_bounds hdw hAdm).2
  have hA : 0 < coefficient c C := div_pos (pow_pos hc _) (mul_pos two_pos hC)
  refine ⟨constant (coefficient c C) C dw d,constant_pos _ _ _ _ hA hC hdw hd hdw',?_⟩
  intro β hβ q hq
  let g := β^2*(q-1)
  have hg : 0 < g := mul_pos (pow_pos hβ _) (sub_pos.mpr hq)
  let R := radius (coefficient c C) C dw d g
  have hR : 0 < R := radius_pos _ _ _ _ _ hA hC hdw hd hg
  refine ⟨R,hR,intensity c C β q dh R,intensity_pos _ _ _ _ _ _ hc hC hβ hq hR,?_⟩
  rw [intensity_value c C β q dh (2*α*dw) R hC hq hR]
  have he : 2*α*dw-dh = -d := by dsimp [d,Parameters.spatialDeficit]; ring
  have he' : dw-d = (1+2*α)*dw-dh := by dsimp [d,Parameters.spatialDeficit]; ring
  rw [he]
  have hObj : q*(coefficient c C*β^2*(q-1)*R^(-d)-C*R^(-dw)) =
      q*value (coefficient c C) C dw d g R := by dsimp only [value,g]; ring
  rw [hObj,value_radius _ _ _ _ _ hA hC hdw hd hdw' hg,he']
  dsimp only [g]
  ring

/-- Any genuine all-radius/all-intensity lower testing bound yields the source scaling.
Only scalar optimization is asserted; the test bound remains an explicit input. -/
theorem lower_of_all_tests (c C dh dw α : ℝ) (hc : 0 < c) (hC : 0 < C) (hdw : 0 < dw)
    (hAdm : Parameters.Admissible dh dw α) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ β > 0, ∀ q > 1, ∀ L : ℝ,
      (∀ R > 0, ∀ η > 0,
        q*(gaussianValue c C β q dh (2*α*dw) R η-C*R^(-dw)) ≤ L) →
      κ*q*(β^2*(q-1))^(dw/((1+2*α)*dw-dh)) ≤ L := by
  obtain ⟨κ,hκ,h⟩ := source_optimized c C dh dw α hc hC hdw hAdm
  refine ⟨κ,hκ,?_⟩
  intro β hβ q hq L hL
  obtain ⟨R,hR,η,hη,he⟩ := h β hβ q hq
  exact he ▸ hL R hR η hη
end BCCK.BallTestingOptimization

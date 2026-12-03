module

public import BCCK.GasketEffectiveResistance
public import BCCK.GasketResistanceEnergySplit

/-! # The actual variational gasket resistance is a metric -/

@[expose] public section

open Set
open scoped ENNReal

noncomputable section

namespace BCCK.GasketResistanceMetric

open GasketDilationSpace GasketEffectiveResistance

local notation "E" => GasketInfiniteEnergy.energy
local notation "R" => resistance
local notation "d" => GasketIntrinsicMetric.distance

theorem self (x : Space) : R x x = 0 := by
  simp [resistance, extended]

theorem symm (x y : Space) : R x y = R y x := by
  have he : extended x y = extended y x := by
    unfold extended
    congr 1
    funext u
    congr 2
    ring
  exact congrArg ENNReal.toReal he

theorem pos_of_ne {x y : Space} (hxy : x ≠ y) : 0 < R x y := by
  have hd : 0 < d x y := (dist_pos.mpr hxy).trans_le (GasketIntrinsicMetric.euclidean_le x y)
  exact (mul_pos (inv_pos.mpr GasketScaleCutoff.cutoffConstant_pos)
    (Real.rpow_pos_of_pos hd _)).trans_le (le_resistance x y)

private theorem sum_split (u : C(Space, ℝ)) (hu : E u < ∞) (s : ℝ) :
    (E (fun v ↦ min (u v) s)).toReal + (E (fun v ↦ max (u v) s)).toReal ≤ (E u).toReal := by
  have h := GasketResistanceEnergySplit.split_le u s
  have hfin := (h.trans_lt hu).ne
  have he := ENNReal.toReal_mono hu.ne h
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mp hfin).1 (ENNReal.add_ne_top.mp hfin).2] at he
  exact he

private theorem oriented_le (u : C(Space, ℝ)) (hu : E u < ∞) (x y z : Space) (hx : u x ≤ u z) :
    (u x - u z)^2 ≤ ( (R x y + R y z) * (E u).toReal) := by
  by_cases ha : u x ≤ u y
  · by_cases hb : u y ≤ u z
    · let lo : C(Space, ℝ) := ⟨fun v ↦ min (u v) (u y), u.continuous.min continuous_const⟩
      let hi : C(Space, ℝ) := ⟨fun v ↦ max (u v) (u y), u.continuous.max continuous_const⟩
      have hSplit : E lo + E hi ≤ E u := GasketResistanceEnergySplit.split_le u (u y)
      have hL : E lo < ∞ := (le_self_add.trans hSplit).trans_lt hu
      have hH : E hi < ∞ := (le_add_self.trans hSplit).trans_lt hu
      have h1 := square_sub_le lo hL x y
      have h2 := square_sub_le hi hH y z
      change (min (u x) (u y) - min (u y) (u y)) ^ 2 ≤ _ at h1
      change (max (u y) (u y) - max (u z) (u y)) ^ 2 ≤ _ at h2
      rw [min_eq_left ha, min_self] at h1
      rw [max_self, max_eq_left hb] at h2
      have hxy : 0 ≤ R x y := ENNReal.toReal_nonneg
      have hyz : 0 ≤ R y z := ENNReal.toReal_nonneg
      have hsum := sum_split u hu (u y)
      have ha' : u y - u x ≤ Real.sqrt (R x y) * Real.sqrt (E lo).toReal := by
        apply (sq_le_sq₀ (sub_nonneg.mpr ha) (by positivity)).mp
        rw [mul_pow, Real.sq_sqrt hxy, Real.sq_sqrt ENNReal.toReal_nonneg]
        nlinarith only [h1]
      have hb' : u z - u y ≤ Real.sqrt (R y z) * Real.sqrt (E hi).toReal := by
        apply (sq_le_sq₀ (sub_nonneg.mpr hb) (by positivity)).mp
        rw [mul_pow, Real.sq_sqrt hyz, Real.sq_sqrt ENNReal.toReal_nonneg]
        nlinarith only [h2]
      calc
        _ = (u z - u x)^2 := by ring
        _ ≤ (Real.sqrt (R x y) * Real.sqrt (E lo).toReal +
            Real.sqrt (R y z) * Real.sqrt (E hi).toReal)^2 :=
          (sq_le_sq₀ (sub_nonneg.mpr hx) (by positivity)).mpr (by linarith)
        _ ≤ (R x y + R y z) * ((E lo).toReal + (E hi).toReal) := by
          have hCS (a b c e : ℝ) : (a*c + b*e)^2 ≤ (a^2+b^2)*(c^2+e^2) := by
            nlinarith only [sq_nonneg (a*e-b*c)]
          simpa only [Real.sq_sqrt hxy, Real.sq_sqrt hyz,
            Real.sq_sqrt (show 0 ≤ (E lo).toReal from ENNReal.toReal_nonneg),
            Real.sq_sqrt (show 0 ≤ (E hi).toReal from ENNReal.toReal_nonneg)] using
            hCS (Real.sqrt (R x y)) (Real.sqrt (R y z))
              (Real.sqrt (E lo).toReal) (Real.sqrt (E hi).toReal)
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum (add_nonneg hxy hyz)
    · have hxy : u z ≤ u y := le_of_lt (lt_of_not_ge hb)
      have hsq : (u z - u x)^2 ≤ (u y - u x)^2 :=
        (sq_le_sq₀ (sub_nonneg.mpr hx) (sub_nonneg.mpr ha)).mpr (sub_le_sub_right hxy _)
      have h := square_sub_le u hu x y
      calc
        _ ≤ (u x - u y)^2 := by nlinarith only [hsq]
        _ ≤ _ := h.trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)
  · have hya : u y ≤ u x := le_of_lt (lt_of_not_ge ha)
    have hsq : (u z - u x)^2 ≤ (u z - u y)^2 :=
      (sq_le_sq₀ (sub_nonneg.mpr hx) (sub_nonneg.mpr (hya.trans hx))).mpr (sub_le_sub_left hya _)
    have h := square_sub_le u hu y z
    calc
      _ ≤ (u y - u z)^2 := by nlinarith only [hsq]
      _ ≤ _ := h.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)

/-- The triangle inequality follows from splitting the actual energy at the
intermediate value and using the two original resistance bounds. -/
theorem triangle (x y z : Space) : R x z ≤ R x y + R y z := by
  have h : extended x z ≤ ENNReal.ofReal (R x y + R y z) := by
    unfold extended
    apply iSup_le
    intro u
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ (ENNReal.toReal_pos u.property.1.ne' u.property.2.ne)).mpr
    rcases le_total (u.val x) (u.val z) with h | h
    · exact oriented_le u.val u.property.2 x y z h
    · have he := oriented_le u.val u.property.2 z y x h
      rw [symm z y, symm y x, add_comm] at he
      nlinarith only [he]
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  have hn : 0 ≤ R x y + R y z := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  rw [ENNReal.toReal_ofReal hn] at ht
  exact ht

/-- The metric on the actual gasket carrier defined by its continuum resistance. -/
@[instance_reducible] def metric : MetricSpace Space where
  dist := R
  dist_self := self
  dist_comm := symm
  dist_triangle := triangle
  eq_of_dist_eq_zero := fun h ↦ by
    by_contra hn
    exact (pos_of_ne hn).ne' h

end BCCK.GasketResistanceMetric

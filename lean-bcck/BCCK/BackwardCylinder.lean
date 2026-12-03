module
public import BCCK.BoundedOscillation

/-! Actual closed backward cylinders and their literal real oscillations.
Nonpositive radius arguments collapse to radius zero to keep the radius map monotone. -/
@[expose] public section
open Set
noncomputable section
namespace BCCK.BackwardCylinder
variable {X : Type*} [PseudoMetricSpace X]

/-- Closed-top backward cylinder with the original power time scale. -/
def domain (dw t : ℝ) (z : X) (R : ℝ) : Set (ℝ × X) :=
  {q | t - (max 0 R)^dw ≤ q.1 ∧ q.1 ≤ t ∧ dist q.2 z ≤ max 0 R}

/-- The terminal center belongs to every cylinder, also at radius zero. -/
theorem center_mem (dw t : ℝ) (z : X) (R : ℝ) : (t,z) ∈ domain dw t z R := by
  refine ⟨?_, le_rfl, ?_⟩
  · exact sub_le_self _ (Real.rpow_nonneg (le_max_left _ _) _)
  · simpa only [dist_self] using le_max_left (0:ℝ) R

/-- Cylinder nonemptiness is literal and needs no ambient space assumption. -/
theorem nonempty (dw t : ℝ) (z : X) (R : ℝ) : (domain dw t z R).Nonempty :=
  ⟨(t,z), center_mem dw t z R⟩

/-- The original power time scale and spatial radius both respect inclusion. -/
theorem monotone (dw t : ℝ) (z : X) (hdw : 0 ≤ dw) :
    Monotone (domain dw t z) := by
  intro R S hRS q hq
  have hr : max 0 R ≤ max 0 S := max_le_max le_rfl hRS
  have hp := Real.rpow_le_rpow (le_max_left (0:ℝ) R) hr hdw
  exact ⟨by linarith [hq.1], hq.2.1, hq.2.2.trans hr⟩

/-- The literal supremum-minus-infimum oscillation on the actual cylinder. -/
def oscillation (u : ℝ × X → ℝ) (dw t : ℝ) (z : X) (R : ℝ) : ℝ :=
  BoundedOscillation.value u (domain dw t z R)

/-- Global pointwise bounds give genuine bounds on each actual image. -/
theorem bounded_image (u : ℝ × X → ℝ) (m M : ℝ) (hb : ∀ q, m ≤ u q ∧ u q ≤ M)
    (dw t : ℝ) (z : X) (R : ℝ) :
    BddBelow (u '' domain dw t z R) ∧ BddAbove (u '' domain dw t z R) :=
  BoundedOscillation.bounded u _ m M (fun q _ ↦ hb q)

/-- Actual cylinder oscillations are monotone in radius, with no continuity requirement. -/
theorem monotone_oscillation (u : ℝ × X → ℝ) (m M : ℝ)
    (hb : ∀ q, m ≤ u q ∧ u q ≤ M) (dw t : ℝ) (z : X) (hdw : 0 ≤ dw) :
    Monotone (oscillation u dw t z) := by
  intro R S hRS
  have hbounded := bounded_image u m M hb dw t z S
  exact BoundedOscillation.mono u (nonempty dw t z R)
    (monotone dw t z hdw hRS) hbounded.2 hbounded.1

/-- The actual oscillation is nonnegative. -/
theorem oscillation_nonneg (u : ℝ × X → ℝ) (m M : ℝ)
    (hb : ∀ q, m ≤ u q ∧ u q ≤ M) (dw t : ℝ) (z : X) (R : ℝ) :
    0 ≤ oscillation u dw t z R := by
  have hbounded := bounded_image u m M hb dw t z R
  exact sub_nonneg.mpr (csInf_le_csSup ((nonempty dw t z R).image u) hbounded.1 hbounded.2)

/-- Ordinary bounds on the original values control the actual initial amplitude. -/
theorem oscillation_le (u : ℝ × X → ℝ) (m M : ℝ)
    (hb : ∀ q, m ≤ u q ∧ u q ≤ M) (dw t : ℝ) (z : X) (R : ℝ) :
    oscillation u dw t z R ≤ M-m := by
  apply BoundedOscillation.le_of_pairs u _ (nonempty dw t z R)
  intro q _ v _
  rw [abs_le]
  constructor <;> linarith [(hb q).1, (hb q).2, (hb v).1, (hb v).2]

/-- Fixed-terminal spatial increments are controlled by the actual cylinder oscillation. -/
theorem terminal_pair (u : ℝ × X → ℝ) (m M : ℝ) (hb : ∀ q, m ≤ u q ∧ u q ≤ M)
    (dw t : ℝ) (z y : X) (R : ℝ) (hR : 0 ≤ R) (hy : dist y z ≤ R) :
    |u (t,z) - u (t,y)| ≤ oscillation u dw t z R := by
  have hbounded := bounded_image u m M hb dw t z R
  apply BoundedOscillation.pair_le u _ hbounded.2 hbounded.1 (center_mem dw t z R)
  refine ⟨sub_le_self _ (Real.rpow_nonneg (le_max_left _ _) _), le_rfl, ?_⟩
  simpa only [max_eq_right hR] using hy

end BCCK.BackwardCylinder

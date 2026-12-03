module

public import BCCK.CaloricWindowBounds
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Bounding a local essential supremum by one spatial time slice -/

@[expose] public section
open Filter Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace BCCK.CaloricSliceEssential
open CaloricWindowBounds

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- The actual quotient by spatial mass bounds the lower essential
extremum. The upper extremum then differs by at most the oscillation. -/
theorem eventually_le_average_add_osc (I : Set ℝ) (U : Set X) (u : ℝ × X → ℝ)
    (hb : Bounded (window μ I U) u) (q : ℝ) (hq : q ∈ I)
    (hfinite : μ U < ∞) (hpos : 0 < μ U)
    (hi : IntegrableOn (fun x ↦ u (q,x)) U μ) (A : ℝ)
    (hA : (∫ x in U, u (q,x) ∂μ) ≤ A) :
    ∀ᶠ z in window μ I U, u z ≤ A/(μ U).toReal + osc (window μ I U) u := by
  let G := window μ I U
  let m := G.liminf u
  have hμpos : 0 < (μ U).toReal := ENNReal.toReal_pos hpos.ne' hfinite.ne
  have hlow : ∀ᵐ x ∂μ.restrict U, m ≤ u (q,x) :=
    (eventually_window.mp (bounds_ae hb) q hq).mono fun _ h ↦ h.1
  have hInt := integral_mono_ae (integrableOn_const (C := m) hfinite.ne) hi hlow
  rw [integral_const,measureReal_restrict_apply_univ,smul_eq_mul] at hInt
  have hm : m ≤ A/(μ U).toReal := (le_div_iff₀ hμpos).mpr (by
    rw [mul_comm]
    exact hInt.trans hA)
  filter_upwards [bounds_ae hb] with z hz
  exact hz.2.trans (by
    change G.limsup u ≤ A/(μ U).toReal + (G.limsup u-m)
    linarith)

omit [MeasurableSpace X] in
/-- A bounded-above, nonnegative window has oscillation at most its upper extremum. -/
theorem osc_le_limsup {F : Filter (ℝ × X)} [NeBot F] {u : ℝ × X → ℝ} (hb : Bounded F u)
    (hpos : ∀ᶠ z in F, 0 ≤ u z) : osc F u ≤ F.limsup u := by
  have h := le_liminf_of_le hb.1.isCoboundedUnder_flip hpos
  exact sub_le_self _ h

end BCCK.CaloricSliceEssential

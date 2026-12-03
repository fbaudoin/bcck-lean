module

public import BCCK.CaloricCylinderPower
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # Iterating a killed-density oscillation estimate on the original cylinders -/

@[expose] public section
open Filter MeasureTheory Set
open scoped Topology
noncomputable section
namespace BCCK.CaloricOscillationIteration
open CaloricWindowBounds ParabolicHarnackCylinders

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  (μ : Measure X) (dw : ℝ) (hdw : 0 < dw)

include hdw in
/-- A fixed number of nested contractions gives any desired small
multiplicative factor, uniformly in the initial backward cylinder. -/
theorem scaled (cal : CaloricFamily X) (δ θ : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hθ : 0 ≤ θ)
    (hstep : ∀ t x R, 0 < R → ∀ u : ℝ × X → ℝ,
      cal.caloric (Ioo (t-R^dw) t) (Metric.ball x R) u →
      Bounded (backward μ dw t x R) u →
      osc (backward μ dw t x (δ*R)) u ≤ θ*osc (backward μ dw t x R) u)
    (t : ℝ) (x : X) (R : ℝ) (hR : 0 < R) (u : ℝ × X → ℝ)
    (hCal : cal.caloric (Ioo (t-R^dw) t) (Metric.ball x R) u)
    (hB : Bounded (backward μ dw t x R) u) (n : ℕ) :
    osc (backward μ dw t x (δ^n*R)) u ≤ θ^n * osc (backward μ dw t x R) u := by
  induction n with
  | zero => simp only [pow_zero,one_mul,le_refl]
  | succ n ih =>
    have hpos : 0 < δ^n*R := mul_pos (pow_pos hδ _) hR
    have hle : δ^n*R ≤ R := mul_le_of_le_one_left hR.le (pow_le_one₀ hδ.le hδ₁)
    have hs := hstep t x (δ^n*R) hpos u
      (CaloricCylinderPower.restrict_backward dw hdw cal t x hpos.le hle hCal)
      (bounded_mono (CaloricCylinderPower.backward_mono μ dw hdw t x hpos.le hle) hB)
    rw [show δ^(n+1)*R = δ*(δ^n*R) by rw [pow_succ]; ring]
    exact hs.trans ((mul_le_mul_of_nonneg_left ih hθ).trans_eq (by rw [pow_succ]; ring))

/-- The contraction power can be chosen before every cylinder, even after
accounting for the fixed volume loss between adjacent averaging scales. -/
theorem exists_absorbing_power (θ B : ℝ) (hθ : 0 < θ) (hθ₁ : θ < 1) :
    ∃ n : ℕ, 0 < θ^n ∧ θ^n ≤ 1 ∧ θ^n*B < 1 := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ₁).mul_const B
  rw [zero_mul] at h
  obtain ⟨n,hn⟩ := ((tendsto_order.mp h).2 1 zero_lt_one).exists
  exact ⟨n,pow_pos hθ _,pow_le_one₀ hθ.le hθ₁.le,hn⟩

end BCCK.CaloricOscillationIteration

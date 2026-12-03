module
public import BCCK.HeatProfileMinorization
public import BCCK.WhiteMildMean

/-! # The actual original reference profile is reached from every point and initial class -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace BCCK.HeatProfileSourceMinorization

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] (μ : Measure X)
  (p : ℝ → X → X → ℝ) (r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  (hm : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)

include hdw hc hC hl hu in
omit [MeasurableSpace X] in
/-- A single structural time gives an exact positive rank-one lower bound. -/
theorem product (σ : ℝ) (hσ : 0 < σ) (o : X) :
    ∃ L > 1, ∃ m > 0, ∀ z y, m*p σ o z*p σ o y ≤ p L z y := by
  have hq : 0 < 1/(dw-1) := one_div_pos.mpr (sub_pos.mpr hdw)
  have he : 1 ≤ dw*(1/(dw-1)) := by
    have h := sub_pos.mpr hdw
    rw [← mul_div_assoc,mul_one]
    exact (le_div_iff₀ h).mpr (by linarith)
  exact HeatProfileMinorization.exists_product_minorization p r dw (1/(dw-1))
    c C hq he hc hC hl hu σ hσ o

include hdw hc hC hl hu in
omit [MeasurableSpace X] in
/-- Every fixed point's later heat row dominates the same original reference heat profile. -/
theorem row (σ : ℝ) (hσ : 0 < σ) (o : X) :
    ∃ L > 1, ∀ x : X, ∃ m > 0, ∀ y, m*p σ o y ≤ p L x y := by
  obtain ⟨L,hL,a,ha,hLower⟩ := product p r dw c C hdw hc hC hl hu σ hσ o
  refine ⟨L,hL,?_⟩
  intro x
  have hp : 0 < p σ o x := (mul_pos (mul_pos hc (Real.rpow_pos_of_pos hσ _))
    (Real.exp_pos _)).trans_le (hl σ hσ o x)
  exact ⟨a*p σ o x,mul_pos ha hp,hLower x⟩

include hdw hc hC hl hu hm in
/-- The later heat evolution of every bounded nonzero nonnegative original class
dominates a positive multiple of the same reference profile. -/
theorem initial (σ : ℝ) (hσ : 0 < σ) (o : X) (f : X → ℝ)
    (hb : MemLp f ⊤ μ) (h₀ : 0 ≤ᵐ[μ] f) (hne : ¬ f =ᵐ[μ] 0) :
    ∃ L > 1, ∃ m > 0, ∀ x, m*p σ o x ≤ HeatInitialProfile.value μ p f L x := by
  obtain ⟨L,hL,a,ha,hLower⟩ := product p r dw c C hdw hc hC hl hu σ hσ o
  have hp (t : ℝ) (ht : 0 < t) (x y : X) : 0 < p t x y :=
    (mul_pos (mul_pos hc (Real.rpow_pos_of_pos ht _)) (Real.exp_pos _)).trans_le (hl t ht x y)
  let A := HeatInitialProfile.value μ p f σ o
  have hA : 0 < A := WhiteMildMean.heat_mean_pos μ p hm hp f hb h₀ hne σ hσ o
  refine ⟨L,hL,a*A,mul_pos ha hA,?_⟩
  intro x
  have hL0 := zero_lt_one.trans hL
  have hI := HeatInitialProfile.integrable μ p hm f hb σ hσ o
  have hJ := HeatInitialProfile.integrable μ p hm f hb L hL0 x
  have hh := integral_mono_ae (hI.const_mul (a*p σ o x)) hJ (by
    filter_upwards [h₀] with y hy
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hLower x y) hy)
  rw [integral_const_mul] at hh
  simp only [HeatInitialProfile.value,ite_eq_left hL0,HeatSpatialSmoothing.average]
  have he : A = ∫ y, p σ o y*f y ∂μ := by
    simp only [A,HeatInitialProfile.value,ite_eq_left hσ,HeatSpatialSmoothing.average]
  rw [show a*A*p σ o x = (a*p σ o x)*A by ring,he]
  exact hh
end BCCK.HeatProfileSourceMinorization

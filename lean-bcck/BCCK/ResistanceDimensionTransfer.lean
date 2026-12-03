module

public import BCCK.AhlforsHausdorffDimension

/-! # Hausdorff dimension under a power comparison of the two actual metrics -/

@[expose] public section

open Set
open scoped ENNReal NNReal

noncomputable section

namespace BCCK.ResistanceDimensionTransfer

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  (e : X ≃ Y) (θ c C : ℝ≥0) (hθ : 0 < θ) (hc : 0 < c)
  (hl : ∀ x y : X, (c : ℝ) * dist x y ^ (θ : ℝ) ≤ dist (e x) (e y))
  (hu : ∀ x y : X, dist (e x) (e y) ≤ (C : ℝ) * dist x y ^ (θ : ℝ))

private theorem holder_of_dist {A B : Type*} [MetricSpace A] [MetricSpace B]
    {K p : ℝ≥0} {f : A → B}
    (h : ∀ x y : A, dist (f x) (f y) ≤ (K : ℝ) * dist x y ^ (p : ℝ)) :
    HolderWith K p f := by
  intro x y
  have he := ENNReal.ofReal_le_ofReal (h x y)
  rw [← edist_dist, ENNReal.ofReal_mul K.coe_nonneg,
    ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg p.coe_nonneg,
    ← edist_dist] at he
  exact he

include hu in
theorem holder_forward : HolderWith C θ e :=
  holder_of_dist hu

include hθ hc hl in
theorem holder_inverse : HolderWith (c⁻¹ ^ (↑θ⁻¹ : ℝ)) θ⁻¹ e.symm := by
  apply holder_of_dist
  intro x y
  have hl' := hl (e.symm x) (e.symm y)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hl'
  have hc' : 0 < (c : ℝ) := hc
  have hθ' : 0 < (θ : ℝ) := hθ
  have hd : dist (e.symm x) (e.symm y) ^ (θ : ℝ) ≤ dist x y / (c : ℝ) :=
    (le_div_iff₀ hc').mpr ((mul_comm _ _).le.trans hl')
  have hp := Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg _) hd
    (inv_nonneg.mpr hθ'.le)
  rw [← Real.rpow_mul dist_nonneg, mul_inv_cancel₀ hθ'.ne', Real.rpow_one,
    div_eq_mul_inv, Real.mul_rpow dist_nonneg (inv_nonneg.mpr hc'.le)] at hp
  simpa only [NNReal.coe_rpow, NNReal.coe_inv, mul_comm] using hp

include hθ hc hl hu in
/-- A two-sided power comparison transfers the exact Hausdorff dimension. -/
theorem dimH_univ_eq :
    dimH (univ : Set Y) = dimH (univ : Set X) / (θ : ℝ≥0∞) := by
  have he : range e = (univ : Set Y) := e.surjective.range_eq
  have her : range e.symm = (univ : Set X) := e.symm.surjective.range_eq
  have hupper := (holder_forward e θ C hu).dimH_range_le hθ
  have hlower := (holder_inverse e θ c hθ hc hl).dimH_range_le (inv_pos.mpr hθ)
  rw [he] at hupper
  rw [her, ENNReal.coe_inv hθ.ne', div_eq_mul_inv, inv_inv] at hlower
  exact le_antisymm hupper ((ENNReal.div_le_iff_le_mul
    (Or.inl (ENNReal.coe_pos.mpr hθ).ne') (Or.inl ENNReal.coe_ne_top)).mpr hlower)

variable [MeasurableSpace X] [BorelSpace X] (μ : MeasureTheory.Measure X)
  (d : ℝ≥0) (hd : 0 < d) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
  (hlo : ∀ x : X, ∀ r > 0, ENNReal.ofReal (a * r ^ (d : ℝ)) ≤ μ (Metric.ball x r))
  (hhi : ∀ x : X, ∀ r > 0, μ (Metric.ball x r) ≤ ENNReal.ofReal (b * r ^ (d : ℝ)))

include hθ hc hl hu hd ha hb hlo hhi in
/-- For an Ahlfors source metric the target dimension is its Ahlfors exponent
divided by the power in the two-metric comparison. -/
theorem dimH_univ_eq_Ahlfors (o : X) :
    dimH (univ : Set Y) = (d / θ : ℝ≥0) := by
  rw [dimH_univ_eq e θ c C hθ hc hl hu,
    AhlforsHausdorffDimension.dimH_univ μ d hd a b ha hb hlo hhi o,
    ENNReal.coe_div hθ.ne']

end BCCK.ResistanceDimensionTransfer

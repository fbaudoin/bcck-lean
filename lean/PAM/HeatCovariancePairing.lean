module

public import PAM.L2Pairing
public import PAM.HeatCovarianceSource

/-!
# Conditional L² pairing values for the original heat source

The L² summands and their component product-integral identities are supplied.
They are not constructed from stochastic integrals. Unconditional L² convergence
then supplies the signed scalar series required by the fixed-sign source bridge,
including its value and genuine product integrability. No covariance column bound
is assumed. The final theorem explicitly requires cancellation of the deterministic
remainder when identifying the pairing of the full field.
-/

@[expose] public section

open MeasureTheory Set
open scoped Classical BigOperators

namespace PAM.LocallyFiniteGraph.WeightedGraph

noncomputable section

variable {V Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]
  (G : WeightedGraph V)

omit [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] in
/-- Actual unconditional L² convergence and the supplied component pairing identities
identify the unconditional scalar heat-source series and its value. The identities
contain the stochastic cross calculation and mean identification as explicit inputs. -/
theorem hasSum_heatCovarianceSource_of_l2_hasSum
    (f : G.Bounded) (β : ℝ) (c : V → ℝ) (t : ℝ) (x : V)
    (X : V → Lp ℝ 2 μ) (S Z : Lp ℝ 2 μ) (hsum : HasSum X S)
    (hcomponent : ∀ y, (∫ ω, X y ω * Z ω ∂μ) =
      ∫ s in (0 : ℝ)..t, G.heatTransitionKernel (t-s) x y *
        G.heatCovarianceSource f β c s y) :
    HasSum (fun y ↦ ∫ s in (0 : ℝ)..t,
      G.heatTransitionKernel (t-s) x y * G.heatCovarianceSource f β c s y)
      (∫ ω, S ω * Z ω ∂μ) :=
  PAM.L2Pairing.hasSum_integral_mul_of_component X S Z _ hsum hcomponent

/-- The conditional scalar series gives genuine counting-times-time integrability
for nonnegative real physical initial data, even for unbounded signed columns. -/
theorem integrable_heatCovarianceSource_of_l2_hasSum
    (f : G.Bounded) (hf : ∀ y, (f y).im = 0 ∧ 0 ≤ (f y).re)
    (β : ℝ) (c : V → ℝ) (t : ℝ) (ht : 0 ≤ t) (x : V)
    (X : V → Lp ℝ 2 μ) (S Z : Lp ℝ 2 μ) (hsum : HasSum X S)
    (hcomponent : ∀ y, (∫ ω, X y ω * Z ω ∂μ) =
      ∫ s in (0 : ℝ)..t, G.heatTransitionKernel (t-s) x y *
        G.heatCovarianceSource f β c s y) :
    Integrable (fun p : V × ℝ ↦ G.heatTransitionKernel (t-p.2) x p.1 *
      G.heatCovarianceSource f β c p.2 p.1)
      (Measure.count.prod (volume.restrict (Ioc 0 t))) :=
  G.integrable_heatCovarianceSource_of_summable f hf β c t ht x
    (G.hasSum_heatCovarianceSource_of_l2_hasSum f β c t x X S Z hsum hcomponent).summable

/-- The sum of the time integrals of absolute values is finite, with no assumed
absolute convergence and no replacement of finite-set convergence by an enumeration. -/
theorem summable_heatCovarianceSource_integral_norm_of_l2_hasSum
    (f : G.Bounded) (hf : ∀ y, (f y).im = 0 ∧ 0 ≤ (f y).re)
    (β : ℝ) (c : V → ℝ) (t : ℝ) (ht : 0 ≤ t) (x : V)
    (X : V → Lp ℝ 2 μ) (S Z : Lp ℝ 2 μ) (hsum : HasSum X S)
    (hcomponent : ∀ y, (∫ ω, X y ω * Z ω ∂μ) =
      ∫ s in (0 : ℝ)..t, G.heatTransitionKernel (t-s) x y *
        G.heatCovarianceSource f β c s y) :
    Summable (fun y ↦ ∫ s in (0 : ℝ)..t,
      ‖G.heatTransitionKernel (t-s) x y * G.heatCovarianceSource f β c s y‖) :=
  G.summable_heatSource_integral_norm _ t ht x
    (G.integrable_heatCovarianceSource_of_l2_hasSum f hf β c t ht x X S Z hsum hcomponent)

/-- The product-integral convolution is exactly the supplied L² limit's raw pairing.
No centering, covariance identity, or stochastic interpretation is inferred. -/
theorem heatSourceConvolution_eq_pairing_of_l2_hasSum
    (f : G.Bounded) (hf : ∀ y, (f y).im = 0 ∧ 0 ≤ (f y).re)
    (β : ℝ) (c : V → ℝ) (t : ℝ) (ht : 0 ≤ t) (x : V)
    (X : V → Lp ℝ 2 μ) (S Z : Lp ℝ 2 μ) (hsum : HasSum X S)
    (hcomponent : ∀ y, (∫ ω, X y ω * Z ω ∂μ) =
      ∫ s in (0 : ℝ)..t, G.heatTransitionKernel (t-s) x y *
        G.heatCovarianceSource f β c s y) :
    G.heatSourceConvolution (G.heatCovarianceSource f β c) t x =
      ∫ ω, S ω * Z ω ∂μ :=
  G.heatSourceConvolution_heatCovarianceSource_eq_of_hasSum f hf β c t ht x _
    (G.hasSum_heatCovarianceSource_of_l2_hasSum f β c t x X S Z hsum hcomponent)

/-- Conditional time-integral representation of the raw pairing, with all exchanges
justified by the proved product integrability. This is not a stochastic Duhamel theorem. -/
theorem pairing_eq_integral_tsum_heatCovarianceSource_of_l2_hasSum
    (f : G.Bounded) (hf : ∀ y, (f y).im = 0 ∧ 0 ≤ (f y).re)
    (β : ℝ) (c : V → ℝ) (t : ℝ) (ht : 0 ≤ t) (x : V)
    (X : V → Lp ℝ 2 μ) (S Z : Lp ℝ 2 μ) (hsum : HasSum X S)
    (hcomponent : ∀ y, (∫ ω, X y ω * Z ω ∂μ) =
      ∫ s in (0 : ℝ)..t, G.heatTransitionKernel (t-s) x y *
        G.heatCovarianceSource f β c s y) :
    (∫ ω, S ω * Z ω ∂μ) = ∫ s in (0 : ℝ)..t,
      ∑' y, G.heatTransitionKernel (t-s) x y * G.heatCovarianceSource f β c s y := by
  rw [← G.heatSourceConvolution_eq_pairing_of_l2_hasSum f hf β c t ht x X S Z
    hsum hcomponent]
  exact G.heatSourceConvolution_eq_integral_tsum _ t ht x
    (G.integrable_heatCovarianceSource_of_l2_hasSum f hf β c t ht x X S Z hsum hcomponent)

/-- Pairings of a supplied full field satisfy the original finite-row integral
 equation at every earlier time. The L² series sums to `U-D`; cancellation of
 `D` and all component identities must be supplied throughout the time interval.
 The generator term is genuinely integrable. No process law is assumed or proved. -/
theorem pairing_heatCovarianceSource_integral_equation_of_l2_hasSum
    (f : G.Bounded) (hf : ∀ y, (f y).im = 0 ∧ 0 ≤ (f y).re)
    (β : ℝ) (c : V → ℝ) (T r : ℝ) (hr : 0 ≤ r) (hrT : r ≤ T)
    (X : ℝ → V → V → Lp ℝ 2 μ) (U D : ℝ → V → Lp ℝ 2 μ)
    (Z : ℝ → Lp ℝ 2 μ)
    (hsum : ∀ t ∈ Icc 0 T, ∀ x, HasSum (X t x) (U t x - D t x))
    (hcomponent : ∀ t ∈ Icc 0 T, ∀ x y, (∫ ω, X t x y ω * Z t ω ∂μ) =
      ∫ s in (0 : ℝ)..t, G.heatTransitionKernel (t-s) x y *
        G.heatCovarianceSource f β c s y)
    (hzero : ∀ t ∈ Icc 0 T, ∀ x, (∫ ω, D t x ω * Z t ω ∂μ) = 0) (x : V) :
    IntervalIntegrable (fun s ↦
      (∑ y ∈ G.neighbors x, G.transition x y * (∫ ω, U s y ω * Z s ω ∂μ)) -
        (∫ ω, U s x ω * Z s ω ∂μ)) volume 0 r ∧
    (∫ ω, U r x ω * Z r ω ∂μ) =
      (∫ s in (0 : ℝ)..r, G.heatCovarianceSource f β c s x) +
      ∫ s in (0 : ℝ)..r,
        (∑ y ∈ G.neighbors x, G.transition x y * (∫ ω, U s y ω * Z s ω ∂μ)) -
          (∫ ω, U s x ω * Z s ω ∂μ) := by
  let h := G.heatCovarianceSource f β c
  have hh : ∀ y, Measurable (fun s ↦ h s y) :=
    fun y ↦ (G.continuous_heatCovarianceSource f β c y).measurable
  have hscalar (t : ℝ) (ht : t ∈ Icc 0 T) (y : V) :
      HasSum (fun z ↦ ∫ s in (0 : ℝ)..t,
        G.heatTransitionKernel (t-s) y z * h s z)
        (∫ ω, U t y ω * Z t ω ∂μ) :=
    PAM.L2Pairing.hasSum_integral_mul_of_component_sub (X t y) (U t y) (D t y)
      (Z t) _ (hsum t ht y) (hcomponent t ht y) (hzero t ht y)
  have heq (t : ℝ) (ht : t ∈ Icc 0 T) (y : V) :
      G.heatSourceConvolution h t y = ∫ ω, U t y ω * Z t ω ∂μ :=
    G.heatSourceConvolution_heatCovarianceSource_eq_of_hasSum f hf β c t ht.1 y _
      (hscalar t ht y)
  have hterminal (y : V) : Integrable (fun p : V × ℝ ↦
      G.heatTransitionKernel (r-p.2) y p.1 * h p.2 p.1)
      (Measure.count.prod (volume.restrict (Ioc 0 r))) :=
    G.integrable_heatCovarianceSource_of_summable f hf β c r hr y
      (hscalar r ⟨hr, hrT⟩ y).summable
  have hrow (s : ℝ) (hs : s ∈ Icc 0 r) :
      (∑ y ∈ G.neighbors x, G.transition x y * G.heatSourceConvolution h s y) -
        G.heatSourceConvolution h s x =
      (∑ y ∈ G.neighbors x, G.transition x y * (∫ ω, U s y ω * Z s ω ∂μ)) -
        (∫ ω, U s x ω * Z s ω ∂μ) := by
    simp_rw [heq s ⟨hs.1, hs.2.trans hrT⟩]
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mpr
    apply (G.integrable_heatSourceConvolution_generator h hh r hterminal x).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hrow s ⟨hs.1.le, hs.2⟩
  · rw [← heq r ⟨hr, hrT⟩ x]
    rw [G.heatCovarianceSource_integral_equation f hf β c r r hr le_rfl
      (fun y ↦ (hscalar r ⟨hr, hrT⟩ y).summable) x]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    exact hrow s (by simpa only [uIcc_of_le hr] using hs)

end

end PAM.LocallyFiniteGraph.WeightedGraph

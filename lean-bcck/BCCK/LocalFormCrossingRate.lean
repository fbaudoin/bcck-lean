module
public import BCCK.SemigroupPolarizedEnergyLimit
public import BCCK.SourceDirichletFormLocality

/-! # Strong locality makes the off-support transition pairing sublinear in time -/

@[expose] public section
open Filter MeasureTheory Set
open scoped Topology NNReal ENNReal InnerProductSpace
noncomputable section

namespace BCCK.LocalFormCrossingRate
open SourceDirichletFormContract

variable {X V : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [HereditarilyLindelofSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (μ : Measure X) (j : V →L[ℝ] Lp ℝ 2 μ) (hj : Function.Injective j)
  (T : ℝ≥0 → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
  (hc : ∀ f, Continuous (fun t : ℝ≥0 ↦ T t f))
  (hcon : ∀ t f, ‖T t f‖ ≤ ‖f‖)
  (hsym : ∀ t f g, inner ℝ (T t f) g = inner ℝ f (T t g))
  (hadd : ∀ t s, (T t).comp (T s) = T (t+s))
  (hzero : T 0 = ContinuousLinearMap.id ℝ (Lp ℝ 2 μ))
  (hassoc : ∀ f a : Lp ℝ 2 μ, SemigroupGeneratorGraph.HasRightDerivative T f a ↔
    ClosedFormAssociation.WeakGraph j f a)
  (hlocal : StronglyLocal μ j)

include hj hc hcon hsym hadd hzero hassoc hlocal in
/-- The pairing of the two actual compactly supported form vectors across one
heat step is little-oh of the length of that step. -/
theorem tendsto_zero (u v : V) (hu : IsCompact (support μ (j u)))
    (hv : IsCompact (support μ (j v))) (huv : Disjoint (support μ (j u)) (support μ (j v))) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * inner ℝ (j u) (T t.toNNReal (j v)))
      (𝓝[>] 0) (𝓝 0) := by
  have hz : inner ℝ (j u) (j v) = 0 := by
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_zero_off_support μ (j u), ae_zero_off_support μ (j v)] with x hx hy
    change (j v x) * (j u x) = 0
    by_cases hxU : x ∈ support μ (j u)
    · rw [hy (fun hxV ↦ Set.disjoint_left.mp huv hxU hxV), zero_mul]
    · rw [hx hxU, mul_zero]
  have he := SourceDirichletFormLocality.local_of_strong μ j hlocal u v hu hv huv
  have h := (SemigroupPolarizedEnergyLimit.given_tendsto_pairing T hc hcon hsym hadd hzero
    j hj hassoc u v).neg
  rw [he, neg_zero] at h
  convert h using 1
  ext t
  rw [SemigroupEnergyLimit.pairing, inner_smul_right, inner_sub_right, hz, zero_sub, mul_neg, neg_neg]
  rfl

end BCCK.LocalFormCrossingRate

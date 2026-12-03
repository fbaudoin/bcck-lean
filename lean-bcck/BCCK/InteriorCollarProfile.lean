module
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.Basic

/-! # Genuine compact interior gaps and exact source exit-error decay

Compactness inside the actual open ball supplies a positive uniform gap.
Every real power is dominated by its positive-gap exponential, including the
exact original source exit profile divided by time. These are geometric and
scalar facts; they assert no energy support or canonical part-domain identity.
-/

@[expose] public section
open Filter
open scoped Topology
namespace BCCK.InteriorCollarProfile
/-- Every real power is dominated by the genuine positive-gap exponential. -/
theorem tendsto_power_exp (a b q : ℝ) (hb : 0 < b) (hq : 0 < q) :
    Tendsto (fun t : ℝ ↦ t^a * Real.exp (-b*t^(-q))) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-a/q) b hb).comp
    (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hq))
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change (t^(-q))^(-a/q) * Real.exp (-b*t^(-q)) = _
  rw [← Real.rpow_mul (le_of_lt ht)]
  congr 2
  field_simp

/-- The exact source exit-error profile divided by time tends to zero. -/
theorem tendsto_gap_profile_div (K δ dw r c q : ℝ)
    (hδ : 0 < δ) (hc : 0 < c) (hq : 0 < q) :
    Tendsto (fun t : ℝ ↦
      (K*δ^(-(dw*r))*Real.exp (-(c/2)*(δ^dw/t)^q))/t) (𝓝[>] 0) (𝓝 0) := by
  have hb : 0 < (c/2)*(δ^dw)^q := by positivity
  have h := (tendsto_power_exp (-1) ((c/2)*(δ^dw)^q) q hb hq).const_mul
    (K*δ^(-(dw*r)))
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have he : -(c/2)*(δ^dw/t)^q = -((c/2)*(δ^dw)^q)*t^(-q) := by
    rw [Real.div_rpow (Real.rpow_pos_of_pos hδ dw).le (le_of_lt ht),
      Real.rpow_neg (le_of_lt ht)]
    ring
  rw [he,Real.rpow_neg_one]
  ring

open Set
variable {X : Type*} [MetricSpace X]
/-- Genuine compact interior support supplies a uniform positive boundary gap. -/
theorem exists_gap {K : Set X} (hK : IsCompact K) (z : X) (R : ℝ)
    (hsub : K ⊆ Metric.ball z R) :
    ∃ δ > 0, ∀ x ∈ K, δ ≤ R-dist x z := by
  by_cases hne : K.Nonempty
  · obtain ⟨v,hv,hm⟩ := hK.exists_isMaxOn hne
      (continuous_id.dist continuous_const).continuousOn
    refine ⟨R-dist v z,sub_pos.mpr (hsub hv),fun x hx ↦ ?_⟩
    exact sub_le_sub_left (hm hx) R
  · exact ⟨1,zero_lt_one,fun x hx ↦ False.elim (hne ⟨x,hx⟩)⟩
end BCCK.InteriorCollarProfile

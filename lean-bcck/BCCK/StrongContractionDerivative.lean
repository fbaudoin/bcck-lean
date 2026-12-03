module
public import BCCK.StrongContractionSemigroup

/-! # The actual strong derivative on the convergence core -/

@[expose] public section
open Set Filter
open scoped NNReal Topology
noncomputable section

namespace BCCK.StrongContractionLimit.Approximation
open ContractiveOperatorExponential ContractiveExponentialComparison

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  (A : Approximation H)

theorem stage_derivative_error (f a : H) (h : Tendsto (fun n ↦ A.generator n f) atTop (𝓝 a))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ τ : ℝ≥0, 0 < τ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ s : ℝ≥0, s ≤ τ →
      ‖A.stages n s (A.generator n f)-a‖ ≤ ε := by
  have hc := (A.continuous_orbit a).continuousAt (x := 0)
  obtain ⟨r,hr,hC⟩ := Metric.continuousAt_iff.mp hc (ε/3) (by positivity)
  let τ : ℝ≥0 := ⟨r/2,(half_pos hr).le⟩
  obtain ⟨N,hN⟩ := A.uniform_limit a τ (ε/3) (by positivity)
  obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp h (ε/3) (by positivity)
  refine ⟨τ,half_pos hr,max N M,fun n hn s hs ↦ ?_⟩
  have hdist : dist s (0:ℝ≥0) < r := by
    change dist (s:ℝ) (0:ℝ) < r
    rw [Real.dist_eq,sub_zero]
    rw [abs_of_nonneg (show 0 ≤ (s:ℝ) from s.property)]
    exact (show (s:ℝ) ≤ r/2 from hs).trans_lt (by linarith)
  have he := hC hdist
  rw [A.operator_zero,one_apply_eq_self] at he
  have hl := (A.stages_dist n s (A.generator n f) a).trans_lt (hM n ((le_max_right N M).trans hn))
  have hm := hN n ((le_max_left N M).trans hn) s hs
  have htri := (dist_triangle (A.stages n s (A.generator n f)) (A.stages n s a) a).trans
    (add_le_add le_rfl (dist_triangle (A.stages n s a) (A.operator s a) a))
  rw [← dist_eq_norm]
  linarith

theorem linear_approximation (f a : H) (h : Tendsto (fun n ↦ A.generator n f) atTop (𝓝 a))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ τ : ℝ≥0, 0 < τ ∧ ∀ t : ℝ≥0, t ≤ τ →
      ‖A.operator t f-f-(t:ℝ) • a‖ ≤ ε*t := by
  obtain ⟨τ,hτ,N,hN⟩ := A.stage_derivative_error f a h ε hε
  refine ⟨τ,hτ,fun t ht ↦ ?_⟩
  have happrox (n : ℕ) (hn : N ≤ n) : ‖A.stages n t f-f-(t:ℝ) • a‖ ≤ ε*t := by
    let g (r : ℝ) := evolution (A.generator n) r f - f - r • a
    have hder (r : ℝ) : HasDerivAt g (evolution (A.generator n) r (A.generator n f)-a) r := by
      have hh := ((orbit_deriv (A.generator n) r f).sub (hasDerivAt_const r f)).sub
        ((hasDerivAt_id r).smul_const a)
      change HasDerivAt g (evolution (A.generator n) r (A.generator n f) - 0 - (1:ℝ) • a) r at hh
      simpa only [sub_zero,one_smul] using hh
    have hmean := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Icc 0 (t:ℝ)) (f := g)
      (fun r _ ↦ (hder r).hasDerivWithinAt)
      (fun r hr ↦ hN n hn ⟨r,hr.1⟩ (le_trans (show (⟨r,hr.1⟩ : ℝ≥0) ≤ t from hr.2) ht))
      (convex_Icc 0 (t:ℝ)) ⟨le_rfl,t.property⟩ ⟨t.property,le_rfl⟩
    simpa only [g,stages,evolution_zero,one_apply_eq_self,sub_self,zero_smul,
      sub_zero,Real.norm_eq_abs,abs_of_nonneg t.property] using! hmean
  have htend := (((A.tendsto_limit t f).sub_const f).sub_const ((t:ℝ) • a)).norm
  exact le_of_tendsto htend (eventually_atTop.mpr ⟨N,happrox⟩)

/-- The right derivative is the actual strong limit of the bounded generators on the core. -/
theorem right_derivative (f a : H) (h : Tendsto (fun n ↦ A.generator n f) atTop (𝓝 a)) :
    HasDerivWithinAt (fun t : ℝ ↦ A.operator t.toNNReal f) a (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨τ,hτ,hb⟩ := A.linear_approximation f a h ε hε
  have hI : Iio (τ:ℝ) ∈ 𝓝 (0:ℝ) := Iio_mem_nhds hτ
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hI,
    self_mem_nhdsWithin (s := Ici (0:ℝ))] with t ht ht0
  have hnon : 0 ≤ t := ht0
  have hle : t.toNNReal ≤ τ := by
    change (t.toNNReal:ℝ) ≤ τ
    rw [Real.coe_toNNReal _ hnon]
    exact ht.le
  have h := hb t.toNNReal hle
  rw [Real.coe_toNNReal _ hnon] at h
  simpa only [Real.toNNReal_zero,A.operator_zero,one_apply_eq_self,sub_zero,Real.norm_eq_abs,
    abs_of_nonneg hnon] using h

end BCCK.StrongContractionLimit.Approximation

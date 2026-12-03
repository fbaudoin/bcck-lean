module
public import BCCK.DyadicPathLaw
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Every evaluation marginal from weak continuity of the original transition rows -/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
noncomputable section

namespace BCCK.DyadicPathMarginals
open DyadicGridLaw DyadicClockApproximation DyadicPathLaw

theorem tendsto_projected_clock (t : ℝ≥0) :
    Tendsto (fun n ↦ clock n (index n t)) atTop (𝓝 t) := by
  have hmesh : Tendsto (fun n ↦ (mesh n : ℝ)) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ ↦ (1/2 : ℝ)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [mesh, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using h
  have hdist (n : ℕ) : dist (clock n (index n t)) t < (mesh n : ℝ) := by
    have hmul : 0 < (2 : ℝ)^n := by positivity
    have h1 := mul_le_mul_of_nonneg_right (of_index n t) (inv_nonneg.mpr hmul.le)
    have h2 := mul_lt_mul_of_pos_right (lt_index_add_one n t) (inv_pos.mpr hmul)
    rw [mul_assoc, mul_inv_cancel₀ hmul.ne', mul_one] at h1
    rw [mul_assoc, mul_inv_cancel₀ hmul.ne', mul_one, add_mul, one_mul] at h2
    change dist (clock n (index n t) : ℝ) (t : ℝ) < (mesh n : ℝ)
    simp only [clock, NNReal.coe_mul, NNReal.coe_natCast, coe_mesh, Real.dist_eq]
    rw [abs_of_nonpos (sub_nonpos.mpr h1), neg_sub]
    linarith
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hε' := (tendsto_order.mp hmesh).2 ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp hε'
  exact ⟨N,fun n hn ↦ (hdist n).trans (hN n hn)⟩

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The evaluation marginals of any probability on continuous paths vary weakly continuously. -/
theorem continuous_evalLaw (P : ProbabilityMeasure C(ℝ≥0,X)) :
    Continuous (fun t : ℝ≥0 ↦ P.map (fun f : C(ℝ≥0,X) ↦ f t)) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro g
  apply continuous_iff_continuousAt.mpr
  intro t
  have h (s : ℝ≥0) :
      ∫ y, g y ∂(P.map (fun a : C(ℝ≥0,X) ↦ a s) : Measure X) =
        ∫ a, g (a s) ∂(P : Measure C(ℝ≥0,X)) := by
    rw [show (P.map (fun a : C(ℝ≥0,X) ↦ a s) : Measure X) =
      (P : Measure C(ℝ≥0,X)).map (fun a ↦ a s) from rfl]
    exact integral_map (ContinuousMap.measurable_eval s).aemeasurable
      g.continuous.measurable.aestronglyMeasurable
  simpa only [ContinuousAt, h, Function.comp_def] using
    (tendsto_integral_filter_of_dominated_convergence
      (μ := (P : Measure C(ℝ≥0,X))) (l := 𝓝 t) (fun _ ↦ ‖g‖)
      (Eventually.of_forall fun s ↦
        (g.continuous.measurable.comp (ContinuousMap.measurable_eval s)).aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ Eventually.of_forall fun a ↦ g.norm_coe_le_norm (a s))
      (integrable_const _)
      (Eventually.of_forall fun a ↦ g.continuous.continuousAt.tendsto.comp
        a.continuous.continuousAt.tendsto))

/-- Agreement of a continuous-path law with the original dyadic rows extends to all times
when those original rows are weakly continuous in time. -/
theorem map_eval_eq_of_weakContinuity (P : ProbabilityMeasure C(ℝ≥0,X))
    (T : ℝ≥0 → ProbabilityMeasure X) (hT : ContinuousOn T (Ioi 0))
    (heq : ∀ t : Time, (P.map (fun a : C(ℝ≥0,X) ↦ a t.val) : Measure X) = T t.val)
    (t : ℝ≥0) : (P.map (fun a : C(ℝ≥0,X) ↦ a t) : Measure X) = T t := by
  by_cases hpos : 0 < t
  · have hTpos : ContinuousAt T t :=
      (hT t hpos).continuousAt (Ioi_mem_nhds hpos)
    have hclock := tendsto_projected_clock t
    have hp := (continuous_evalLaw P).continuousAt.tendsto.comp hclock
    have ht := hTpos.tendsto.comp hclock
    have he (n : ℕ) : P.map (fun a : C(ℝ≥0,X) ↦ a (clock n (index n t))) =
        T (clock n (index n t)) :=
      ProbabilityMeasure.toMeasure_injective (heq (time n (index n t)))
    change Tendsto (fun n ↦ P.map (fun a : C(ℝ≥0,X) ↦ a (clock n (index n t)))) atTop _ at hp
    simp_rw [he] at hp
    exact congrArg (fun p : ProbabilityMeasure X ↦ (p : Measure X)) (tendsto_nhds_unique hp ht)
  · have ht : t = 0 := le_antisymm (le_of_not_gt hpos) zero_le
    subst t
    simpa [time, clock] using heq (time 0 0)

variable [SecondCountableTopology X] [StandardBorelSpace X] [Nonempty X] [CompleteSpace X]

/-- A state-uniform dyadic step moment bound and weakly continuous positive-time
rows give a measurable continuous path probability with every original transition marginal. -/
theorem exists_full_pathLaw_of_rows (T : ℝ≥0 → Kernel X X) [∀ t, IsMarkovKernel (T t)]
    (hzero : T 0 = Kernel.id) (hcomp : ∀ s t, T t ∘ₖ T s = T (s+t))
    (x : X) {p q : ℝ} (hp : 0 < p) (hq : 1 < q) (C : ℝ≥0)
    (hrow : ∀ n (y : X), ∫⁻ z, edist y z^p ∂T (mesh n) y ≤
      (C : ℝ≥0∞)*(mesh n : ℝ≥0∞)^q)
    (hweak : ContinuousOn (fun t ↦ (T t x).toProbabilityMeasure) (Ioi 0)) :
    ∃ P : ProbabilityMeasure C(ℝ≥0,X),
      (∀ t : ℝ≥0, (P.map (fun a : C(ℝ≥0,X) ↦ a t) : Measure X) = T t x) ∧
      ∀ n, ((P : Measure C(ℝ≥0,X)).map (fun a : C(ℝ≥0,X) ↦ fun k ↦ a (clock n k))) =
        gridLaw T x n := by
  obtain ⟨f,hf,ha,hprob,ht⟩ := exists_pathLaw_of_rows T hzero hcomp x hp hq C hrow
  let P : ProbabilityMeasure C(ℝ≥0,X) := ⟨(ensemble T x).map f,hprob⟩
  refine ⟨P,fun t ↦ ?_,map_path_grid T hcomp x hf ha⟩
  exact map_eval_eq_of_weakContinuity P (fun t ↦ (T t x).toProbabilityMeasure)
    hweak ht t

end BCCK.DyadicPathMarginals

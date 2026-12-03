module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Renormalized energy of the dyadic interval graphs -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 2000000

namespace BCCK.NestedIntervalDyadicEnergy

/-- The length of a level-\(n\) dyadic edge on the fixed interval \([0,R]\). -/
def step (R : ℝ) (n : ℕ) : ℝ := R / (2:ℝ)^n

/-- Endpoint coordinates of the equally spaced dyadic edges. -/
def vertex (R : ℝ) (n k : ℕ) : ℝ := (k:ℝ) * step R n

private theorem cast_edges (n : ℕ) : ((2^n : ℕ) : ℝ) = (2 : ℝ)^n := by norm_cast

private theorem step_pos {R : ℝ} (hR : 0 < R) (n : ℕ) : 0 < step R n := by
  unfold step
  positivity

private theorem vertex_zero (R : ℝ) (n : ℕ) : vertex R n 0 = 0 := by simp [vertex]

private theorem vertex_final (R : ℝ) (n : ℕ) : vertex R n (2^n) = R := by
  unfold vertex step
  rw [cast_edges]
  field_simp

private theorem vertex_diff (R : ℝ) (n k : ℕ) :
    vertex R n (k+1) - vertex R n k = step R n := by
  simp only [vertex, Nat.cast_add, Nat.cast_one]
  ring

private theorem vertex_mem {R : ℝ} (hR : 0 < R) (n : ℕ) {k : ℕ} (hk : k ≤ 2^n) :
    vertex R n k ∈ Icc 0 R := by
  refine ⟨mul_nonneg (Nat.cast_nonneg k) (step_pos hR n).le, ?_⟩
  calc
    vertex R n k ≤ vertex R n (2^n) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (step_pos hR n).le
    _ = R := vertex_final R n

/-- Each dyadic edge contributes its square difference times its conductance,
the reciprocal of its Euclidean length. -/
def graphEnergy (R : ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (2^n),
    (f (vertex R n (k+1)) - f (vertex R n k))^2 / step R n

theorem graphEnergy_factor (R : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    graphEnergy R f n = ((2:ℝ)^n / R) *
      ∑ k ∈ Finset.range (2^n), (f (vertex R n (k+1)) - f (vertex R n k))^2 := by
  simp only [graphEnergy, step, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [div_div_eq_mul_div, div_mul_eq_mul_div]
  ring

theorem graphEnergy_unit (f : ℝ → ℝ) (n : ℕ) :
    graphEnergy 1 f n = (2:ℝ)^n *
      ∑ k ∈ Finset.range (2^n), (f (vertex 1 n (k+1)) - f (vertex 1 n k))^2 := by
  rw [graphEnergy_factor, div_one]

private theorem step_tendsto (R : ℝ) : Tendsto (step R) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ ↦ ((2:ℝ)^n)⁻¹) atTop (𝓝 (0:ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  change Tendsto (fun n : ℕ ↦ R / (2:ℝ)^n) atTop (𝓝 0)
  simpa only [div_eq_mul_inv, mul_zero] using h.const_mul R

/-- Direct convergence of the renormalized graph energies to the gradient
energy on a fixed interval, including each half-line blowup interval. -/
theorem tendsto_graphEnergy {R : ℝ} (hR : 0 < R) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Tendsto (graphEnergy R f) atTop (𝓝 (∫ x in 0..R, (deriv f x)^2)) := by
  let g : ℝ → ℝ := fun x ↦ (deriv f x)^2
  have hg : Continuous g := (hf.continuous_deriv (by norm_num)).pow 2
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η : ℝ := ε / (2*R)
  have hη : 0 < η := by dsimp only [η]; positivity
  have hgU : UniformContinuousOn g (Icc 0 R) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨δ, hδ, hmod⟩ := (Metric.uniformContinuousOn_iff.mp hgU) η hη
  have hmesh : ∀ᶠ n : ℕ in atTop, step R n < δ := by
    have h := (Metric.tendsto_nhds.mp (step_tendsto R)) δ hδ
    filter_upwards [h] with n hn
    simpa only [Real.dist_eq, sub_zero, abs_of_pos (step_pos hR n)] using hn
  filter_upwards [hmesh] with n hn
  let V := vertex R n
  have hE (k : ℕ) (hk : k < 2^n) :
      |(f (V (k+1)) - f (V k))^2 / step R n - (∫ x in V k..V (k+1), g x)|
        ≤ η * step R n := by
    have hlen : V (k+1) - V k = step R n := vertex_diff R n k
    have hab : V k < V (k+1) := sub_pos.mp (hlen ▸ step_pos hR n)
    have ha₀ := vertex_mem hR n hk.le
    have hb₀ := vertex_mem hR n (Nat.succ_le_of_lt hk)
    obtain ⟨c, hc, hderiv⟩ := exists_deriv_eq_slope f hab hf.continuous.continuousOn
      (hf.differentiable (by norm_num)).differentiableOn
    rw [hlen] at hderiv
    have hsup : Ioo (V k) (V (k+1)) ⊆ Icc 0 R := fun _ hy ↦
      ⟨ha₀.1.trans hy.1.le, hy.2.le.trans hb₀.2⟩
    have hclose (x : ℝ) (hx : x ∈ uIoc (V k) (V (k+1))) : ‖g c-g x‖ ≤ η := by
      rw [uIoc_of_le hab.le] at hx
      have hxx : x ∈ Icc 0 R := ⟨ha₀.1.trans hx.1.le, hx.2.trans hb₀.2⟩
      have hdist : dist c x < δ := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hc.1, hc.2, hx.1, hx.2, hlen]
      exact (hmod c (hsup hc) x hxx hdist).le
    have hconst : (f (V (k+1)) - f (V k))^2 / step R n =
        ∫ _ in V k..V (k+1), g c := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
      change _ = step R n * (deriv f c)^2
      rw [hderiv]
      field_simp [(step_pos hR n).ne']
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hg.intervalIntegrable _ _), ← Real.norm_eq_abs]
    convert intervalIntegral.norm_integral_le_of_norm_le_const hclose using 1
    rw [hlen, abs_of_pos (step_pos hR n)]
  have hsum : (∑ k ∈ Finset.range (2^n), ∫ x in V k..V (k+1), g x) =
      ∫ x in 0..R, g x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun _ _ ↦ hg.intervalIntegrable _ _)]
    change (∫ x in vertex R n 0..vertex R n (2^n), g x) = ∫ x in 0..R, g x
    rw [vertex_zero, vertex_final]
  change dist (graphEnergy R f n) (∫ x in 0..R, g x) < ε
  rw [Real.dist_eq, ← hsum, graphEnergy, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ Finset.range (2^n),
        |(f (V (k+1)) - f (V k))^2 / step R n - (∫ x in V k..V (k+1), g x)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range (2^n), η * step R n :=
      Finset.sum_le_sum fun k hk ↦ hE k (Finset.mem_range.mp hk)
    _ = ε/2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, cast_edges]
      dsimp only [η, step]
      field_simp [hR.ne']
    _ < ε := by linarith

theorem tendsto_blowup_graphEnergy (m : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
    Tendsto (graphEnergy ((2:ℝ)^m) f) atTop (𝓝 (∫ x in 0..(2:ℝ)^m, (deriv f x)^2)) :=
  tendsto_graphEnergy (by positivity) hf

end BCCK.NestedIntervalDyadicEnergy

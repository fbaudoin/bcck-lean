module

public import BCCK.NestedIntervalDyadicEnergy
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Order.MonotoneConvergence

/-! # The dyadic slopes form an orthogonal-projection sequence -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.NestedIntervalDyadicEnergy

abbrev ScalarL2 := Lp ℝ 2 (volume : Measure ℝ)

private theorem positive_step {R : ℝ} (hR : 0 < R) (n : ℕ) : 0 < step R n := by
  unfold step
  positivity

private theorem vertex_mono {R : ℝ} (hR : 0 < R) (n : ℕ) : Monotone (vertex R n) :=
  fun _ _ h ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (positive_step hR n).le

private theorem vertex_length (R : ℝ) (n k : ℕ) :
    vertex R n (k+1) - vertex R n k = step R n := by
  simp only [vertex, Nat.cast_add, Nat.cast_one]
  ring

private theorem refine_vertex (R : ℝ) (n d k : ℕ) :
    vertex R (n+d) (k*2^d) = vertex R n k := by
  unfold vertex step
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  field_simp

/-- Each step cell contains its right endpoint and excludes its left endpoint. -/
def slopeCell (R : ℝ) (n k : ℕ) : Set ℝ := Ioc (vertex R n k) (vertex R n (k+1))

def cellOne (R : ℝ) (n k : ℕ) : ScalarL2 :=
  indicatorConstLp (μ := volume) (s := slopeCell R n k) 2 measurableSet_Ioc
    (by rw [slopeCell, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) 1

def edgeSlope (R : ℝ) (f : ℝ → ℝ) (n k : ℕ) : ℝ :=
  (f (vertex R n (k+1)) - f (vertex R n k)) / step R n

/-- Stepwise slopes of the piecewise affine interpolation, extended by zero. -/
def slopes (R : ℝ) (f : ℝ → ℝ) (n : ℕ) : ScalarL2 :=
  ∑ k ∈ Finset.range (2^n), edgeSlope R f n k • cellOne R n k

private theorem inner_cellOne (R : ℝ) (n m k l : ℕ) :
    ⟪cellOne R n k, cellOne R m l⟫_ℝ = volume.real (slopeCell R n k ∩ slopeCell R m l) :=
  by unfold cellOne; exact L2.real_inner_indicatorConstLp_one_indicatorConstLp_one _ _ _ _

private theorem real_cellVolume {R : ℝ} (hR : 0 < R) (n k : ℕ) :
    volume.real (slopeCell R n k) = step R n := by
  rw [Measure.real, slopeCell, Real.volume_Ioc, vertex_length,
    ENNReal.toReal_ofReal (positive_step hR n).le]

private theorem inner_cell_refined {R : ℝ} (hR : 0 < R) (n d k l : ℕ) :
    ⟪cellOne R n k, cellOne R (n+d) l⟫_ℝ =
      if l ∈ Finset.Ico (k*2^d) ((k+1)*2^d) then step R (n+d) else 0 := by
  let A := k*2^d
  let B := (k+1)*2^d
  change _ = if l ∈ Finset.Ico A B then step R (n+d) else 0
  have hA : vertex R (n+d) A = vertex R n k := refine_vertex R n d k
  have hB : vertex R (n+d) B = vertex R n (k+1) := refine_vertex R n d (k+1)
  have hv := vertex_mono hR (n+d)
  rw [inner_cellOne]
  by_cases h : l ∈ Finset.Ico A B
  · rw [ite_eq_left h, inter_eq_right.mpr, real_cellVolume hR]
    have hh := Finset.mem_Ico.mp h
    intro x hx
    change vertex R n k < x ∧ x ≤ vertex R n (k+1)
    change vertex R (n+d) l < x ∧ x ≤ vertex R (n+d) (l+1) at hx
    exact ⟨(hA ▸ hv hh.1).trans_lt hx.1, hx.2.trans (hB ▸ hv (Nat.succ_le_of_lt hh.2))⟩
  · rw [ite_eq_right h]
    have hd : slopeCell R n k ∩ slopeCell R (n+d) l = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx, hy⟩
      change vertex R n k < x ∧ x ≤ vertex R n (k+1) at hx
      change vertex R (n+d) l < x ∧ x ≤ vertex R (n+d) (l+1) at hy
      by_cases hl : l < A
      · exact (not_lt_of_ge (hy.2.trans (hA ▸ hv (Nat.succ_le_of_lt hl)))) hx.1
      · have hr : B ≤ l := by
          by_contra! hn
          exact h (Finset.mem_Ico.mpr ⟨Nat.le_of_not_gt hl, hn⟩)
        exact (not_lt_of_ge (hx.2.trans (hB ▸ hv hr))) hy.1
    rw [hd, measureReal_empty]

/-- Pairing a fine slope with a whole coarse cell recovers its endpoint increment. -/
theorem inner_cell_slopes {R : ℝ} (hR : 0 < R) (f : ℝ → ℝ)
    {n m k : ℕ} (hnm : n ≤ m) (hk : k < 2^n) :
    ⟪cellOne R n k, slopes R f m⟫_ℝ = f (vertex R n (k+1)) - f (vertex R n k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  let A := k*2^d
  let B := (k+1)*2^d
  have hAB : A ≤ B := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hsubset : Finset.Ico A B ⊆ Finset.range (2^(n+d)) := by
    intro l hl
    apply Finset.mem_range.mpr
    exact ((Finset.mem_Ico.mp hl).2).trans_le (by
      dsimp only [B]
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hk))
  rw [slopes, inner_sum]
  simp only [real_inner_smul_right, inner_cell_refined hR]
  change (∑ l ∈ Finset.range (2^(n+d)),
    edgeSlope R f (n+d) l * (if l ∈ Finset.Ico A B then step R (n+d) else 0)) = _
  have hrestrict :
      (∑ l ∈ Finset.Ico A B, edgeSlope R f (n+d) l * (if l ∈ Finset.Ico A B then step R (n+d) else 0)) =
        ∑ l ∈ Finset.range (2^(n+d)),
          edgeSlope R f (n+d) l * (if l ∈ Finset.Ico A B then step R (n+d) else 0) := by
    apply Finset.sum_subset hsubset
    intro l _ hl
    simp [hl]
  rw [← hrestrict]
  have he : (∑ l ∈ Finset.Ico A B,
      edgeSlope R f (n+d) l * (if l ∈ Finset.Ico A B then step R (n+d) else 0)) =
      ∑ l ∈ Finset.Ico A B, (f (vertex R (n+d) (l+1)) - f (vertex R (n+d) l)) := by
    apply Finset.sum_congr rfl
    intro l hl
    rw [ite_eq_left hl, edgeSlope, div_mul_cancel₀ _ (positive_step hR _).ne']
  rw [he, Finset.sum_Ico_eq_sub _ hAB]
  let F (k : ℕ) := f (vertex R (n+d) k)
  change (∑ l ∈ Finset.range B, (F (l+1) - F l)) -
    (∑ l ∈ Finset.range A, (F (l+1) - F l)) = _
  rw [Finset.sum_range_sub F, Finset.sum_range_sub F]
  have hFA : F A = f (vertex R n k) := congrArg f (refine_vertex R n d k)
  have hFB : F B = f (vertex R n (k+1)) := congrArg f (refine_vertex R n d (k+1))
  rw [hFA, hFB]
  ring

/-- Exact coarse/fine pairing in the original scalar \(L^2\) space. -/
theorem inner_slopes {R : ℝ} (hR : 0 < R) (f : ℝ → ℝ) {n m : ℕ} (hnm : n ≤ m) :
    ⟪slopes R f n, slopes R f m⟫_ℝ = graphEnergy R f n := by
  rw [slopes, sum_inner, graphEnergy]
  apply Finset.sum_congr rfl
  intro k hk
  rw [real_inner_smul_left, inner_cell_slopes hR f hnm (Finset.mem_range.mp hk), edgeSlope]
  ring

theorem norm_sq_slopes {R : ℝ} (hR : 0 < R) (f : ℝ → ℝ) (n : ℕ) :
    ‖slopes R f n‖^2 = graphEnergy R f n := by
  rw [← real_inner_self_eq_norm_sq, inner_slopes hR f le_rfl]

theorem norm_sq_slopes_sub {R : ℝ} (hR : 0 < R) (f : ℝ → ℝ) {n m : ℕ} (hnm : n ≤ m) :
    ‖slopes R f m - slopes R f n‖^2 = graphEnergy R f m - graphEnergy R f n := by
  rw [norm_sub_sq_real, real_inner_comm, inner_slopes hR f hnm, norm_sq_slopes hR, norm_sq_slopes hR]
  ring

theorem monotone_graphEnergy {R : ℝ} (hR : 0 < R) (f : ℝ → ℝ) :
    Monotone (graphEnergy R f) := fun _ _ h ↦
  sub_nonneg.mp ((norm_sq_slopes_sub hR f h).symm ▸ sq_nonneg _)

theorem cauchySeq_slopes {R : ℝ} (hR : 0 < R) (f : ℝ → ℝ)
    (hbound : BddAbove (Set.range (graphEnergy R f))) :
    CauchySeq (slopes R f) := by
  have hlim := tendsto_atTop_ciSup (monotone_graphEnergy hR f) hbound
  refine Metric.cauchySeq_iff'.mpr fun ε hε ↦ ?_
  have hp : 0 < ε^2/2 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hlim) (ε^2/2) hp)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
  rw [norm_sq_slopes_sub hR f hn]
  have h₁ := hN n hn
  have h₂ := hN N le_rfl
  rw [Real.dist_eq, abs_lt] at h₁ h₂
  linarith [h₁.2, h₂.1]

end BCCK.NestedIntervalDyadicEnergy

module
public import BCCK.DyadicPathConditional

/-! # Detecting càdlàg jumps on adjacent deterministic dyadic times -/

@[expose] public section
open Filter Set
open scoped NNReal Topology
noncomputable section

namespace BCCK.DyadicJumpDetection
open DyadicGridLaw DyadicClockApproximation

/-- The last grid point strictly before a positive time. -/
def leftIndex (n : ℕ) (t : ℝ≥0) : ℕ :=
  if clock n (index n t) = t then index n t - 1 else index n t

theorem clock_step (n k : ℕ) : clock n (k + 1) = clock n k + mesh n := by
  rw [DyadicPathConditional.clock_add]
  simp [clock]

theorem adjacent (n : ℕ) {t : ℝ≥0} (ht : 0 < t) :
    clock n (leftIndex n t) < t ∧ t ≤ clock n (leftIndex n t + 1) := by
  have hpow : 0 < (2 : ℝ)^n := by positivity
  have h₁ := mul_le_mul_of_nonneg_right (of_index n t) (inv_nonneg.mpr hpow.le)
  have h₂ := mul_lt_mul_of_pos_right (lt_index_add_one n t) (inv_pos.mpr hpow)
  rw [mul_assoc, mul_inv_cancel₀ hpow.ne', mul_one] at h₁ h₂
  have hlo : clock n (index n t) ≤ t := by
    exact_mod_cast (show (clock n (index n t) : ℝ) ≤ (t : ℝ) by
      simpa [clock, coe_mesh] using h₁)
  have hhi : t < clock n (index n t + 1) := by
    exact_mod_cast (show (t : ℝ) < (clock n (index n t + 1) : ℝ) by
      simpa [clock, coe_mesh, Nat.cast_add] using h₂)
  by_cases he : clock n (index n t) = t
  · have hp : 0 < index n t := by
      by_contra! hn
      have hn' : index n t = 0 := Nat.eq_zero_of_le_zero hn
      have hz : (0 : ℝ≥0) = t := by simpa [hn', clock] using he
      exact ht.ne hz
    have hsucc : index n t - 1 + 1 = index n t := by omega
    have hlt : clock n (index n t - 1) < clock n (index n t) := by
      calc
        clock n (index n t - 1) < clock n (index n t - 1) + mesh n :=
          lt_add_of_pos_right _ (mesh_pos n)
        _ = clock n (index n t - 1 + 1) := (clock_step _ _).symm
        _ = clock n (index n t) := by rw [hsucc]
    rw [leftIndex, ite_eq_left he, hsucc]
    exact ⟨hlt.trans_le he.le, he.ge⟩
  · simpa [leftIndex, he] using And.intro (lt_of_le_of_ne hlo he) hhi.le

theorem tendsto_mesh_real :
    Tendsto (fun n : ℕ ↦ (mesh n : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ ↦ (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [mesh, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using h

theorem tendsto_adjacent {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (fun n ↦ clock n (leftIndex n t)) atTop (𝓝[<] t) ∧
      Tendsto (fun n ↦ clock n (leftIndex n t + 1)) atTop (𝓝[≥] t) := by
  have hdist (n : ℕ) :
      dist (clock n (leftIndex n t)) t ≤ (mesh n : ℝ) ∧
      dist (clock n (leftIndex n t + 1)) t ≤ (mesh n : ℝ) := by
    obtain ⟨hl, hr⟩ := adjacent n ht
    have hl' : (clock n (leftIndex n t) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hl.le
    have hr' : (t : ℝ) ≤ (clock n (leftIndex n t + 1) : ℝ) := by exact_mod_cast hr
    have hg : (clock n (leftIndex n t + 1) : ℝ) =
        (clock n (leftIndex n t) : ℝ) + (mesh n : ℝ) := by rw [clock_step, NNReal.coe_add]
    change dist (clock n (leftIndex n t) : ℝ) (t : ℝ) ≤ (mesh n : ℝ) ∧
      dist (clock n (leftIndex n t + 1) : ℝ) (t : ℝ) ≤ (mesh n : ℝ)
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hl'),
      abs_of_nonneg (sub_nonneg.mpr hr')]
    exact ⟨by linarith, by linarith⟩
  refine ⟨tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ (adjacent n ht).1⟩,
    tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ (adjacent n ht).2⟩⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(tendsto_order.mp tendsto_mesh_real).2 ε hε] with n hn
    exact (hdist n).1.trans_lt hn
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(tendsto_order.mp tendsto_mesh_real).2 ε hε] with n hn
    exact (hdist n).2.trans_lt hn

variable {X : Type*} [TopologicalSpace X]

/-- A jump across two neighborhoods forces a crossing on every sufficiently fine grid. -/
theorem eventually_crossing (f : ℝ≥0 → X) {t : ℝ≥0} (ht : 0 < t) {z : X}
    (hleft : Tendsto f (𝓝[<] t) (𝓝 z)) (hright : ContinuousWithinAt f (Ici t) t)
    {U V : Set X} (hU : U ∈ 𝓝 z) (hV : V ∈ 𝓝 (f t)) :
    ∀ᶠ n in atTop, f (clock n (leftIndex n t)) ∈ U ∧
      f (clock n (leftIndex n t + 1)) ∈ V := by
  obtain ⟨hl, hr⟩ := tendsto_adjacent ht
  exact ((hleft.comp hl).eventually hU).and ((hright.tendsto.comp hr).eventually hV)

end BCCK.DyadicJumpDetection

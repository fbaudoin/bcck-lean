module

public import BCCK.EuclideanGaussianEvenForm

/-! # Even compact smooth functions form a core in the fixed part of Gaussian energy -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.EuclideanGaussianEvenForm

local notation "ν" => (volume : Measure Line)
local notation "j" => EuclideanGaussianClosedForm.inclusion 1

/-- Symmetrization in the genuine shifted form space. -/
def symmetrize (v : Form) : Form := (1/2 : ℝ) • (v + reflect v)

theorem reflect_symmetrize (v : Form) : reflect (symmetrize v) = symmetrize v := by
  rw [symmetrize, map_smul, map_add, reflect_reflect, add_comm]

theorem dist_symmetrize_le (u v : Form) (hu : reflect u = u) :
    dist (symmetrize v) u ≤ dist v u := by
  have htwo : (1/2 : ℝ) • (u + u) = u := by
    rw [← two_smul ℝ u, ← mul_smul]
    norm_num
  have he : symmetrize v - u = (1/2 : ℝ) • ((v-u) + (reflect v-u)) := by
    calc
      _ = (1/2 : ℝ) • (v + reflect v) - (1/2 : ℝ) • (u + u) := by rw [symmetrize, htwo]
      _ = _ := by rw [← smul_sub]; congr 1; abel
  have hr : ‖reflect v - u‖ = ‖v-u‖ := by
    rw [← hu, ← map_sub, reflect.norm_map, hu]
  rw [dist_eq_norm, dist_eq_norm, he, norm_smul, Real.norm_of_nonneg (by norm_num)]
  calc
    _ ≤ (1/2 : ℝ) * (‖v-u‖ + ‖reflect v-u‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ = _ := by rw [hr]; ring

theorem symmetrize_smooth (v : Form) (g : Line → ℝ)
    (hv : (j v : Line → ℝ) =ᵐ[ν] g) (hg : ContDiff ℝ ∞ g) (hK : HasCompactSupport g) :
    ∃ h : Line → ℝ, (j (symmetrize v) : Line → ℝ) =ᵐ[ν] h ∧
      ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ ∀ x, h (-x) = h x := by
  let h : Line → ℝ := (1/2 : ℝ) • (g + g ∘ Neg.neg)
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · rw [symmetrize, map_smul, map_add, inclusion_reflect]
    filter_upwards [Lp.coeFn_smul (1/2 : ℝ) (j v + reflectL2 (j v)),
      Lp.coeFn_add (j v) (reflectL2 (j v)), hv, coe_reflectL2 (j v),
      neg_measurePreserving.quasiMeasurePreserving.ae_eq_comp hv]
      with x h₁ h₂ h₃ h₄ h₅
    rw [h₁]
    change (1/2 : ℝ) • (j v + reflectL2 (j v) : LineL2) x = (1/2 : ℝ) • (g x + g (-x))
    change (j v + reflectL2 (j v) : LineL2) x = j v x + reflectL2 (j v) x at h₂
    change j v (-x) = g (-x) at h₅
    rw [h₂, h₃, h₄, h₅]
  · change ContDiff ℝ ∞ (fun x : Line ↦ (1/2 : ℝ) • (g x + g (-x)))
    exact ContDiff.const_smul (1/2 : ℝ) (hg.add (hg.comp contDiff_neg))
  · exact (hK.add (hK.comp_homeomorph
      (LinearIsometryEquiv.neg ℝ : Line ≃ₗᵢ[ℝ] Line).toHomeomorph)).smul_left
  · intro x
    change (1/2 : ℝ) • (g (-x) + g (- -x)) = (1/2 : ℝ) • (g x + g (-x))
    rw [neg_neg, add_comm (g (-x))]

/-- Pointwise even, compactly supported smooth representatives approximate every
almost-everywhere even vector in the original shifted Gaussian form norm. -/
theorem exists_even_compact_smooth (u : Form) (hu : ∀ᵐ x ∂ν, j u (-x) = j u x)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ v : Form, ∃ g : Line → ℝ, dist v u < ε ∧ (j v : Line → ℝ) =ᵐ[ν] g ∧
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ ∀ x, g (-x) = g x := by
  obtain ⟨v, hv, g, hj, hg, hK⟩ :=
    (Metric.dense_iff.mp (EuclideanGaussianSmoothCore.dense_compact_smooth 1)) u ε hε
  obtain ⟨h, hs, hh, hK', he⟩ := symmetrize_smooth v g hj hg hK
  exact ⟨symmetrize v, h, (dist_symmetrize_le u v ((reflect_fixed_iff u).2 hu)).trans_lt hv,
    hs, hh, hK', he⟩

/-- Density in the actual fixed subspace with its inherited form norm. -/
theorem dense_even_compact_smooth :
    Dense {u : {u : Form // reflect u = u} | ∃ g : Line → ℝ,
      (j u.val : Line → ℝ) =ᵐ[ν] g ∧ ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
        ∀ x, g (-x) = g x} := by
  apply Metric.dense_iff.mpr
  intro u ε hε
  obtain ⟨v, hv, g, hj, hg, hK⟩ :=
    (Metric.dense_iff.mp (EuclideanGaussianSmoothCore.dense_compact_smooth 1)) u.val ε hε
  obtain ⟨h, hs, hh, hK', he⟩ := symmetrize_smooth v g hj hg hK
  exact ⟨⟨symmetrize v, reflect_symmetrize v⟩,
    (dist_symmetrize_le u.val v u.property).trans_lt hv, h, hs, hh, hK', he⟩

end BCCK.EuclideanGaussianEvenForm

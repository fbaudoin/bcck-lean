module
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Continuous

/-! # Hilbert form-core closure from bounded approximations in a weaker Hilbert norm -/

@[expose] public section
open Filter Set
open scoped Topology InnerProductSpace
noncomputable section

namespace BCCK.HilbertBoundedCore

variable {V H : Type*} [NormedAddCommGroup V] [NormedAddCommGroup H]
  [InnerProductSpace ℝ V] [InnerProductSpace ℝ H] [CompleteSpace V] [CompleteSpace H]

/-- Under an injective continuous inclusion into another Hilbert space, a bounded
sequence from a linear subspace with the given weaker limit puts that limit in
the original Hilbert closure. -/
theorem mem_closure_of_bounded (J : V →L[ℝ] H) (hJ : Function.Injective J)
    (K : Submodule ℝ V) (u : V) (g : ℕ → V) (hg : ∀ n, g n ∈ K)
    (R : ℝ) (hR : ∀ n, ‖g n‖ ≤ R)
    (hlim : Tendsto (fun n ↦ J (g n)) atTop (𝓝 (J u))) : u ∈ K.topologicalClosure := by
  have hker : J.ker = ⊥ := LinearMap.ker_eq_bot.mpr hJ
  have hdense : closure (range J.adjoint) = univ := by
    change ((J.adjoint.range.topologicalClosure : Submodule ℝ V) : Set V) = univ
    rw [← J.orthogonal_ker,hker,Submodule.bot_orthogonal_eq_top]
    rfl
  rw [← K.orthogonal_orthogonal_eq_closure]
  apply (Kᗮ.mem_orthogonal u).2
  intro x hx
  by_contra Hxu
  let ε : ℝ := ‖inner ℝ x u‖/3
  have hε : 0 < ε := div_pos (norm_pos_iff.mpr Hxu) (by norm_num)
  let D := R+‖u‖+1
  have hR₀ : 0 ≤ R := (norm_nonneg _).trans (hR 0)
  have hD : 0 < D := by dsimp [D]; positivity
  have hx' : x ∈ closure (range J.adjoint) := by simp [hdense]
  obtain ⟨z,⟨y,hy⟩,hxy⟩ := Metric.mem_closure_iff.mp hx' (ε/D) (div_pos hε hD)
  have hd : ‖x-J.adjoint y‖ < ε/D := by
    simpa only [← dist_eq_norm,hy] using hxy
  have hcy : Continuous (fun z : H ↦ ‖inner ℝ y (J u-z)‖) :=
    (continuous_const.inner (continuous_const.sub continuous_id)).norm
  have hconv : Tendsto (fun n ↦ ‖inner ℝ y (J u-J (g n))‖) atTop (𝓝 0) := by
    simpa only [sub_self,inner_zero_right,norm_zero,Function.comp_def] using (hcy.tendsto (J u)).comp hlim
  obtain ⟨n,hn⟩ := (hconv.eventually (gt_mem_nhds hε)).exists
  have hbig : ‖u-g n‖ ≤ D := by
    have hv := norm_sub_le u (g n)
    dsimp [D]
    linarith [hR n]
  have hh : inner ℝ x u = inner ℝ (x-J.adjoint y) (u-g n) + inner ℝ y (J u-J (g n)) := by
    rw [inner_sub_left,J.adjoint_inner_left,map_sub,inner_sub_right,
      Submodule.inner_left_of_mem_orthogonal (hg n) hx]
    ring
  have hsmall : ‖inner ℝ (x-J.adjoint y) (u-g n)‖ < ε := by
    refine (norm_inner_le_norm _ _).trans_lt ?_
    calc
      _ ≤ ‖x-J.adjoint y‖ * D := mul_le_mul_of_nonneg_left hbig (norm_nonneg _)
      _ < ε/D*D := mul_lt_mul_of_pos_right hd hD
      _ = ε := div_mul_cancel₀ _ hD.ne'
  have hfinal : ‖inner ℝ x u‖ < ε+ε :=
    (hh ▸ norm_add_le (inner ℝ (x-J.adjoint y) (u-g n)) (inner ℝ y (J u-J (g n)))).trans_lt
      (add_lt_add hsmall hn)
  dsimp [ε] at hfinal
  linarith [abs_nonneg (inner ℝ x u)]

end BCCK.HilbertBoundedCore

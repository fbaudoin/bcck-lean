module
public import BCCK.ClosedFormSemigroup
public import BCCK.SemigroupGeneratorSymmetry

/-! # Weighted heat estimates from a lower bound on the original form -/

@[expose] public section
open Set
open scoped NNReal Topology
noncomputable section

namespace BCCK.AssociatedWeightedEvolution
open ClosedFormSemigroup

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (j : V →L[ℝ] H) (hj : ∀ v, ‖j v‖ ≤ ‖v‖) (hd : DenseRange j)
  (W : H →L[ℝ] H) (w : V → V)
  (hW : ∀ f g, inner ℝ (W f) g = inner ℝ f (W g))
  (hw : ∀ u, j (w u) = W (j u))
  (ω : ℝ)
  (henergy : ∀ u, -(ω*‖W (j u)‖^2) ≤ ClosedFormAssociation.energy j u (w (w u)))

local notation "T" => operator j hj hd
local notation "P" => SourceSemigroupKernelSymmetry.extend T
local notation "A" => ClosedFormResolvent.generator j hd

theorem generator_graph (f a : H) :
    HasDerivWithinAt (fun t : ℝ ↦ P t f) a (Ici 0) 0 ↔ (f,a) ∈ (A).graph :=
  (associated j hj hd f a).trans (ClosedFormResolvent.weak_graph j hd f a).symm

include hW hw henergy in
theorem derivative_inner_bound (f : (A).domain) (t : ℝ) (ht : 0 ≤ t) :
    inner ℝ (W (P t (A f))) (W (P t f)) ≤ ω * ‖W (P t f)‖^2 := by
  obtain ⟨g,hg,hAg⟩ := SemigroupGeneratorSymmetry.evolution_generator P
    (SourceSemigroupKernelSymmetry.extend_comp T (add j hj hd)) A
    (generator_graph j hj hd) f t ht
  have hG := (ClosedFormResolvent.weak_graph j hd (g:H) (A g)).mp ((A).mem_graph g)
  obtain ⟨u,hu,he⟩ := hG
  have hpair := he (w (w u))
  rw [hw,hw,hu,hg,hAg,← hW] at hpair
  have hb := henergy u
  rw [hpair,hu,hg] at hb
  linarith

include hW hw henergy in
/-- A real weighted form bound gives the exact exponential weighted contraction. -/
theorem on_domain (f : (A).domain) (t : ℝ≥0) :
    ‖W (T t f)‖ ≤ Real.exp (ω*t)*‖W f‖ := by
  let F (s : ℝ) := Real.exp (-2*ω*s)*‖W (P s (f:H))‖^2
  have hpC := SourceSemigroupKernelSymmetry.continuous_extend T (continuous_orbit j hj hd)
  have hcont : Continuous F :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      ((W.continuous.comp (hpC f)).norm.pow 2)
  have hder (s : ℝ) (hs : 0 < s) : HasDerivAt F
      (Real.exp (-2*ω*s)*(2*inner ℝ (W (P s (A f))) (W (P s f)) -
        2*ω*‖W (P s f)‖^2)) s := by
    have hv := SemigroupGeneratorDerivative.hasDerivAt_time P
      (SourceSemigroupKernelSymmetry.extend_comp T (add j hj hd)) hpC
      (SemigroupGeneratorSymmetry.hasDerivWithinAt_zero P A (generator_graph j hj hd) f) s hs
    have hWv := W.hasFDerivAt.comp_hasDerivAt s hv
    have hex := (((hasDerivAt_id s).const_mul (-2*ω)).exp)
    have hh := hex.mul hWv.norm_sq
    convert hh using 1
    · rfl
    · simp only [id_eq, mul_one,Function.comp_apply]
      rw [real_inner_comm (W (P s (f:H))) (W (P s (A f)))]
      ring
  have hanti : AntitoneOn F (Icc 0 (t:ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hcont.continuousOn
    · intro s hs
      rw [interior_Icc] at hs
      exact (hder s hs.1).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hder s hs.1).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      linarith [derivative_inner_bound j hj hd W w hW hw ω henergy f s hs.1.le]
  have h := hanti (show 0 ∈ Icc 0 (t:ℝ) from ⟨le_rfl,t.property⟩)
    (show (t:ℝ) ∈ Icc 0 (t:ℝ) from ⟨t.property,le_rfl⟩) t.property
  change Real.exp (-2*ω*t)*‖W (P t (f:H))‖^2 ≤ Real.exp (-2*ω*0)*‖W (P 0 (f:H))‖^2 at h
  simp only [mul_zero,Real.exp_zero,one_mul,SourceSemigroupKernelSymmetry.extend,
    Real.toNNReal_coe,Real.toNNReal_zero,zero,ContinuousLinearMap.id_apply] at h
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))).mp
  rw [mul_pow,← Real.exp_nat_mul]
  have hex : Real.exp (-2*ω*t) * Real.exp (2*(ω*t)) = 1 := by
    rw [← Real.exp_add, show -2*ω*(t:ℝ)+2*(ω*t)=0 by ring, Real.exp_zero]
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-2*ω*t))
  change Real.exp (-2*ω*t)*‖W (T t f)‖^2 ≤
    Real.exp (-2*ω*t)*(Real.exp (2*(ω*t))*‖W f‖^2)
  rw [← mul_assoc,hex,one_mul]
  exact h

include hW hw henergy in
/-- The bound extends from the genuine generator domain to every original L² class. -/
theorem norm_le (t : ℝ≥0) (f : H) :
    ‖W (T t f)‖ ≤ Real.exp (ω*t)*‖W f‖ := by
  let S : Set H := {f | ‖W (T t f)‖ ≤ Real.exp (ω*t)*‖W f‖}
  have hs : IsClosed S := by
    apply isClosed_le
    · fun_prop
    · fun_prop
  have hin : ((A).domain : Set H) ⊆ S :=
    fun x hx ↦ on_domain j hj hd W w hW hw ω henergy ⟨x,hx⟩ t
  have hall := closure_minimal hin hs
  rw [(ClosedFormResolvent.generator_dense j hd).closure_eq] at hall
  exact hall (mem_univ f)

end BCCK.AssociatedWeightedEvolution

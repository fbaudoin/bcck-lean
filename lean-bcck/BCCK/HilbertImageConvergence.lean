module
public import BCCK.HilbertImageBall
/-! # Actual form-norm convergence from a genuine Hilbert inclusion

Closed bounded-energy image balls give inverse norm lower semicontinuity for
an injective dense-range Hilbert inclusion. Ambient convergence and convergence
of the actual domain norms then imply strong domain convergence, by midpoint
lower semicontinuity and the parallelogram identity. No inverse continuity,
weak-compactness premise or target closed-image hypothesis is supplied.
-/

@[expose] public section
open Set Filter
open scoped InnerProductSpace Topology
noncomputable section
namespace BCCK.HilbertImageConvergence
variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (j : F →L[ℝ] H) (hd : DenseRange j) (hi : Function.Injective j)

include hd hi in
theorem lower_norm (v : ℕ → F) (u : F)
    (hl : Tendsto (fun n ↦ j (v n)) atTop (𝓝 (j u)))
    (a : ℝ) (ha : a < ‖u‖) : ∀ᶠ n in atTop, a < ‖v n‖ := by
  by_cases hneg : a < 0
  · exact Eventually.of_forall (fun n ↦ hneg.trans_le (norm_nonneg _))
  have hA := HilbertImageBall.isClosed_imageBall j hd a (le_of_not_gt hneg)
  have hnot : j u ∉ {f : H | ∃ w : F, j w = f ∧ ‖w‖ ≤ a} := by
    rintro ⟨w,hw,hn⟩
    have he : w = u := hi hw
    subst w
    exact ha.not_ge hn
  have he := hl.eventually (hA.isOpen_compl.mem_nhds hnot)
  filter_upwards [he] with n hn
  by_contra hh
  exact hn ⟨v n,rfl,le_of_not_gt hh⟩

include hd hi in
/-- Squared domain norms retain the same actual lower semicontinuity. -/
theorem lower_norm_sq (v : ℕ → F) (u : F)
    (hl : Tendsto (fun n ↦ j (v n)) atTop (𝓝 (j u)))
    (a : ℝ) (ha : a < ‖u‖^2) : ∀ᶠ n in atTop, a < ‖v n‖^2 := by
  by_cases hneg : a < 0
  · exact Eventually.of_forall (fun n ↦ hneg.trans_le (sq_nonneg _))
  have ha0 : 0 ≤ a := le_of_not_gt hneg
  have hs : Real.sqrt a < ‖u‖ := by
    nlinarith [Real.sq_sqrt ha0,Real.sqrt_nonneg a,norm_nonneg u]
  filter_upwards [lower_norm j hd hi v u hl (Real.sqrt a) hs] with n hn
  nlinarith [Real.sq_sqrt ha0,Real.sqrt_nonneg a,norm_nonneg (v n)]

include hd hi in
theorem norm_tendsto (v : ℕ → F) (u : F)
    (hl : Tendsto (fun n ↦ j (v n)) atTop (𝓝 (j u)))
    (hu : ∀ b : ℝ, ‖u‖ < b → ∀ᶠ n in atTop, ‖v n‖ < b) :
    Tendsto (fun n ↦ ‖v n‖) atTop (𝓝 ‖u‖) :=
  tendsto_order.mpr ⟨lower_norm j hd hi v u hl,hu⟩

include hd hi in
theorem strong_of_norm_tendsto (v : ℕ → F) (u : F)
    (hl : Tendsto (fun n ↦ j (v n)) atTop (𝓝 (j u)))
    (hn : Tendsto (fun n ↦ ‖v n‖) atTop (𝓝 ‖u‖)) : Tendsto v atTop (𝓝 u) := by
  let m : ℕ → F := fun n ↦ (1/2 : ℝ) • (v n+u)
  have hml : Tendsto (fun n ↦ j (m n)) atTop (𝓝 (j u)) := by
    have he : (fun n ↦ j (m n)) = fun n ↦ (1/2 : ℝ) • (j (v n)+j u) := by
      funext n
      simp only [m,map_smul,map_add]
    rw [he]
    have h := (hl.add_const (j u)).const_smul (1/2 : ℝ)
    have he : (1/2 : ℝ) • (j u+j u) = j u := by module
    rwa [he] at h
  have hm : Tendsto (fun n ↦ ‖m n‖) atTop (𝓝 ‖u‖) := by
    apply norm_tendsto j hd hi m u hml
    intro b hb
    have hh : Tendsto (fun n ↦ (1/2 : ℝ)*(‖v n‖+‖u‖)) atTop (𝓝 ‖u‖) := by
      have h := (hn.add_const ‖u‖).const_mul (1/2 : ℝ)
      have he : (1/2 : ℝ)*(‖u‖+‖u‖) = ‖u‖ := by ring
      rwa [he] at h
    filter_upwards [(tendsto_order.mp hh).2 b hb] with n hn
    apply lt_of_le_of_lt _ hn
    change ‖(1/2 : ℝ) • (v n+u)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
  have he (n : ℕ) : ‖v n-u‖^2 = 2*‖v n‖^2+2*‖u‖^2-4*‖m n‖^2 := by
    have hp := parallelogram_law_with_norm ℝ (v n) u
    have hs : ‖m n‖^2 = (1/4 : ℝ)*‖v n+u‖^2 := by
      change ‖(1/2 : ℝ) • (v n+u)‖^2 = _
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
      ring
    nlinarith
  have hs : Tendsto (fun n ↦ ‖v n-u‖^2) atTop (𝓝 0) := by
    simp_rw [he]
    have h := (((hn.pow 2).const_mul 2).add_const (2*‖u‖^2)).sub
      ((hm.pow 2).const_mul 4)
    have he : 2*‖u‖^2+2*‖u‖^2-4*‖u‖^2 = 0 := by ring
    rwa [he] at h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hsq
end BCCK.HilbertImageConvergence

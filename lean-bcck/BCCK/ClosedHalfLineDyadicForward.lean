module

public import BCCK.ClosedHalfLineDyadicDomain
public import BCCK.ClosedHalfLineDyadicCore
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # Every actual reflecting form vector has a continuous resistance representative -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.ClosedHalfLineDyadicCompatibility

open NestedIntervalReflectedLaw NestedIntervalDyadicEnergy ClosedHalfLineClosedForm
local notation "μ" => ClosedHalfLineLebesgue.measure
local notation "ν" => (volume : Measure ℝ)
local notation "j" => ClosedHalfLineClosedForm.inclusion

private theorem integrable_square {f : ℝ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (fun x ↦ (f x)^2) ν := by
  apply (hf.pow 2).integrable_of_hasCompactSupport
  simpa only [pow_two, Pi.mul_apply] using (hc.mul_left (f := f))

private theorem norm_sq_inclusion_eq (u : SpaceOfForm) {f : ℝ → ℝ}
    (hf : (j u : HalfLine → ℝ) =ᵐ[μ] fun x ↦ f x) :
    ‖j u‖^2 = ∫ x in Ioi (0:ℝ), (f x)^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hh := ClosedHalfLineLebesgue.measurePreserving.integral_comp
    ClosedHalfLineLebesgue.embedding (fun x : ℝ ↦ (f x)^2)
  change (∫ x : HalfLine, (f x)^2 ∂μ) = ∫ x in Ici (0:ℝ), (f x)^2 at hh
  rw [integral_Ici_eq_integral_Ioi] at hh
  exact (integral_congr_ae (hf.mono fun x hx ↦ congrArg (·^2) hx)).trans hh

/-- The exact shifted norm controls every evaluation of an actual smooth
core representative on the closed half-line, with constant one. -/
theorem core_sup_le (u : SpaceOfForm) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hK : HasCompactSupport f) (he : ∀ x, f (-x) = f x)
    (hu : (j u : HalfLine → ℝ) =ᵐ[μ] fun x ↦ f x) (x : HalfLine) :
    ‖f x‖ ≤ ‖u‖ := by
  let F : ℝ → ℝ := f^2
  have hF : ContDiff ℝ 1 F := hf.pow 2
  have hFK : HasCompactSupport F := by
    apply hK.mono
    intro r hr hz
    exact hr (by simp [F, hz])
  have hD (r : ℝ) : deriv F r = 2 * f r * deriv f r := by
    dsimp only [F]
    rw [deriv_pow (f := f) ((hf.differentiable (by norm_num)).differentiableAt)]
    norm_num
  have hIntF := integrable_square hf.continuous hK
  have hIntD := integrable_square (hf.continuous_deriv le_rfl) hK.deriv
  have hInt : Integrable (fun r ↦ (f r)^2+(deriv f r)^2) ν := hIntF.add hIntD
  have hID : Integrable (deriv F) ν :=
    (hF.continuous_deriv le_rfl).integrable_of_hasCompactSupport hFK.deriv
  have hFTC := HasCompactSupport.integral_Ioi_deriv_eq hF hFK (x:ℝ)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    ‖f x‖^2 = ∫ r in Ioi (x:ℝ), -deriv F r := by
      rw [integral_neg, hFTC, neg_neg, Real.norm_eq_abs, sq_abs]
      simp [F, pow_two, Pi.mul_apply]
    _ ≤ ∫ r in Ioi (x:ℝ), (f r)^2+(deriv f r)^2 :=
      integral_mono hID.neg.integrableOn hInt.integrableOn
        (fun r ↦ by rw [hD]; nlinarith [sq_nonneg (f r + deriv f r)])
    _ ≤ ∫ r in Ioi (0:ℝ), (f r)^2+(deriv f r)^2 :=
      setIntegral_mono_set hInt.integrableOn
        (Eventually.of_forall fun _ ↦ by positivity)
        (Eventually.of_forall fun r hr ↦ x.property.trans_lt hr)
    _ = ‖u‖^2 := by
      rw [integral_add hIntF.integrableOn hIntD.integrableOn, norm_sq,
        norm_sq_inclusion_eq u hu, energy_eq_deriv u hf hK he hu]

private theorem core_graph_le (u : SpaceOfForm) {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hK : HasCompactSupport f) (he : ∀ x, f (-x) = f x)
    (hu : (j u : HalfLine → ℝ) =ᵐ[μ] fun x ↦ f x) {R : ℝ} (hR : 0 < R) (n : ℕ) :
    graphEnergy R f n ≤ energy u u := by
  have hlim := tendsto_graphEnergy hR hf
  have hn : graphEnergy R f n ≤ ∫ x in 0..R, (deriv f x)^2 :=
    ge_of_tendsto hlim ((eventually_ge_atTop n).mono fun m h ↦ monotone_graphEnergy hR f h)
  have hi := integrable_square (hf.continuous_deriv le_rfl) hK.deriv
  rw [energy_eq_deriv u hf hK he hu, intervalIntegral.integral_of_le hR.le] at *
  exact hn.trans (setIntegral_mono_set hi.integrableOn
    (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall fun _ hx ↦ hx.1))

private def vertexHalf (m n k : ℕ) : HalfLine :=
  ⟨vertex ((2:ℝ)^m) n k, by change 0 ≤ _; unfold vertex step; positivity⟩

private def graphOfBounded (m n : ℕ) (G : BoundedContinuousFunction HalfLine ℝ) : ℝ :=
  ∑ k ∈ Finset.range (2^n),
    (G (vertexHalf m n (k+1)) - G (vertexHalf m n k))^2 / step ((2:ℝ)^m) n

private theorem continuous_graphOfBounded (m n : ℕ) : Continuous (graphOfBounded m n) := by
  unfold graphOfBounded
  apply continuous_finsetSum
  intro k _
  have h₁ : Continuous (fun G : BoundedContinuousFunction HalfLine ℝ ↦ G (vertexHalf m n (k+1))) :=
    (BoundedContinuousFunction.evalCLM ℝ (vertexHalf m n (k+1))).continuous
  have h₂ : Continuous (fun G : BoundedContinuousFunction HalfLine ℝ ↦ G (vertexHalf m n k)) :=
    (BoundedContinuousFunction.evalCLM ℝ (vertexHalf m n k)).continuous
  exact ((h₁.sub h₂).pow 2).div_const _

/-- Every actual reflecting form vector has a continuous representative
whose dyadic energies are bounded by its actual form energy. -/
theorem exists_continuous_graph_rep (u : SpaceOfForm) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Ici 0) ∧
      (j u : HalfLine → ℝ) =ᵐ[μ] (fun x ↦ f x) ∧
      ∀ m n : ℕ, graphEnergy ((2:ℝ)^m) f n ≤ energy u u := by
  obtain ⟨U, hU, hlim⟩ := mem_closure_iff_seq_limit.mp (dense_testCore u)
  have hTests (n : ℕ) : ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧
      (∀ r, f (-r) = f r) ∧ (j (U n) : HalfLine → ℝ) =ᵐ[μ] fun x ↦ f x :=
    hU n
  choose F hFc hFK hFe hFu using hTests
  let G (n : ℕ) : BoundedContinuousFunction HalfLine ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x : HalfLine ↦ F n x)
      ((hFc n).continuous.comp continuous_subtype_val) ‖U n‖
      (core_sup_le (U n) (hFc n) (hFK n) (hFe n) (hFu n))
  have hGdist (n m : ℕ) : dist (G n) (G m) ≤ dist (U n) (U m) := by
    rw [dist_eq_norm, dist_eq_norm]
    apply (BoundedContinuousFunction.norm_le (norm_nonneg (U n-U m))).2
    intro x
    have hrep : (j (U n-U m) : HalfLine → ℝ) =ᵐ[μ] fun x ↦ F n x-F m x := by
      rw [map_sub]
      filter_upwards [Lp.coeFn_sub (j (U n)) (j (U m)), hFu n, hFu m] with y h hy hz
      exact h.trans (congrArg₂ Sub.sub hy hz)
    have he (r : ℝ) : (F n-F m) (-r) = (F n-F m) r := by
      change F n (-r)-F m (-r) = F n r-F m r
      rw [hFe n, hFe m]
    exact core_sup_le (U n-U m) ((hFc n).sub (hFc m)) ((hFK n).sub (hFK m)) he hrep x
  have hCG : CauchySeq G := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff'.mp hlim.cauchySeq ε hε
    exact ⟨N, fun n hn ↦ (hGdist n N).trans_lt (hN n hn)⟩
  obtain ⟨H,hH⟩ := cauchySeq_tendsto_of_complete hCG
  let f : ℝ → ℝ := fun r ↦ H ⟨|r|, abs_nonneg r⟩
  have hcont : Continuous f := H.continuous.comp (continuous_abs.subtype_mk _)
  have hfPos (x : HalfLine) : f x = H x := by
    change H ⟨|(x:ℝ)|, abs_nonneg _⟩ = H x
    congr 1
    apply Subtype.ext
    exact abs_of_nonneg x.property
  have hL2 : Tendsto (fun n ↦ j (U n)) atTop (𝓝 (j u)) :=
    ((j).continuous.continuousAt.tendsto).comp hlim
  have hfAE : (j u : HalfLine → ℝ) =ᵐ[μ] fun x ↦ f x := by
    obtain ⟨φ,hφ,hp⟩ := (tendstoInMeasure_of_tendsto_Lp hL2).exists_seq_tendsto_ae
    filter_upwards [hp, ae_all_iff.mpr hFu] with x hx hu
    have ht := ((BoundedContinuousFunction.evalCLM ℝ x).continuous.continuousAt.tendsto).comp
      (hH.comp hφ.tendsto_atTop)
    have heq : (fun i ↦ j (U (φ i)) x) = fun i ↦ G (φ i) x := funext fun i ↦ hu (φ i)
    rw [heq] at hx
    rw [hfPos]
    exact tendsto_nhds_unique hx ht
  refine ⟨f, hcont.continuousOn, hfAE, fun m n ↦ ?_⟩
  have hEval (n : ℕ) :
      energy (U n) (U n) = ‖U n‖^2 - ‖j (U n)‖^2 := by linarith [norm_sq (U n)]
  have hEvalLim : energy u u = ‖u‖^2 - ‖j u‖^2 := by linarith [norm_sq u]
  have hEng : Tendsto (fun n ↦ energy (U n) (U n)) atTop (𝓝 (energy u u)) := by
    simpa only [hEval, hEvalLim] using (hlim.norm.pow 2).sub (hL2.norm.pow 2)
  have hGl : Tendsto (fun i ↦ graphOfBounded m n (G i)) atTop (𝓝 (graphOfBounded m n H)) :=
    ((continuous_graphOfBounded m n).continuousAt.tendsto).comp hH
  have hsame : graphOfBounded m n H = graphEnergy ((2:ℝ)^m) f n := by
    unfold graphOfBounded graphEnergy
    apply Finset.sum_congr rfl
    intro k _
    have hk := (hfPos (vertexHalf m n k)).symm
    have hk' := (hfPos (vertexHalf m n (k+1))).symm
    change H (vertexHalf m n k) = f (vertex ((2:ℝ)^m) n k) at hk
    change H (vertexHalf m n (k+1)) = f (vertex ((2:ℝ)^m) n (k+1)) at hk'
    rw [hk, hk']
  rw [← hsame]
  apply le_of_tendsto_of_tendsto' hGl hEng
  intro i
  change graphEnergy ((2:ℝ)^m) (F i) n ≤ _
  exact core_graph_le (U i) (hFc i) (hFK i) (hFe i) (hFu i) (by positivity) n

end BCCK.ClosedHalfLineDyadicCompatibility

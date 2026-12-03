module
public import BCCK.EuclideanGaussianSchwartzForm
public import BCCK.EuclideanWeightedFourierApproximation

/-! # The actual Gaussian form has the usual compact smooth form core -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ContDiff SchwartzMap ENNReal NNReal
noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.EuclideanGaussianSmoothCore

open EuclideanGaussianHeat EuclideanGaussianClosedForm EuclideanGaussianSchwartzForm
open HeatResolventComplexification EuclideanWeightedFourierApproximation

variable (n : ℕ)
local notation "Xₙ" => Space n
local notation "νₙ" => (volume : Measure (Space n))
local notation "j" => inclusion n

private theorem realPart_toLp (g : 𝓢(Xₙ, ℂ)) :
    realPart νₙ (g.toLp 2 νₙ) = (SchwartzMap.postcompCLM Complex.reCLM g).toLp 2 νₙ := by
  apply Lp.ext
  filter_upwards [realPart_ae νₙ (g.toLp 2 νₙ),g.coeFn_toLp 2 νₙ,
    (SchwartzMap.postcompCLM Complex.reCLM g).coeFn_toLp 2 νₙ] with x hx hx' hx''
  rw [hx,hx',hx'']
  rfl

/-- Compactly supported smooth representatives are dense for the genuine closed
form norm, identifying the Gaussian form with the closure of the standard gradient form. -/
theorem dense_compact_smooth :
    Dense {u : SpaceOfForm n | ∃ g : Xₙ → ℝ,
      (j u : Xₙ → ℝ) =ᵐ[νₙ] g ∧ ContDiff ℝ ∞ g ∧ HasCompactSupport g} := by
  apply Dense.of_closure
  apply Metric.dense_iff.mpr
  intro u ε hε
  let f := ofReal νₙ (j u)
  have hF : Integrable (complexWeightedDensity n f) νₙ :=
    (mem_gaussianForm_iff n (j u)).mp ⟨u,rfl⟩
  obtain ⟨g,hg,herr⟩ := exists_schwartz_error n f hF ε hε
  obtain ⟨v,hv,hvn⟩ := realPart_exists_gaussianForm_norm_le n (g.toLp 2 νₙ-f) hg
  let gr := SchwartzMap.postcompCLM Complex.reCLM g
  have he : v = lift n gr-u := by
    apply injective_inclusion n
    change j v = _ at hv
    rw [hv,map_sub,map_sub,inclusion_lift,realPart_toLp]
    dsimp only [f,gr]
    rw [HeatResolventComplexification.realPart_ofReal]
  refine ⟨lift n gr,?_,lift_mem_closure_compact_core n gr⟩
  apply Metric.mem_ball.mpr
  rw [dist_eq_norm,← he]
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (hvn.trans_lt herr)

/-- The same closed form has dense inclusion in the entire original real Lebesgue L². -/
theorem dense_inclusion : DenseRange j := by
  have h : Dense {f : Lp ℝ 2 νₙ | ∃ g : Xₙ → ℝ,
      (f : Xₙ → ℝ) =ᵐ[νₙ] g ∧ HasCompactSupport g ∧ ContDiff ℝ ∞ g} :=
    Lp.dense_hasCompactSupport_contDiff (by norm_num)
  apply h.mono
  rintro f ⟨g,hfg,hgc,hg⟩
  obtain ⟨u,hu⟩ := EuclideanGaussianTestFunctions.exists_test n g (hg.of_le (by simp)) hgc
  exact ⟨u,Lp.ext (hu.trans hfg.symm)⟩

end BCCK.EuclideanGaussianSmoothCore

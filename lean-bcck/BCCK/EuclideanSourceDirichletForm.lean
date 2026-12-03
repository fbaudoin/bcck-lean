module
public import BCCK.SourceDirichletFormContract
public import BCCK.EuclideanGaussianSmoothCore
public import BCCK.EuclideanGaussianStrongLocality

/-! # The Euclidean gradient closure realizes the complete standing form clauses -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ContDiff ENNReal NNReal InnerProductSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.EuclideanSourceDirichletForm

open EuclideanGaussianHeat EuclideanGaussianClosedForm
variable (n : ℕ)
local notation "Xₙ" => Space n
local notation "μ" => (volume : Measure (Space n))
local notation "j" => inclusion n

/-- The actual Euclidean form realizes the Dirichlet, regularity and strong
locality clauses on the same original Lebesgue classes. -/
theorem form :
    SourceDirichletFormContract.Dirichlet μ j ∧ SourceDirichletFormContract.Regular μ j ∧
      SourceDirichletFormContract.StronglyLocal μ j := by
  refine ⟨⟨EuclideanGaussianSchwartzForm.injective_inclusion n,
    EuclideanGaussianSmoothCore.dense_inclusion n, ?_, ?_⟩, ⟨?_,?_⟩, ?_⟩
  · intro u
    exact ResolventEnergySpace.completedEnergy_nonneg _ _ _ _ u
  · intro u
    let φ := fun x : ℝ ↦ max 0 (min x 1)
    have hφ : LipschitzWith 1 φ := (LipschitzWith.id.min_const 1).const_max 0
    exact EuclideanGaussianTestFunctions.normal_contraction n φ hφ
      (by norm_num [φ]) u
  · apply (EuclideanGaussianSmoothCore.dense_compact_smooth n).mono
    rintro u ⟨f,hu,hf,hc⟩
    exact ⟨f,hu,hf.continuous,hc⟩
  · intro f hf hc ε hε
    obtain ⟨u,g,hu,hg,hgc,_,happ⟩ :=
      EuclideanGaussianTestFunctions.exists_uniform_approximation n f hf hc ε hε
    exact ⟨u,g,hu,hg.continuous,hgc,happ⟩
  · intro u v _ hv U hU hsub c hc
    exact EuclideanGaussianStrongLocality.strongLocality n u v
      (SourceDirichletFormContract.support μ (j v)) U hv hU hsub c hc
      (SourceDirichletFormContract.ae_zero_off_support μ (j v))

end BCCK.EuclideanSourceDirichletForm

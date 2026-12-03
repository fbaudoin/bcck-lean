module
public import BCCK.SourceDirichletFormContract
public import BCCK.GasketRegularDirichletForm

/-! # The original infinite gasket realizes the same standing Dirichlet form clauses -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace BCCK.GasketDilationSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.GasketSourceDirichletForm

open GasketDilationSpace GasketNormalizedMeasure GasketInfiniteEnergyDomain
open GasketEnergyHilbert GasketRegularDirichletForm
local notation "μ" => normalized

private theorem values_spec (u : Domain) :
    (inclusion u : Space → ℝ) =ᵐ[μ] values u ∧ Continuous (values u) := by
  obtain ⟨h,hc,_,he⟩ := representative_spec (toSubmodule u)
  have he' : h.toLp (values u) = inclusion u := he
  exact ⟨by rw [← he']; exact h.coeFn_toLp, hc⟩

/-- The actual cell-energy form satisfies the standing closed Dirichlet,
regularity and locality clauses on the normalized intrinsic measure. -/
theorem form :
    SourceDirichletFormContract.Dirichlet μ inclusion ∧
      SourceDirichletFormContract.Regular μ inclusion ∧
      SourceDirichletFormContract.StronglyLocal μ inclusion := by
  refine ⟨⟨inclusion_injective,dense_inclusion,nonnegative,?_⟩, ⟨?_,?_⟩, ?_⟩
  · intro u
    obtain ⟨v,hv,he⟩ := markov u
    refine ⟨v,?_,he⟩
    filter_upwards [(values_spec u).1,(values_spec v).1] with x hx hx'
    change inclusion v x = max 0 (min (inclusion u x) 1)
    rw [hx,hx',hv]
  · apply compact_core_dense.mono
    intro u hu
    exact ⟨values u,(values_spec u).1,(values_spec u).2,hu⟩
  · intro f hf hfc ε hε
    obtain ⟨u,huc,hU⟩ := compact_core_uniform_approximation (⟨f,hf⟩ : C(Space,ℝ)) hfc ε hε
    exact ⟨u,values u,(values_spec u).1,(values_spec u).2,huc,hU⟩
  · intro u v _ hvc U hU hsub c hc
    let : (μ).IsOpenPosMeasure := GasketInfiniteEnergyDomain.openPos
    have hv := SourceDirichletFormContract.support_eq_tsupport μ (inclusion v) (values v)
      (values_spec v).2 (values_spec v).1
    rw [hv] at hvc hsub
    have hea : values u =ᵐ[(μ).restrict U] (fun _ ↦ c) := by
      apply (ae_restrict_iff' hU.measurableSet).mpr
      filter_upwards [hc,(values_spec u).1] with x hx hu huU
      exact hu.symm.trans (hx huU)
    have hpoint := Measure.eqOn_open_of_ae_eq hea hU (values_spec u).2.continuousOn continuousOn_const
    exact strongly_local u v hvc U hU hsub c hpoint

end BCCK.GasketSourceDirichletForm

module
public import BCCK.StandingAssumption
public import BCCK.GasketSourceDirichletForm
public import BCCK.GasketEuclideanHeatBounds
public import BCCK.GasketSourceHeatData
public import BCCK.GasketCanonicalUsualMarkov

/-! # The infinite Sierpiński gasket satisfies the standing assumption

The canonical Dirichlet form, normalized measure, heat kernel and diffusion of the infinite
gasket are an instance of `StandingAssumption`, with `d_h = log 3 / log 2` and
`d_w = log 5 / log 2`. In particular the assumption is satisfiable with `d_w > 2`, and
Theorems A–D of `BCCK.Paper.Statements` apply to the gasket.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal BCCK.GasketDilationSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.GasketStanding
open GasketDilationSpace GasketDimensions GasketNormalizedMeasure GasketCanonicalStrongMarkov

theorem exists_standingAssumption :
    ∃ S : StandingAssumption Space C(ℝ≥0,Space) GasketEnergyHilbert.Domain,
      S.μ = normalized ∧ S.dh = hausdorff ∧ S.dw = walk ∧ S.p = GasketCanonicalHeat.kernel := by
  obtain ⟨v, V, hv, hV, hVol⟩ := GasketEuclideanHeatBounds.ahlfors
  obtain ⟨c, C, hc, hC, hSG⟩ := GasketEuclideanHeatBounds.subgaussian
  exact ⟨{
    μ := normalized
    dh := hausdorff
    dw := walk
    dh_pos := positive_hausdorff
    two_le_dw := two_le_walk
    cμ := v
    Cμ := V
    cμ_pos := hv
    Cμ_pos := hV
    volume_lower := fun x R hR ↦ (hVol x R hR).1
    volume_upper := fun x R hR ↦ (hVol x R hR).2
    p := GasketCanonicalHeat.kernel
    p_continuous := GasketCanonicalHeat.continuousOn_kernel
    cp := c
    Cp := C
    cp_pos := hc
    Cp_pos := hC
    p_lower := fun t ht x y ↦ by simpa only [neg_div] using (hSG t ht x y).1
    p_upper := fun t ht x y ↦ by simpa only [neg_div] using (hSG t ht x y).2
    semigroup := GasketSourceHeatData.semigroupData
    form := GasketEnergyHilbert.inclusion
    dirichlet := GasketSourceDirichletForm.form.1
    regular := GasketSourceDirichletForm.form.2.1
    stronglyLocal := GasketSourceDirichletForm.form.2.2
    associated := ClosedFormResolvent.weak_graph GasketEnergyHilbert.inclusion
      GasketRegularDirichletForm.dense_inclusion
    law := GasketMeasurablePathKernel.law
    law_probability := fun x ↦
      inferInstanceAs (IsProbabilityMeasure (GasketMeasurablePathKernel.law x))
    path := state
    measurable_path := StrongMarkovStateProperty.measurable_process_of_continuous_paths state
      measurable_state state_continuous
    filtration := filtration
    adapted_path := GasketCanonicalUsualMarkov.adapted_state
    transition := GasketTransitionLawIntegration.transition_density
    strongMarkov := StrongMarkovStateProperty.finiteStoppingConditional_of_state
      GasketMeasurablePathKernel.law filtration state strongMarkov
    continuous_path := fun _ ↦ Eventually.of_forall state_continuous }, rfl, rfl, rfl, rfl⟩

end BCCK.GasketStanding

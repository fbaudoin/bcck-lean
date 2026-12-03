module

public import BCCK.FiniteDirectedVolterraGlobal

/-! # The literal component equation for every time on one original event -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators
noncomputable section
set_option quotPrecheck false

namespace BCCK.FiniteDirectedVolterraLiteralSolution

variable {H Ω V : Type*} [Fintype V] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
  (A : V → V → ℝ) (sig : V → ℝ) (dir : V → H) (hdir : ∀ i, ‖dir i‖ = 1)

local notation "ν" => PAM.HilbertStepEnergy.timeMeasure.prod P
local notation "Scalar" => lpMeas ℝ ℝ D.filtration.predictable 2 ν
local notation "I" => GivenItoVolterra.process D basis
local notation "Cl" => FiniteHorizonScalarProcessL2.clip
local notation "Tgrid" => FiniteHorizonSqrtGrid.time

/-- The original continuous signed path and its physical directional integrals. -/
def SolutionExists (c : ℝ≥0) (hc : 0 < c) (b : V → (V → ℝ) → ℝ) : Prop :=
    ∃ U : V → ℝ≥0 → Ω → ℝ,
    ∃ g : ℕ → V → GivenChronologicalCreation.Target D,
      (∀ i, StronglyAdapted D.filtration (U i)) ∧
      (∀ n i, (g n i).val =ᵐ[ν] fun q ↦ (sig i * Cl ((Tgrid) c n) (U i) q) • dir i) ∧
      (∀ᵐ ω ∂P, ∀ i, Continuous (fun s ↦ U i s ω) ∧ U i 0 ω = 1 ∧ ∀ t : ℝ≥0,
        IntegrableOn (fun r : ℝ ↦ b i (fun j ↦ U j r.toNNReal ω)) (Ioc 0 (t:ℝ)) ∧
        U i t ω = 1 + (∫ r in Ioc (0:ℝ) (t:ℝ), b i (fun j ↦ U j r.toNNReal ω)) +
          (I) (g (FiniteDirectedVolterraGlobal.index c hc t) i) t ω)

include hdir in
/-- The physical drift and the original directional Itô primitive give the component
equation on a common event for every finite time. The integrand is the unchanged
original physical coefficient on each finite prefix. -/
theorem exists_solution (c : ℝ≥0) (hc : 0 < c) (f : ℝ≥0 → Scalar)
    (hf : ∀ T, (f T).val =ᵐ[ν] Cl T (fun _ _ ↦ 1))
    (hsmall : (c:ℝ)*(∑ i, ∑ j, |A i j|) + Real.sqrt c * (∑ i, |sig i|) < 1)
    (b : V → (V → ℝ) → ℝ) (hb : ∀ i v, b i v = ∑ j, A i j * v j) :
    SolutionExists D basis sig dir c hc b := by
  obtain ⟨U, g, hpath, hA, hg, hsol⟩ :=
    FiniteDirectedVolterraGlobal.exists_solution D basis A sig dir hdir c hc f hf hsmall
  refine ⟨U, g, hA, hg, ?_⟩
  filter_upwards [hpath, hsol] with ω hcU hω
  intro i
  refine ⟨hcU i, (hω 0 i).1, fun t ↦ ⟨?_, ?_⟩⟩
  · have hbc : Continuous (b i) := by
      rw [show b i = (fun v ↦ ∑ j, A i j * v j) from funext (hb i)]
      exact continuous_finsetSum _ (fun j _ ↦ continuous_const.mul (continuous_apply j))
    exact (hbc.comp (continuous_pi (fun j ↦ (hcU j).comp continuous_real_toNNReal))).integrableOn_Ioc
  · let n := FiniteDirectedVolterraGlobal.index c hc t
    have ht : t ≤ (Tgrid) c n := (FiniteDirectedVolterraGlobal.index_spec c hc t).le
    simpa only [hb] using (hω n i).2 t ht

end BCCK.FiniteDirectedVolterraLiteralSolution

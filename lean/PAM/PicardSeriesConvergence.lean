module

public import PAM.PicardMomentSeries
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Uniform finite-horizon convergence of the actual iterated Itô series

Uniformity includes all physical vertices, without imposing a topology or
countability assumption on them. No tensor-chaos identification is used.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal Topology

noncomputable section

namespace PAM.PicardConstruction

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)
variable (β L : ℝ) (hL : 0 ≤ L) (hd : ∀ y, N.covariance y y ≤ L)

/-- The constructed L² series converges uniformly over every time horizon and
all physical vertices, as a net over finite subsets of the order indices. -/
theorem tendstoUniformlyOn_term_finset (f : G.Bounded) (T : ℝ≥0) :
    TendstoUniformlyOn
      (fun F : Finset ℕ ↦ fun p : ℝ≥0 × V ↦
        ∑ n ∈ F, (term G N β L hL hd f n).sectionLp p.1 p.2)
      (fun p ↦ (field G N β L hL hd f).sectionLp p.1 p.2)
      atTop {p | p.1 ≤ T} := by
  simp_rw [field_sectionLp]
  exact tendstoUniformlyOn_tsum (summable_normMajorant G β L hL f T)
    (fun n p hp ↦ term_norm_le G N β L hL hd f T n p.1 hp p.2)

/-- The usual successive partial sums converge in the same uniform L² sense. -/
theorem tendstoUniformlyOn_term_partialSum (f : G.Bounded) (T : ℝ≥0) :
    TendstoUniformlyOn
      (fun k : ℕ ↦ fun p : ℝ≥0 × V ↦
        ∑ n ∈ Finset.range k, (term G N β L hL hd f n).sectionLp p.1 p.2)
      (fun p ↦ (field G N β L hL hd f).sectionLp p.1 p.2)
      atTop {p | p.1 ≤ T} := by
  simp_rw [field_sectionLp]
  exact tendstoUniformlyOn_tsum_nat (summable_normMajorant G β L hL f T)
    (fun n p hp ↦ term_norm_le G N β L hL hd f T n p.1 hp p.2)

/-- The same uniform convergence holds to every actual mild solution in the
original finite-horizon class, under exactly the finite diagonal assumption. -/
theorem solution_tendstoUniformlyOn_term_partialSum (f : G.Bounded)
    (S : MildSolution.Solution G N f β)
    (hfin : Covariance.diagonalBound N.covariance < ⊤) (T : ℝ≥0) :
    TendstoUniformlyOn
      (fun k : ℕ ↦ fun p : ℝ≥0 × V ↦
        ∑ n ∈ Finset.range k, (term G N β L hL hd f n).sectionLp p.1 p.2)
      (fun p ↦ S.field.sectionLp p.1 p.2)
      atTop {p | p.1 ≤ T} := by
  have he : (fun p : ℝ≥0 × V ↦ S.field.sectionLp p.1 p.2) =
      (fun p ↦ (field G N β L hL hd f).sectionLp p.1 p.2) := by
    funext p
    exact S.sectionLp_eq_of_diagonalBound_lt_top (solution G N β L hL hd f)
      hfin p.1 p.2
  rw [he]
  exact tendstoUniformlyOn_term_partialSum G N β L hL hd f T

end PAM.PicardConstruction

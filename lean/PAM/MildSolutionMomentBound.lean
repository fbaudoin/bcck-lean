module

public import PAM.MildSolutionUniqueness
public import PAM.BoundedStochasticConvolutionMoments
public import PAM.SharpStochasticConvolution

/-!
# The exact exponential second-moment upper bound for actual mild solutions

The real covariance constant is the `toReal` value of the original extended
diagonal supremum, after its finiteness is assumed. The comparison uses only
continuous deterministic majorants and the existing finite-horizon moment
class; it does not assume measurability of a spatial supremum.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal Topology

noncomputable section

namespace PAM.MildSolution.Solution

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable {G : LocallyFiniteGraph.WeightedGraph V} {N : IntrinsicSimpleIntegral.Noise Ω V μ}
variable {f : G.Bounded} {β : ℝ}

/-- Every actual mild solution under the finite original extended diagonal bound
has the manuscript's sharp exponential second-moment bound in L². -/
theorem norm_sectionLp_sq_le_exp (S : Solution G N f β)
    (hfin : Covariance.diagonalBound N.covariance < ⊤) (t : ℝ≥0) (x : V) :
    ‖S.field.sectionLp t x‖ ^ 2 ≤
      ‖f‖ ^ 2 * Real.exp (β ^ 2 * (Covariance.diagonalBound N.covariance).toReal * t) := by
  let L := (Covariance.diagonalBound N.covariance).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hd : ∀ y, N.covariance y y ≤ L :=
    Covariance.diag_le_toReal_diagonalBound hfin
  obtain ⟨M, hM, hbound⟩ := S.field.momentBound t
  have hresult := VolterraMajorant.le_exp_of_majorants
    (fun s y ↦ ‖S.field.sectionLp s y‖ ^ 2) t M (‖f‖ ^ 2) (β ^ 2 * L)
    hM (sq_nonneg _) (mul_nonneg (sq_nonneg _) hL)
    (fun s hs y ↦ (S.field.norm_sectionLp_sq s y).trans_le (hbound s hs y)) ?_
  · exact hresult t (le_refl _) x
  · intro B hB hBn hD s hs y
    have hi : IntegrableOn (fun r : ℝ≥0 ↦ B r) (Ioc 0 s)
        HilbertStepEnergy.timeMeasure :=
      (NNRealTimeIntegral.integrableOn_iff_intervalIntegrable B s).mpr
        (hB.intervalIntegrable _ _)
    have hBp : ∀ r ∈ Ioc 0 s, 0 ≤ B r := by
      intro r hr
      exact hBn r ⟨r.coe_nonneg, show (r : ℝ) ≤ t from hr.2.trans hs⟩
    have hsec : S.field.sectionLp s y = heatTerm G N f s y +
        BoundedStochasticConvolution.convolution G N S.field β s y := by
      have he := S.sectionLp_sub_heatTerm_eq_convolution L hL hd s y
      rw [sub_eq_iff_eq_add] at he
      exact he.trans (add_comm _ _)
    calc
      _ = (G.boundedHeatOperator s f y).re ^ 2 +
          ‖BoundedStochasticConvolution.convolution G N S.field β s y‖ ^ 2 := by
        rw [hsec, BoundedStochasticConvolution.norm_heatTerm_add_convolution_sq
          G N f S.field β s y L hL hd]
      _ ≤ ‖f‖ ^ 2 + β ^ 2 * L * ∫ r in Ioc 0 s, B r
          ∂HilbertStepEnergy.timeMeasure := add_le_add
        (by simpa only [← BoundedStochasticConvolution.norm_heatTerm_sq G N f s y] using
          BoundedStochasticConvolution.norm_heatTerm_sq_le G N f s y)
        (BoundedStochasticConvolution.norm_convolution_sq_le_sharp G N S.field β s y
          L hL hd (fun r ↦ B r) hBp hi (fun r hr z ↦
            (S.field.norm_sectionLp_sq r z).symm.trans_le (hD r (hr.2.trans hs) z)))

/-- The upper-bound part of manuscript `eq:L2_moment`, for the original predictable
scalar representative at every fixed deterministic time and vertex. -/
theorem moment_le_exp (S : Solution G N f β)
    (hfin : Covariance.diagonalBound N.covariance < ⊤) (t : ℝ≥0) (x : V) :
    (∫ ω, (S.value t x ω) ^ 2 ∂μ) ≤
      ‖f‖ ^ 2 * Real.exp (β ^ 2 * (Covariance.diagonalBound N.covariance).toReal * t) := by
  change (∫ ω, (S.field.value t x ω) ^ 2 ∂μ) ≤ _
  rw [← S.field.norm_sectionLp_sq]
  exact S.norm_sectionLp_sq_le_exp hfin t x

end PAM.MildSolution.Solution

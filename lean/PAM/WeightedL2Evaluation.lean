module

public import PAM.WeightedL2

/-!
# Point evaluations in the original weighted vertex coordinates

`Hilbert` stores square-root-mass-scaled coordinates. Evaluation of the physical
function `value` divides by that vertex's square-root mass. Each such evaluation
is bounded, with its own constant; no uniform bound on the vertex masses is used.
-/

@[expose] public section

namespace PAM.LocallyFiniteGraph
namespace WeightedGraph

noncomputable section

variable {V : Type*} (G : WeightedGraph V)

/-- Evaluation of the physical function at one vertex, as a continuous complex linear map. -/
def pointEvaluation (x : V) : G.Hilbert →L[ℂ] ℂ :=
  (G.rootMass x : ℂ)⁻¹ • lp.evalCLM ℂ (fun _ : V ↦ ℂ) 2 x

/-- The bounded evaluation map uses original vertex values, rather than scaled coordinates. -/
@[simp] theorem pointEvaluation_apply (x : V) (u : G.Hilbert) :
    G.pointEvaluation x u = G.value u x := by
  change (G.rootMass x : ℂ)⁻¹ * u x = u x / (G.rootMass x : ℂ)
  rw [div_eq_mul_inv, mul_comm]

/-- Point evaluation has a bound depending only on the mass at the evaluated vertex. -/
theorem norm_value_le (u : G.Hilbert) (x : V) :
    ‖G.value u x‖ ≤ ‖u‖ / G.rootMass x := by
  rw [value, norm_div, Complex.norm_of_nonneg (G.rootMass_pos x).le]
  exact div_le_div_of_nonneg_right (lp.norm_apply_le_norm (by norm_num) u x)
    (G.rootMass_pos x).le

/-- An equivalent form of the pointwise bound, without division. -/
theorem rootMass_mul_norm_value_le (u : G.Hilbert) (x : V) :
    G.rootMass x * ‖G.value u x‖ ≤ ‖u‖ := by
  have h := (le_div_iff₀ (G.rootMass_pos x)).mp (G.norm_value_le u x)
  simpa only [mul_comm] using h

/-- A bound for the operator norm of physical evaluation. -/
theorem norm_pointEvaluation_le (x : V) :
    ‖G.pointEvaluation x‖ ≤ (G.rootMass x)⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (G.rootMass_pos x).le)
  intro u
  simpa only [pointEvaluation_apply, div_eq_mul_inv, mul_comm] using G.norm_value_le u x

/-- The evaluation bound is sharp, as witnessed by a vector supported at the chosen vertex. -/
theorem norm_pointEvaluation (x : V) :
    ‖G.pointEvaluation x‖ = (G.rootMass x)⁻¹ := by
  classical
  apply le_antisymm (G.norm_pointEvaluation_le x)
  have h := (G.pointEvaluation x).le_opNorm (lp.single 2 x (1 : ℂ))
  simpa only [pointEvaluation_apply, value, lp.single_apply_self, norm_div, norm_inv, norm_one,
    Complex.norm_of_nonneg (G.rootMass_pos x).le,
    lp.norm_single (by norm_num : (0 : ENNReal) < 2), mul_one, one_div] using h

/-- Physical point evaluation is continuous in the weighted Hilbert norm. -/
theorem continuous_value (x : V) : Continuous (fun u : G.Hilbert ↦ G.value u x) := by
  have h : Continuous (fun u : G.Hilbert ↦ G.pointEvaluation x u) :=
    (G.pointEvaluation x).continuous
  simpa only [pointEvaluation_apply] using h

end

end WeightedGraph
end PAM.LocallyFiniteGraph

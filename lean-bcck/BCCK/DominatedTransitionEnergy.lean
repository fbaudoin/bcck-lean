module
public import BCCK.NormalContractionEnergy
/-! # Signed finite-energy comparison from genuine transition domination

Both transition marginals are dominated by the SAME possibly infinite spatial
measure. A smaller joint transition measure yields full energy at most twice
smaller-transition energy, for every signed L² function. The absolute-value
contraction and all cross integrability are derived, not supplied as premises.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace BCCK.DominatedTransitionEnergy
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (π ν : Measure (X × X))
  (hfst : π.map Prod.fst ≤ μ) (hsnd : π.map Prod.snd ≤ μ) (hν : ν ≤ π)

include hfst hsnd hν in
/-- Literal joint-measure domination controls energy of arbitrary signed square-integrable data. -/
theorem signed_energy_le {f : X → ℝ} (hf : MemLp f 2 μ) :
    NormalContractionEnergy.energy μ π f ≤ 2 * NormalContractionEnergy.energy μ ν f := by
  have nf : ν.map Prod.fst ≤ μ := (Measure.map_mono hν measurable_fst).trans hfst
  have ns : ν.map Prod.snd ≤ μ := (Measure.map_mono hν measurable_snd).trans hsnd
  have ha : LipschitzWith 1 (fun a : ℝ ↦ |a|) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using abs_abs_sub_abs_le_abs_sub a b
  have hfabs : MemLp (fun x ↦ |f x|) 2 μ := ha.comp_memLp (abs_zero) hf
  have hip := NormalContractionEnergy.integrable_cross μ π hfst hsnd hf
  have hin := NormalContractionEnergy.integrable_cross μ ν nf ns hf
  have hiap := NormalContractionEnergy.integrable_cross μ π hfst hsnd hfabs
  have hian := NormalContractionEnergy.integrable_cross μ ν nf ns hfabs
  have habs := NormalContractionEnergy.energy_comp_le μ ν nf ns _ ha abs_zero hf
  have hzero : 0 ≤ NormalContractionEnergy.energy μ π (fun x ↦ |f x|) := by
    have hz := NormalContractionEnergy.energy_comp_le μ π hfst hsnd (fun _ : ℝ ↦ 0)
      ((LipschitzWith.const (0 : ℝ)).weaken (by norm_num)) rfl hfabs
    simpa only [NormalContractionEnergy.energy,Function.comp_def,zero_pow (by decide : 2 ≠ 0),
      zero_mul,integral_zero,sub_zero] using hz
  have hi := integral_mono_measure hν
    (Eventually.of_forall (fun q : X × X ↦ by
      change 0 ≤ f q.1 * f q.2 + |f q.1| * |f q.2|
      have he : |f q.1 * f q.2| = |f q.1| * |f q.2| := abs_mul _ _
      linarith [neg_abs_le (f q.1 * f q.2)])) (hip.add hiap)
  dsimp only [Pi.add_apply] at hi
  rw [integral_add hin hian,integral_add hip hiap] at hi
  dsimp only [NormalContractionEnergy.energy,Function.comp_def] at habs hzero ⊢
  simp only [sq_abs] at habs hzero
  linarith
end BCCK.DominatedTransitionEnergy

module
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Data.Finset.NatAntidiagonal

/-! # Full Cauchy product for absolutely summable original bilinear series -/

@[expose] public section
open Finset
open scoped Topology
namespace BCCK.BilinearSeries

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [CompleteSpace G] (L : E →L[ℝ] F →L[ℝ] G)
  (f : ℕ → E) (g : ℕ → F)

omit [CompleteSpace G] in
/-- A summable product majorant gives an actual absolutely summable double series. -/
theorem summable_norm_product (hf : Summable fun n ↦ ‖f n‖) (hg : Summable fun n ↦ ‖g n‖) :
    Summable (fun k : ℕ × ℕ ↦ ‖L (f k.1) (g k.2)‖) := by
  apply ((hf.mul_left ‖L‖).mul_of_nonneg hg (fun _ ↦ mul_nonneg (norm_nonneg L) (norm_nonneg (f _)))
    (fun _ ↦ norm_nonneg _)).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
  exact fun k ↦ L.le_opNorm₂ (f k.1) (g k.2)

/-- Actual product of two absolute sums on arbitrary real Banach codomain. -/
theorem hasSum_product {u : E} {v : F} (hf : HasSum f u) (hg : HasSum g v)
    (hf' : Summable fun n ↦ ‖f n‖) (hg' : Summable fun n ↦ ‖g n‖) :
    HasSum (fun k : ℕ × ℕ ↦ L (f k.1) (g k.2)) (L u v) := by
  have h := (Summable.of_norm (summable_norm_product L f g hf' hg')).hasSum
  have hrow : ∀ k, HasSum (fun j ↦ L (f k) (g j)) (L (f k) v) :=
    fun k ↦ (L (f k)).hasSum hg
  have he := (h.prod_fiberwise hrow).unique ((L.flip v).hasSum hf)
  exact he ▸ h

/-- Group the genuine absolute double series by total degree, including degree zero. -/
theorem hasSum_antidiagonal {u : E} {v : F} (hf : HasSum f u) (hg : HasSum g v)
    (hf' : Summable fun n ↦ ‖f n‖) (hg' : Summable fun n ↦ ‖g n‖) :
    HasSum (fun n ↦ ∑ k ∈ Finset.HasAntidiagonal.antidiagonal n, L (f k.1) (g k.2)) (L u v) := by
  let e : (Σ n : ℕ, Finset.HasAntidiagonal.antidiagonal n) ≃ ℕ × ℕ := HasAntidiagonal.sigmaAntidiagonalEquivProd
  have h := e.hasSum_iff.mpr (hasSum_product L f g hf hg hf' hg')
  apply HasSum.sigma h
  intro n
  rw [← sum_finset_coe]
  exact hasSum_fintype _
end BCCK.BilinearSeries

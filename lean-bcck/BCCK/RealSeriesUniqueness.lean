module
public import Mathlib.Analysis.Analytic.Uniqueness

/-! # Equality of original Banach-valued coefficients from a real power series -/

@[expose] public section
open Filter
open scoped Topology
namespace BCCK.RealSeriesUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem coefficients_eq (f : ℝ → E) (a b : ℕ → E)
    (ha : ∀ᶠ r : ℝ in 𝓝 0, HasSum (fun n ↦ r^n • a n) (f r))
    (hb : ∀ᶠ r : ℝ in 𝓝 0, HasSum (fun n ↦ r^n • b n) (f r)) : a = b := by
  let A : FormalMultilinearSeries ℝ ℝ E := fun n ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (a n)
  let B : FormalMultilinearSeries ℝ ℝ E := fun n ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (b n)
  have hA (n : ℕ) : A.coeff n = a n := by
    simp [A,FormalMultilinearSeries.coeff,ContinuousMultilinearMap.mkPiRing_apply]
  have hB (n : ℕ) : B.coeff n = b n := by
    simp [B,FormalMultilinearSeries.coeff,ContinuousMultilinearMap.mkPiRing_apply]
  have ha' : HasFPowerSeriesAt f A 0 := hasFPowerSeriesAt_iff.mpr (by simpa only [hA,zero_add] using ha)
  have hb' : HasFPowerSeriesAt f B 0 := hasFPowerSeriesAt_iff.mpr (by simpa only [hB,zero_add] using hb)
  have he := ha'.eq_formalMultilinearSeries hb'
  funext n
  exact (hA n).symm.trans ((congrArg (fun p : FormalMultilinearSeries ℝ ℝ E ↦ p.coeff n) he).trans (hB n))

end BCCK.RealSeriesUniqueness

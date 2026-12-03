module
public import BCCK.WickCoefficientAddition
public import BCCK.GivenWickPolynomial

/-! # Actual same-noise diagonal chaos coefficients add by an orthogonal Cauchy product -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal InnerProductSpace
noncomputable section
namespace BCCK.GivenWickOrthogonalAddition

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

/-- The actual normalized original coefficients satisfy the orthogonal addition law on original Ω. -/
theorem term_add_ae (u v : TemporalNoise.Space H) (huv : inner ℝ u v = 0) (n : ℕ) :
    (GivenWickSeries.term D basis (u+v) n : Ω → ℝ) =ᵐ[P]
      (fun ω ↦ ∑ ij ∈ Finset.antidiagonal n,
        GivenWickSeries.term D basis u ij.1 ω * GivenWickSeries.term D basis v ij.2 ω) := by
  have hnorm : ‖u+v‖^2 = ‖u‖^2 + ‖v‖^2 := by
    rw [norm_add_sq_real,huv]
    ring
  filter_upwards [GivenWickPolynomial.term_ae D basis (u+v) n, D.add_ae u v,
    ae_all_iff.mpr (GivenWickPolynomial.term_ae D basis u),
    ae_all_iff.mpr (GivenWickPolynomial.term_ae D basis v)] with ω hu hv h₁ h₂
  simp only [Pi.add_apply] at hv
  rw [hu,hv,hnorm,WickCoefficientAddition.coefficient_add]
  apply Finset.sum_congr rfl
  intro ij _
  rw [h₁ ij.1,h₂ ij.2]

end BCCK.GivenWickOrthogonalAddition

module

public import BCCK.PredictableIntegralMean

/-! # Orthogonality of future integrals to the completed past

Actual future rows, and their closed physical span, have zero pairing with
all square-integrable completed-past tests. No martingale or conditional
expectation property is postulated.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace BCCK.FutureIntegralOrthogonality
open ElementaryTemporalIntegral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

omit [CompleteSpace H] in
/-- The actual future increment product is orthogonal to every completed-past test. -/
theorem row_past_pairing (s a b : ℝ≥0) (hsa : s ≤ a) (v : H) (X : coefficients basis a)
    (Z : Lp ℝ 2 (IsonormalConstruction.law ι))
    (hZ : Measurable[TemporalNoise.filtration basis (s : ℝ)]
      (Z : IsonormalConstruction.Sample ι → ℝ)) :
    inner ℝ (integralMap basis a b v X) Z = 0 := by
  have hZa := hZ.mono ((TemporalNoise.filtration basis).mono hsa) le_rfl
  have hprod := X.property.1.mul hZa
  have hi := coefficient_independent_increment basis a b v
    (fun ω ↦ (X : IsonormalConstruction.Sample ι → ℝ) ω * Z ω) hprod
  have he := hi.integral_fun_mul_eq_mul_integral
    (X.property.2.aestronglyMeasurable.mul (Lp.aestronglyMeasurable Z))
    (Lp.aestronglyMeasurable (increment basis a b v))
  rw [mean_increment, mul_zero] at he
  rw [PAM.L2Pairing.inner_eq_integral_mul]
  calc
    _ = ∫ ω, ((X : IsonormalConstruction.Sample ι → ℝ) ω * Z ω) * increment basis a b v ω
        ∂IsonormalConstruction.law ι := by
      apply integral_congr_ae
      filter_upwards [integralMap_ae basis a b v X] with ω hω
      rw [hω]
      simp only [elementaryIntegral]
      ring
    _ = 0 := he

/-- The original completed-domain element represented by a single actual row. -/
def row (r : PredictableRowIntegral.Row basis) : PredictableRowIntegral.Completed basis :=
  ((SeparationQuotient.mk (Finsupp.single r (1 : ℝ)) : PredictableRowIntegral.NullQuotient basis) :
    PredictableRowIntegral.Completed basis)

/-- Its stochastic integral is exactly the originally constructed increment product. -/
theorem integral_row (r : PredictableRowIntegral.Row basis) :
    PredictableRowIntegral.integral basis (row basis r) =
      integralMap basis r.a r.b r.spatial r.coefficient := by
  rw [row, PredictableRowIntegral.integral_raw]
  simp only [PredictableRowIntegral.stochastic, Finsupp.linearCombination_single, one_smul]

/-- Actual future rows inside the one physical completion. -/
def futureRows (s : ℝ≥0) : Set (PredictableRowIntegral.Completed basis) :=
  {u | ∃ r : PredictableRowIntegral.Row basis, s ≤ r.a ∧ u = row basis r}

/-- Their closed physical span; no target stochastic norm is used to define this space. -/
def futureDomain (s : ℝ≥0) : Submodule ℝ (PredictableRowIntegral.Completed basis) :=
  (Submodule.span ℝ (futureRows basis s)).topologicalClosure

/-- Actual continuous L² pairing of integral values with a given original past test. -/
def pairing (Z : Lp ℝ 2 (IsonormalConstruction.law ι)) :
    PredictableRowIntegral.Completed basis →L[ℝ] ℝ :=
  (innerSL ℝ Z).comp (PredictableRowIntegral.integral basis).toContinuousLinearMap

/-- Future-domain orthogonality is derived by actual row centering and closed-kernel continuity. -/
theorem futureDomain_le_ker (s : ℝ≥0) (Z : Lp ℝ 2 (IsonormalConstruction.law ι))
    (hZ : Measurable[TemporalNoise.filtration basis (s : ℝ)]
      (Z : IsonormalConstruction.Sample ι → ℝ)) :
    futureDomain basis s ≤ (pairing basis Z).ker := by
  apply Submodule.topologicalClosure_minimal
  · apply Submodule.span_le.mpr
    rintro u ⟨r, hsr, rfl⟩
    change inner ℝ Z (PredictableRowIntegral.integral basis (row basis r)) = 0
    rw [integral_row, real_inner_comm]
    exact row_past_pairing basis s r.a r.b hsr r.spatial r.coefficient Z hZ
  · exact (pairing basis Z).isClosed_ker

/-- Every actual completed future field has zero stochastic cross moment with every original past test. -/
theorem future_integral_pairing (s : ℝ≥0) (u : PredictableRowIntegral.Completed basis)
    (hu : u ∈ futureDomain basis s) (Z : Lp ℝ 2 (IsonormalConstruction.law ι))
    (hZ : Measurable[TemporalNoise.filtration basis (s : ℝ)]
      (Z : IsonormalConstruction.Sample ι → ℝ)) :
    (∫ ω, PredictableRowIntegral.integral basis u ω * Z ω ∂IsonormalConstruction.law ι) = 0 := by
  have he := futureDomain_le_ker basis s Z hZ hu
  change inner ℝ Z (PredictableRowIntegral.integral basis u) = 0 at he
  rw [real_inner_comm, PAM.L2Pairing.inner_eq_integral_mul] at he
  exact he

end BCCK.FutureIntegralOrthogonality

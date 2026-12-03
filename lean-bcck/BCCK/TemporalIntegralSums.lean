module

public import BCCK.ElementaryTemporalIntegral

/-! # Chronological elementary stochastic integrals

Off-diagonal cancellation comes from the actual future increment's zero mean
and its independence from the completed past. Physical fields have disjoint
interval supports. These facts extend the constructed row isometry to sums.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal

noncomputable section
namespace BCCK.TemporalIntegralSums
open ElementaryTemporalIntegral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

omit [CompleteSpace H] in
/-- Each interval increment is measurable by every time after its right endpoint. -/
theorem measurable_increment_past (a b c : ℝ≥0) (hbc : b ≤ c) (v : H) :
    Measurable[TemporalNoise.filtration basis (c : ℝ)]
      (increment basis a b v : IsonormalConstruction.Sample ι → ℝ) := by
  apply TemporalNoise.measurable_noise_past
  exact TemporalNoise.supported_mono measurableSet_Ioc measurableSet_Iic
    (fun _ ht ↦ ht.2.trans (show (b : ℝ) ≤ c from hbc)) (interval_supported a b v)

omit [CompleteSpace H] in
/-- A completed-past coefficient times an interval increment is measurable at its endpoint. -/
theorem measurable_elementaryIntegral (a b c : ℝ≥0) (hac : a ≤ c) (hbc : b ≤ c)
    (v : H) (X : IsonormalConstruction.Sample ι → ℝ)
    (hX : Measurable[TemporalNoise.filtration basis (a : ℝ)] X) :
    Measurable[TemporalNoise.filtration basis (c : ℝ)] (elementaryIntegral basis a b v X) :=
  (hX.mono ((TemporalNoise.filtration basis).mono hac) le_rfl).mul
    (measurable_increment_past basis a b c hbc v)

omit [CompleteSpace H] in
/-- Chronological rows have zero cross moment, by actual centering and past/future independence. -/
theorem cross_moment (a b c d : ℝ≥0) (hab : a ≤ b) (hbc : b ≤ c) (v w : H)
    (X Y : IsonormalConstruction.Sample ι → ℝ)
    (hX : Measurable[TemporalNoise.filtration basis (a : ℝ)] X)
    (hY : Measurable[TemporalNoise.filtration basis (c : ℝ)] Y) :
    (∫ ω, elementaryIntegral basis a b v X ω * elementaryIntegral basis c d w Y ω
      ∂IsonormalConstruction.law ι) = 0 := by
  have hZ := (measurable_elementaryIntegral basis a b c (hab.trans hbc) hbc v X hX).mul hY
  have hi := coefficient_independent_increment basis c d w
    (fun ω ↦ elementaryIntegral basis a b v X ω * Y ω) hZ
  have he := hi.integral_fun_mul_eq_mul_integral
    (hZ.mono ((TemporalNoise.filtration basis).le (c : ℝ)) le_rfl |>.aestronglyMeasurable)
    (Lp.aestronglyMeasurable (increment basis c d w))
  simp only [mean_increment basis c d w, mul_zero] at he
  convert he using 1
  apply integral_congr_ae
  filter_upwards [] with ω
  simp only [elementaryIntegral]
  ring

omit [CompleteSpace H] in
/-- The stochastic L² rows are orthogonal on chronologically disjoint intervals. -/
theorem integralMap_orthogonal (a b c d : ℝ≥0) (hab : a ≤ b) (hbc : b ≤ c) (v w : H)
    (X : coefficients basis a) (Y : coefficients basis c) :
    inner ℝ (integralMap basis a b v X) (integralMap basis c d w Y) = 0 := by
  rw [PAM.L2Pairing.inner_eq_integral_mul]
  calc
    _ = ∫ ω, elementaryIntegral basis a b v X ω * elementaryIntegral basis c d w Y ω
        ∂IsonormalConstruction.law ι := by
      apply integral_congr_ae
      filter_upwards [integralMap_ae basis a b v X, integralMap_ae basis c d w Y] with ω hX hY
      rw [hX, hY]
    _ = 0 := cross_moment basis a b c d hab hbc v w X Y X.property.1 Y.property.1

omit [CompleteSpace H] in
/-- The physical L² fields are orthogonal because their actual time intervals are disjoint. -/
theorem fieldMap_orthogonal (a b c d : ℝ≥0) (hbc : b ≤ c) (v w : H)
    (X : coefficients basis a) (Y : coefficients basis c) :
    inner ℝ (fieldMap basis a b v X) (fieldMap basis c d w Y) = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [fieldMap_ae basis a b v X, fieldMap_ae basis c d w Y] with p hX hY
  rw [hX, hY]
  by_cases hp : p.1 ∈ Ioc (a : ℝ) b
  · have hnot : p.1 ∉ Ioc (c : ℝ) d := fun hc ↦
      (not_lt_of_ge (hp.2.trans (show (b : ℝ) ≤ c from hbc))) hc.1
    simp only [elementaryField, indicator_of_notMem hnot, inner_zero_right, Pi.zero_apply]
  · simp only [elementaryField, indicator_of_notMem hp, inner_zero_left, Pi.zero_apply]

/-- Actual finite chronological coefficient data. -/
abbrev Coefficients {n : ℕ} (a : Fin n → ℝ≥0) := ∀ i, coefficients basis (a i)

/-- Actual sum of physical row fields in original time-probability L². -/
def fieldSum {n : ℕ} (a b : Fin n → ℝ≥0) (v : Fin n → H) : Coefficients basis a →ₗ[ℝ]
    Lp H 2 (TemporalNoise.timeMeasure.prod (IsonormalConstruction.law ι)) :=
  ∑ i, (fieldMap basis (a i) (b i) (v i)).comp (LinearMap.proj i)

/-- Actual sum of constructed increment-product stochastic integrals. -/
def integralSum {n : ℕ} (a b : Fin n → ℝ≥0) (v : Fin n → H) : Coefficients basis a →ₗ[ℝ]
    Lp ℝ 2 (IsonormalConstruction.law ι) :=
  ∑ i, (integralMap basis (a i) (b i) (v i)).comp (LinearMap.proj i)

/-- Every pair of actual stochastic rows has the physical field's inner product. -/
theorem inner_rows {n : ℕ} (a b : Fin n → ℝ≥0) (v : Fin n → H)
    (hab : ∀ i, a i ≤ b i) (horder : ∀ i j, i < j → b i ≤ a j)
    (X : Coefficients basis a) (i j : Fin n) :
    inner ℝ (integralMap basis (a i) (b i) (v i) (X i))
      (integralMap basis (a j) (b j) (v j) (X j)) =
    inner ℝ (fieldMap basis (a i) (b i) (v i) (X i))
      (fieldMap basis (a j) (b j) (v j) (X j)) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [integralMap_orthogonal basis _ _ _ _ (hab i) (horder i j hij),
      fieldMap_orthogonal basis _ _ _ _ (horder i j hij)]
  · rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      norm_integralMap basis _ _ (hab i)]
  · rw [real_inner_comm, integralMap_orthogonal basis _ _ _ _ (hab j) (horder j i hji)]
    rw [real_inner_comm, fieldMap_orthogonal basis _ _ _ _ (horder j i hji)]

/-- Exact isometry for arbitrary finite chronological sums, derived from diagonal and cross moments. -/
theorem norm_integralSum {n : ℕ} (a b : Fin n → ℝ≥0) (v : Fin n → H)
    (hab : ∀ i, a i ≤ b i) (horder : ∀ i j, i < j → b i ≤ a j)
    (X : Coefficients basis a) : ‖integralSum basis a b v X‖ = ‖fieldSum basis a b v X‖ := by
  have he : inner ℝ (integralSum basis a b v X) (integralSum basis a b v X) =
      inner ℝ (fieldSum basis a b v X) (fieldSum basis a b v X) := by
    simp only [integralSum, fieldSum, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, sum_inner, inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact inner_rows basis a b v hab horder X j i
  simp only [real_inner_self_eq_norm_sq] at he
  nlinarith [norm_nonneg (integralSum basis a b v X), norm_nonneg (fieldSum basis a b v X)]

/-- The original physical finite-sum null quotient and its completion. -/
abbrev Completed {n : ℕ} (a b : Fin n → ℝ≥0) (v : Fin n → H) :=
  PAM.SimpleIntegralCompletion.Completed (fieldSum basis a b v)

/-- The genuinely constructed stochastic sum descends through physical equality and completes. -/
def integral {n : ℕ} (a b : Fin n → ℝ≥0) (v : Fin n → H)
    (hab : ∀ i, a i ≤ b i) (horder : ∀ i j, i < j → b i ≤ a j) :
    Completed basis a b v →ₗᵢ[ℝ] Lp ℝ 2 (IsonormalConstruction.law ι) :=
  PAM.IsometricCompletionTransport.completed (fieldSum basis a b v) (integralSum basis a b v)
    (norm_integralSum basis a b v hab horder)

/-- Agreement with the actual stochastic sum on every original coefficient tuple. -/
theorem integral_coefficients {n : ℕ} (a b : Fin n → ℝ≥0) (v : Fin n → H)
    (hab : ∀ i, a i ≤ b i) (horder : ∀ i j, i < j → b i ≤ a j)
    (X : Coefficients basis a) :
    integral basis a b v hab horder
      ((SeparationQuotient.mk X : PAM.SimpleIntegralCompletion.NullQuotient (fieldSum basis a b v)) :
        Completed basis a b v) = integralSum basis a b v X :=
  PAM.IsometricCompletionTransport.completed_mk (fieldSum basis a b v) (integralSum basis a b v)
    (norm_integralSum basis a b v hab horder) X

end BCCK.TemporalIntegralSums

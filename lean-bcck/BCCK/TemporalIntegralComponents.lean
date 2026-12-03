module

public import BCCK.TemporalIntegralSums

/-! # Multiple spatial components on one predictable interval

The cross covariance of two arbitrary past coefficients and two spatial
vectors is proved from actual past/future independence, not polarization of
an assumed stochastic integral.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace BCCK.TemporalIntegralComponents
open ElementaryTemporalIntegral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

/-- The actual two-increment product has the exact spatial covariance. -/
theorem increment_covariance (a b : ℝ≥0) (hab : a ≤ b) (v w : H) :
    (∫ ω, increment basis a b v ω * increment basis a b w ω ∂IsonormalConstruction.law ι) =
      ((b : ℝ) - a) * inner ℝ v w := by
  have h := IsonormalConstruction.covariance_realization basis (interval a b v) (interval a b w)
  rw [inner_interval a b hab] at h
  exact h

/-- Two past coefficients factor from the actual joint future increment product. -/
theorem cross_moment (a b : ℝ≥0) (hab : a ≤ b) (v w : H)
    (X Y : IsonormalConstruction.Sample ι → ℝ)
    (hX : Measurable[TemporalNoise.filtration basis (a : ℝ)] X)
    (hY : Measurable[TemporalNoise.filtration basis (a : ℝ)] Y) :
    (∫ ω, elementaryIntegral basis a b v X ω * elementaryIntegral basis a b w Y ω
      ∂IsonormalConstruction.law ι) =
      ((b : ℝ) - a) * (∫ ω, X ω * Y ω ∂IsonormalConstruction.law ι) * inner ℝ v w := by
  have hZ := hX.mul hY
  have hV := (measurable_increment_future basis a b v).mul
    (measurable_increment_future basis a b w)
  have hi : IndepFun (fun ω ↦ X ω * Y ω)
      (fun ω ↦ increment basis a b v ω * increment basis a b w ω)
      (IsonormalConstruction.law ι) :=
    indep_of_indep_of_le (TemporalNoise.past_future_independent basis (a : ℝ))
      hZ.comap_le hV.comap_le
  have he := hi.integral_fun_mul_eq_mul_integral
    (hZ.mono ((TemporalNoise.filtration basis).le (a : ℝ)) le_rfl |>.aestronglyMeasurable)
    ((Lp.aestronglyMeasurable (increment basis a b v)).mul
      (Lp.aestronglyMeasurable (increment basis a b w)))
  rw [increment_covariance basis a b hab v w] at he
  calc
    _ = ∫ ω, (X ω * Y ω) * (increment basis a b v ω * increment basis a b w ω)
        ∂IsonormalConstruction.law ι := by
      apply integral_congr_ae
      filter_upwards [] with ω
      simp only [elementaryIntegral]
      ring
    _ = _ := by rw [he]; ring

omit [CompleteSpace H] in
/-- Exact physical cross energy of two spatial components on one interval. -/
theorem field_cross (a b : ℝ≥0) (hab : a ≤ b) (v w : H)
    (X Y : IsonormalConstruction.Sample ι → ℝ) :
    (∫ p, inner ℝ (elementaryField a b v X p) (elementaryField a b w Y p)
      ∂TemporalNoise.timeMeasure.prod (IsonormalConstruction.law ι)) =
      ((b : ℝ) - a) * (∫ ω, X ω * Y ω ∂IsonormalConstruction.law ι) * inner ℝ v w := by
  have hp : (fun p : ℝ × IsonormalConstruction.Sample ι ↦
      inner ℝ (elementaryField a b v X p) (elementaryField a b w Y p)) =
      (fun p ↦ (Ioc (a : ℝ) b).indicator (fun _ ↦ inner ℝ v w) p.1 * (X p.2 * Y p.2)) := by
    funext p
    by_cases ht : p.1 ∈ Ioc (a : ℝ) b
    · simp only [elementaryField, indicator_of_mem ht, real_inner_smul_left, real_inner_smul_right]
      ring
    · simp only [elementaryField, indicator_of_notMem ht, inner_zero_left, zero_mul]
  rw [hp, integral_prod_mul (μ := TemporalNoise.timeMeasure) (ν := IsonormalConstruction.law ι)
    ((Ioc (a : ℝ) b).indicator (fun _ ↦ inner ℝ v w)) (fun ω ↦ X ω * Y ω),
    integral_indicator_const _ measurableSet_Ioc, Measure.real,
    timeMeasure_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (show (a : ℝ) ≤ b from hab)), smul_eq_mul]
  ring

/-- Same-interval stochastic rows have exactly the physical cross inner product. -/
theorem inner_rows (a b : ℝ≥0) (hab : a ≤ b) (v w : H)
    (X Y : coefficients basis a) :
    inner ℝ (integralMap basis a b v X) (integralMap basis a b w Y) =
      inner ℝ (fieldMap basis a b v X) (fieldMap basis a b w Y) := by
  rw [PAM.L2Pairing.inner_eq_integral_mul, L2.inner_def]
  have hI : (∫ ω, integralMap basis a b v X ω * integralMap basis a b w Y ω
      ∂IsonormalConstruction.law ι) =
      ((b : ℝ) - a) * (∫ ω, (X : IsonormalConstruction.Sample ι → ℝ) ω *
        (Y : IsonormalConstruction.Sample ι → ℝ) ω ∂IsonormalConstruction.law ι) * inner ℝ v w := by
    calc
      _ = ∫ ω, elementaryIntegral basis a b v X ω * elementaryIntegral basis a b w Y ω
          ∂IsonormalConstruction.law ι := by
        apply integral_congr_ae
        filter_upwards [integralMap_ae basis a b v X, integralMap_ae basis a b w Y] with ω hX hY
        rw [hX, hY]
      _ = _ := cross_moment basis a b hab v w X Y X.property.1 Y.property.1
  rw [hI]
  symm
  calc
    _ = ∫ p, inner ℝ (elementaryField a b v X p) (elementaryField a b w Y p)
        ∂TemporalNoise.timeMeasure.prod (IsonormalConstruction.law ι) := by
      apply integral_congr_ae
      filter_upwards [fieldMap_ae basis a b v X, fieldMap_ae basis a b w Y] with p hX hY
      rw [hX, hY]
    _ = _ := field_cross (ι := ι) a b hab v w X Y

/-- Arbitrarily many actual spatial components on one interval. -/
abbrev Coefficients (a : ℝ≥0) (m : ℕ) := Fin m → coefficients basis a

/-- The finite component sum is formed in original physical L². -/
def fieldSum (a b : ℝ≥0) {m : ℕ} (v : Fin m → H) : Coefficients basis a m →ₗ[ℝ]
    Lp H 2 (TemporalNoise.timeMeasure.prod (IsonormalConstruction.law ι)) :=
  ∑ i, (fieldMap basis a b (v i)).comp (LinearMap.proj i)

/-- The stochastic sum is formed from actual increment products. -/
def integralSum (a b : ℝ≥0) {m : ℕ} (v : Fin m → H) : Coefficients basis a m →ₗ[ℝ]
    Lp ℝ 2 (IsonormalConstruction.law ι) :=
  ∑ i, (integralMap basis a b (v i)).comp (LinearMap.proj i)

/-- All cross inner products are preserved, including dependent past coefficients. -/
theorem inner_sums (a b : ℝ≥0) (hab : a ≤ b) {m : ℕ} (v : Fin m → H)
    (X Y : Coefficients basis a m) :
    inner ℝ (integralSum basis a b v X) (integralSum basis a b v Y) =
      inner ℝ (fieldSum basis a b v X) (fieldSum basis a b v Y) := by
  simp only [integralSum, fieldSum, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact inner_rows basis a b hab (v j) (v i) (X j) (Y i)

/-- The exact physical isometry for multiple spatial components on one interval. -/
theorem norm_integralSum (a b : ℝ≥0) (hab : a ≤ b) {m : ℕ} (v : Fin m → H)
    (X : Coefficients basis a m) : ‖integralSum basis a b v X‖ = ‖fieldSum basis a b v X‖ := by
  have he := inner_sums basis a b hab v X X
  simp only [real_inner_self_eq_norm_sq] at he
  nlinarith [norm_nonneg (integralSum basis a b v X), norm_nonneg (fieldSum basis a b v X)]

omit [CompleteSpace H] in
/-- Disjoint chronological blocks retain the physical cross inner product. -/
theorem inner_disjoint_sums (a b c d : ℝ≥0) (hab : a ≤ b) (hbc : b ≤ c)
    {m k : ℕ} (v : Fin m → H) (w : Fin k → H)
    (X : Coefficients basis a m) (Y : Coefficients basis c k) :
    inner ℝ (integralSum basis a b v X) (integralSum basis c d w Y) =
      inner ℝ (fieldSum basis a b v X) (fieldSum basis c d w Y) := by
  simp only [integralSum, fieldSum, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [TemporalIntegralSums.integralMap_orthogonal basis a b c d hab hbc,
    TemporalIntegralSums.fieldMap_orthogonal basis a b c d hbc]

/-- Arbitrary finite spatial coefficients on each chronological time block. -/
abbrev BlockCoefficients {n : ℕ} (a : Fin n → ℝ≥0) (m : Fin n → ℕ) :=
  ∀ i, Coefficients basis (a i) (m i)

/-- Actual physical finite block sum. -/
def fieldBlocks {n : ℕ} (a b : Fin n → ℝ≥0) (m : Fin n → ℕ) (v : ∀ i, Fin (m i) → H) :
    BlockCoefficients basis a m →ₗ[ℝ]
      Lp H 2 (TemporalNoise.timeMeasure.prod (IsonormalConstruction.law ι)) :=
  ∑ i, (fieldSum basis (a i) (b i) (v i)).comp (LinearMap.proj i)

/-- Actual stochastic finite block sum. -/
def integralBlocks {n : ℕ} (a b : Fin n → ℝ≥0) (m : Fin n → ℕ) (v : ∀ i, Fin (m i) → H) :
    BlockCoefficients basis a m →ₗ[ℝ] Lp ℝ 2 (IsonormalConstruction.law ι) :=
  ∑ i, (integralSum basis (a i) (b i) (v i)).comp (LinearMap.proj i)

/-- Finite chronological blocks with arbitrarily many components satisfy the exact physical isometry. -/
theorem norm_integralBlocks {n : ℕ} (a b : Fin n → ℝ≥0) (m : Fin n → ℕ)
    (v : ∀ i, Fin (m i) → H) (hab : ∀ i, a i ≤ b i)
    (horder : ∀ i j, i < j → b i ≤ a j) (X : BlockCoefficients basis a m) :
    ‖integralBlocks basis a b m v X‖ = ‖fieldBlocks basis a b m v X‖ := by
  have hpair (i j : Fin n) :
      inner ℝ (integralSum basis (a i) (b i) (v i) (X i))
        (integralSum basis (a j) (b j) (v j) (X j)) =
      inner ℝ (fieldSum basis (a i) (b i) (v i) (X i))
        (fieldSum basis (a j) (b j) (v j) (X j)) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact inner_disjoint_sums basis _ _ _ _ (hab i) (horder i j hij) _ _ _ _
    · exact inner_sums basis _ _ (hab i) _ _ _
    · rw [real_inner_comm]
      rw [inner_disjoint_sums basis _ _ _ _ (hab j) (horder j i hji)]
      exact real_inner_comm _ _
  have he : inner ℝ (integralBlocks basis a b m v X) (integralBlocks basis a b m v X) =
      inner ℝ (fieldBlocks basis a b m v X) (fieldBlocks basis a b m v X) := by
    simp only [integralBlocks, fieldBlocks, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, sum_inner, inner_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact hpair j i
  simp only [real_inner_self_eq_norm_sq] at he
  nlinarith [norm_nonneg (integralBlocks basis a b m v X), norm_nonneg (fieldBlocks basis a b m v X)]

/-- The completion of actual physical finite block fields modulo their null directions. -/
abbrev Completed {n : ℕ} (a b : Fin n → ℝ≥0) (m : Fin n → ℕ) (v : ∀ i, Fin (m i) → H) :=
  PAM.SimpleIntegralCompletion.Completed (fieldBlocks basis a b m v)

/-- Constructed isometric extension on the physical finite-block completion. -/
def integral {n : ℕ} (a b : Fin n → ℝ≥0) (m : Fin n → ℕ) (v : ∀ i, Fin (m i) → H)
    (hab : ∀ i, a i ≤ b i) (horder : ∀ i j, i < j → b i ≤ a j) :
    Completed basis a b m v →ₗᵢ[ℝ] Lp ℝ 2 (IsonormalConstruction.law ι) :=
  PAM.IsometricCompletionTransport.completed (fieldBlocks basis a b m v) (integralBlocks basis a b m v)
    (norm_integralBlocks basis a b m v hab horder)

/-- The extension equals every originally constructed finite block sum. -/
theorem integral_coefficients {n : ℕ} (a b : Fin n → ℝ≥0) (m : Fin n → ℕ)
    (v : ∀ i, Fin (m i) → H) (hab : ∀ i, a i ≤ b i)
    (horder : ∀ i j, i < j → b i ≤ a j) (X : BlockCoefficients basis a m) :
    integral basis a b m v hab horder
      ((SeparationQuotient.mk X : PAM.SimpleIntegralCompletion.NullQuotient (fieldBlocks basis a b m v)) :
        Completed basis a b m v) = integralBlocks basis a b m v X :=
  PAM.IsometricCompletionTransport.completed_mk (fieldBlocks basis a b m v) (integralBlocks basis a b m v)
    (norm_integralBlocks basis a b m v hab horder) X

end BCCK.TemporalIntegralComponents

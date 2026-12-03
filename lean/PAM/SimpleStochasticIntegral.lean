module

public import PAM.IndependentL2
public import PAM.L2Pairing
public import PAM.PredictableStep
public import Mathlib.Probability.Process.Filtration

/-!
# Elementary predictable stochastic sums

A step contribution is the actual random variable `H * D`. Here `H` and the
past terminal value `P` are measurable in a past sigma algebra; the pair
`(D, Z-P)` is independent of that sigma algebra. No Gaussian construction or
completed-natural-filtration independence is inferred from marginal laws.
Coefficients are arbitrary L² variables, not bounded simple functions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Classical Topology BigOperators NNReal

namespace PAM.SimpleStochasticIntegral

noncomputable section

variable {Ω ι : Type*} {m : MeasurableSpace Ω} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Independence of sigma algebras gives independence for every past-measurable
coefficient, including products of two such coefficients. -/
theorem indepFun_of_past {A : Ω → ℝ} {B : Ω → ℝ × ℝ}
    (h : Indep m (MeasurableSpace.comap B inferInstance) μ) (hA : Measurable[m] A) :
    IndepFun A B μ :=
  indep_of_indep_of_le_left h (measurable_iff_comap_le.mp hA)

variable [IsProbabilityMeasure μ]

/-- One left-endpoint predictable contribution, with an actual terminal-noise
variable. The cross moment on the right is unweighted increment data, not a
supplied stochastic-integral pairing identity. -/
theorem step_memLp_mean_cross (H P D Z : Ω → ℝ)
    (hHm : Measurable[m] H) (hPm : Measurable[m] P)
    (hH : MemLp H 2 μ) (hP : MemLp P 2 μ) (hD : MemLp D 2 μ) (hZ : MemLp Z 2 μ)
    (hind : Indep m (MeasurableSpace.comap (fun ω ↦ (D ω, Z ω-P ω)) inferInstance) μ)
    (hzero : (∫ ω, D ω ∂μ) = 0) :
    MemLp (fun ω ↦ H ω * D ω) 2 μ ∧
      (∫ ω, H ω * D ω ∂μ) = 0 ∧
      (∫ ω, (H ω * D ω) * Z ω ∂μ) =
        (∫ ω, H ω ∂μ) * ∫ ω, D ω * (Z ω-P ω) ∂μ := by
  have hpair := indepFun_of_past hind hHm
  have hHD : IndepFun H D μ := hpair.comp measurable_id measurable_fst
  have hprod := IndependentL2.memLp_mul hHD hH hD
  have hHPD : IndepFun (fun ω ↦ H ω * P ω) D μ :=
    (indepFun_of_past hind (hHm.mul hPm)).comp measurable_id measurable_fst
  have hpast := IndependentL2.integrable_mul_and_integral_eq_zero hHPD
    (hH.integrable_mul hP) (hD.integrable (by norm_num)) hzero
  have hfuture := IndependentL2.integrable_triple_and_integral_eq hpair
    (hH.integrable (by norm_num)) hD (hZ.sub hP)
  refine ⟨hprod, (IndependentL2.integrable_mul_and_integral_eq_zero hHD
    (hH.integrable (by norm_num)) (hD.integrable (by norm_num)) hzero).2, ?_⟩
  calc
    (∫ ω, (H ω * D ω) * Z ω ∂μ) =
        ∫ ω, (H ω * P ω) * D ω + H ω * (D ω * (Z ω-P ω)) ∂μ := by
      congr 1
      funext ω
      ring
    _ = (∫ ω, (H ω * P ω) * D ω ∂μ) +
        ∫ ω, H ω * (D ω * (Z ω-P ω)) ∂μ := integral_add hpast.1 hfuture.1
    _ = _ := by rw [hpast.2, zero_add, hfuture.2]

/-- The actual finite increment sum. The finite index can encode both time
intervals and spatial sites, with deterministic physical weights absorbed in H. -/
def sumIntegral (F : Finset ι) (H D : ι → Ω → ℝ) : Ω → ℝ :=
  fun ω ↦ ∑ i ∈ F, H i ω * D i ω

/-- Finite predictable sums are square integrable, centered, and have the
terminal cross value derived from increment independence. All integrals in the
proof are genuinely integrable; no infinite spatial exchange occurs. -/
theorem integral_memLp_mean_cross (F : Finset ι) (m : ι → MeasurableSpace Ω)
    (H P D : ι → Ω → ℝ) (Z : Ω → ℝ)
    (hHm : ∀ i ∈ F, Measurable[m i] (H i)) (hPm : ∀ i ∈ F, Measurable[m i] (P i))
    (hH : ∀ i ∈ F, MemLp (H i) 2 μ) (hP : ∀ i ∈ F, MemLp (P i) 2 μ)
    (hD : ∀ i ∈ F, MemLp (D i) 2 μ) (hZ : MemLp Z 2 μ)
    (hind : ∀ i ∈ F, Indep (m i)
      (MeasurableSpace.comap (fun ω ↦ (D i ω, Z ω-P i ω)) inferInstance) μ)
    (hzero : ∀ i ∈ F, (∫ ω, D i ω ∂μ) = 0) :
    MemLp (sumIntegral F H D) 2 μ ∧ (∫ ω, sumIntegral F H D ω ∂μ) = 0 ∧
      (∫ ω, sumIntegral F H D ω * Z ω ∂μ) =
        ∑ i ∈ F, (∫ ω, H i ω ∂μ) * ∫ ω, D i ω * (Z ω-P i ω) ∂μ := by
  have hs i hi := step_memLp_mean_cross (H i) (P i) (D i) Z
    (hHm i hi) (hPm i hi) (hH i hi) (hP i hi) (hD i hi) hZ (hind i hi) (hzero i hi)
  refine ⟨?_, ?_, ?_⟩
  · unfold sumIntegral
    exact memLp_finsetSum F (fun i hi ↦ (hs i hi).1)
  · simp only [sumIntegral]
    rw [integral_finsetSum F (fun i hi ↦ (hs i hi).1.integrable (by norm_num))]
    exact Finset.sum_eq_zero (fun i hi ↦ (hs i hi).2.1)
  · simp only [sumIntegral, Finset.sum_mul]
    have hint (i : ι) (hi : i ∈ F) : Integrable (fun ω ↦ H i ω * D i ω * Z ω) μ := by
      simpa only [Pi.mul_def] using (hs i hi).1.integrable_mul hZ
    rw [integral_finsetSum F hint]
    exact Finset.sum_congr rfl (fun i hi ↦ (hs i hi).2.2)

omit [IsProbabilityMeasure μ] in
/-- Raw noise covariance implies the required increment/residual moment. In
particular `C(s,t)=min(s,t)*Λ(y,z)` gives `(b-a)*Λ(y,z)` when `a≤b≤T`. -/
theorem increment_cross_of_raw_moments (A B P Z : Ω → ℝ)
    (hA : MemLp A 2 μ) (hB : MemLp B 2 μ) (hP : MemLp P 2 μ) (hZ : MemLp Z 2 μ) :
    (∫ ω, (B ω-A ω) * (Z ω-P ω) ∂μ) =
      ((∫ ω, B ω*Z ω ∂μ) - ∫ ω, B ω*P ω ∂μ) -
        ((∫ ω, A ω*Z ω ∂μ) - ∫ ω, A ω*P ω ∂μ) := by
  have h₁ := (hB.integrable_mul hZ).sub (hB.integrable_mul hP)
  have h₂ := (hA.integrable_mul hZ).sub (hA.integrable_mul hP)
  simp only [Pi.mul_def, Pi.sub_def] at h₁ h₂
  simp_rw [sub_mul, mul_sub]
  rw [integral_sub h₁ h₂,
    integral_sub (f := fun ω ↦ B ω*Z ω) (g := fun ω ↦ B ω*P ω)
      (hB.integrable_mul hZ) (hB.integrable_mul hP),
    integral_sub (f := fun ω ↦ A ω*Z ω) (g := fun ω ↦ A ω*P ω)
      (hA.integrable_mul hZ) (hA.integrable_mul hP)]

/-- Brownian raw covariance and centering give actual finite predictable
increment-sum identities. Independence from the past of the *joint* increment
pair is still an explicit stochastic prerequisite. This theorem allows signed
and unbounded spatial covariance and unbounded L² coefficients. -/
theorem brownian_sum_memLp_mean_cross {V : Type*}
    (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (W : ℝ≥0 → V → Ω → ℝ)
    (Λ : V → V → ℝ) (T : ℝ≥0) (z : V) (F : Finset ι)
    (a b : ι → ℝ≥0) (y : ι → V) (H : ι → Ω → ℝ)
    (hab : ∀ i ∈ F, a i ≤ b i) (hbT : ∀ i ∈ F, b i ≤ T)
    (hW : ∀ t ≤ T, ∀ x, MemLp (W t x) 2 μ)
    (hWm : ∀ t ≤ T, Measurable[𝓕 t] (W t z))
    (hcenter : ∀ t ≤ T, ∀ x, (∫ ω, W t x ω ∂μ) = 0)
    (hmoment : ∀ s ≤ T, ∀ t ≤ T, ∀ x,
      (∫ ω, W s x ω * W t z ω ∂μ) = min (s : ℝ) t * Λ x z)
    (hHm : ∀ i ∈ F, Measurable[𝓕 (a i)] (H i))
    (hH : ∀ i ∈ F, MemLp (H i) 2 μ)
    (hind : ∀ i ∈ F, Indep (𝓕 (a i)) (MeasurableSpace.comap
      (fun ω ↦ (W (b i) (y i) ω-W (a i) (y i) ω, W T z ω-W (a i) z ω))
      inferInstance) μ) :
    (∀ x : V, IsStronglyPredictable 𝓕 (fun t ω ↦
      ∑ i ∈ F.filter (fun i ↦ y i = x), PredictableStep.step (a i) (b i) (H i) t ω)) ∧
    MemLp (sumIntegral F H (fun i ω ↦ W (b i) (y i) ω-W (a i) (y i) ω)) 2 μ ∧
    (∫ ω, sumIntegral F H (fun i ω ↦ W (b i) (y i) ω-W (a i) (y i) ω) ω ∂μ) = 0 ∧
    (∫ ω, sumIntegral F H (fun i ω ↦ W (b i) (y i) ω-W (a i) (y i) ω) ω * W T z ω ∂μ) =
      ∑ i ∈ F, ((b i : ℝ)-(a i : ℝ)) * Λ (y i) z * (∫ ω, H i ω ∂μ) := by
  have haT i hi : a i ≤ T := (hab i hi).trans (hbT i hi)
  have hc (i : ι) (hi : i ∈ F) : (∫ ω, (W (b i) (y i) ω-W (a i) (y i) ω) *
      (W T z ω-W (a i) z ω) ∂μ) = ((b i : ℝ)-(a i : ℝ)) * Λ (y i) z := by
    rw [increment_cross_of_raw_moments _ _ _ _ (hW _ (haT i hi) _)
      (hW _ (hbT i hi) _) (hW _ (haT i hi) _) (hW T le_rfl _)]
    rw [hmoment _ (hbT i hi) _ le_rfl, hmoment _ (hbT i hi) _ (haT i hi),
      hmoment _ (haT i hi) _ le_rfl, hmoment _ (haT i hi) _ (haT i hi)]
    rw [min_eq_left (show (b i : ℝ) ≤ T from hbT i hi),
      min_eq_right (show (a i : ℝ) ≤ b i from hab i hi),
      min_eq_left (show (a i : ℝ) ≤ T from haT i hi), min_self]
    ring
  have hs := integral_memLp_mean_cross F (fun i ↦ 𝓕 (a i)) H (fun i ↦ W (a i) z)
    (fun i ω ↦ W (b i) (y i) ω-W (a i) (y i) ω) (W T z) hHm
    (fun i hi ↦ hWm _ (haT i hi)) hH (fun i hi ↦ hW _ (haT i hi) _)
    (fun i hi ↦ (hW _ (hbT i hi) _).sub (hW _ (haT i hi) _)) (hW T le_rfl _) hind
    (fun i hi ↦ by rw [integral_sub ((hW _ (hbT i hi) _).integrable (by norm_num))
      ((hW _ (haT i hi) _).integrable (by norm_num)), hcenter _ (hbT i hi),
      hcenter _ (haT i hi), sub_self])
  refine ⟨fun x ↦ PredictableStep.stronglyPredictable_finset_sum 𝓕
    (F.filter (fun i ↦ y i = x)) a b H
    (fun i hi ↦ hHm i (Finset.mem_of_mem_filter i hi)), hs.1, hs.2.1, ?_⟩
  rw [hs.2.2]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hc i hi]
  ring

end

end PAM.SimpleStochasticIntegral

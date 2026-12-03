module
public import BCCK.ChaosNelson
public import BCCK.LpSeriesTransport
/-! # Actual original chaos series with geometric energy converge in real-order Lq

Homogeneous Nelson bounds convert a proved all-order original L² energy bound
into absolute Lq summability. The genuine continuous probability-space
inclusion identifies its sum with the ORIGINAL given L² series, on unchanged
Ω/P. No new Gaussian model, source coefficient formula, or energy estimate is
assumed by an application: it must supply its actual proved kernel energies.
-/

@[expose] public section
open MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace BCCK.GeometricChaosLp
variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
  (K : (n : ℕ) → HilbertWienerTransport.Kernel H n)
local notation "I" => HilbertWienerTransport.integral D basis
local notation "U" => (fun n ↦ I n (K n))

private theorem norm_toLp_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (q : ℝ≥0∞) (z : Lp ℝ 2 P) (h : MemLp z q P)
    (a : ℝ) (ha : 0 ≤ a) (hz : eLpNorm z q P ≤ ENNReal.ofReal a * eLpNorm z 2 P) :
    ‖h.toLp z‖ ≤ a * ‖z‖ := by
  rw [← Lp.enorm_def, ← ofReal_norm] at hz
  have hm := ENNReal.toReal_mono (by finiteness) hz
  simpa only [Lp.norm_toLp, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal (norm_nonneg _)] using hm

/-- Actual homogeneous integrals retain the exact square-root geometric Nelson bound. -/
theorem norm_lift_le (B κ exponent : ℝ) (hB : 0 ≤ B) (hκ : 0 ≤ κ)
    (henergy : ∀ n, ‖U n‖ ^ 2 ≤ B ^ 2 * κ ^ n * Real.exp exponent)
    (q : ℝ) (hq : 2 ≤ q) (n : ℕ) :
    ‖(ChaosNelson.memLp_integral D basis q hq n (K n)).toLp (U n)‖ ≤
      B * Real.exp (exponent/2) * (Real.sqrt ((q-1)*κ)) ^ n := by
  have : Fact (1 ≤ ENNReal.ofReal q) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)⟩
  let f := (ChaosNelson.memLp_integral D basis q hq n (K n)).toLp (U n)
  have hq1 : 0 < q-1 := by linarith
  have hR : 0 ≤ (q-1)*κ := mul_nonneg hq1.le hκ
  have hLp : ‖f‖ ≤ (q-1)^((n:ℝ)/2) * ‖U n‖ :=
    norm_toLp_le P _ (U n) _ _ (Real.rpow_nonneg hq1.le _)
      (ChaosNelson.eLpNorm_integral_le_rpow D basis q hq n (K n))
  have hn : ((q-1)^((n:ℝ)/2))^2 = (q-1)^n := by
    rw [← Real.rpow_mul_natCast hq1.le]
    norm_num
  change ‖f‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg f) (mul_nonneg
    (mul_nonneg hB (Real.exp_pos _).le) (pow_nonneg (Real.sqrt_nonneg _) _))).mp
  calc
    _ ≤ ((q-1)^((n:ℝ)/2) * ‖U n‖)^2 :=
      (sq_le_sq₀ (norm_nonneg f) (by positivity)).mpr hLp
    _ = (q-1)^n * ‖U n‖^2 := by rw [mul_pow,hn]
    _ ≤ (q-1)^n * (B^2 * κ^n * Real.exp exponent) :=
      mul_le_mul_of_nonneg_left (henergy n) (by positivity)
    _ = (B * Real.exp (exponent/2) * (Real.sqrt ((q-1)*κ))^n)^2 := by
      have hpow : ((Real.sqrt ((q-1)*κ))^n)^2 = ((q-1)*κ)^n := by
        calc
          _ = ((Real.sqrt ((q-1)*κ))^2)^n := by
            rw [← pow_mul,← pow_mul,Nat.mul_comm n 2]
          _ = _ := by rw [Real.sq_sqrt hR]
      have hexp : (Real.exp (exponent/2))^2 = Real.exp exponent := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      simp only [mul_pow,hpow,hexp]
      ring

/-- The genuine original L² sum is the SAME absolutely convergent original Lq sum. -/
theorem hasSum_lp (F : Lp ℝ 2 P) (hF : HasSum U F)
    (B κ exponent : ℝ) (hB : 0 ≤ B) (hκ : 0 ≤ κ)
    (henergy : ∀ n, ‖U n‖ ^ 2 ≤ B ^ 2 * κ ^ n * Real.exp exponent)
    (q : ℝ) (hq : 2 ≤ q) (hratio : (q-1)*κ < 1) :
    letI : Fact (1 ≤ ENNReal.ofReal q) :=
      ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)⟩
    ∃ h : MemLp F (ENNReal.ofReal q) P,
      HasSum (fun n ↦ (ChaosNelson.memLp_integral D basis q hq n (K n)).toLp (U n))
        (h.toLp F) ∧
      ‖h.toLp F‖ ≤ B * Real.exp (exponent/2) * ∑' n : ℕ, (Real.sqrt ((q-1)*κ))^n := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hq' : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa using ENNReal.ofReal_le_ofReal hq
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨le_trans (by norm_num) hq'⟩
  let f := fun n : ℕ ↦ (ChaosNelson.memLp_integral D basis q hq n (K n)).toLp (U n)
  let a := B * Real.exp (exponent/2)
  have hsqrt : Real.sqrt ((q-1)*κ) < 1 :=
    (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hratio)
  have hgeom := summable_geometric_of_lt_one (Real.sqrt_nonneg _) hsqrt
  have hmajor := hgeom.mul_left a
  have hbound : ∀ n, ‖f n‖ ≤ a * (Real.sqrt ((q-1)*κ))^n :=
    norm_lift_le D basis K B κ exponent hB hκ henergy q hq
  have habs := Summable.of_nonneg_of_le (fun n ↦ norm_nonneg (f n)) hbound hmajor
  obtain ⟨hv,hvsum⟩ := LpSeriesTransport.memLp_hasSum_of_summable P (ENNReal.ofReal q) hq'
    U F hF (fun n ↦ ChaosNelson.memLp_integral D basis q hq n (K n)) habs
  refine ⟨hv,hvsum,?_⟩
  have hsum : ‖∑' n, f n‖ ≤ a * ∑' n : ℕ, (Real.sqrt ((q-1)*κ))^n := by
    rw [← tsum_mul_left]
    exact (norm_tsum_le_tsum_norm habs).trans (habs.tsum_le_tsum hbound hmajor)
  rw [← hvsum.tsum_eq]
  exact hsum
end BCCK.GeometricChaosLp

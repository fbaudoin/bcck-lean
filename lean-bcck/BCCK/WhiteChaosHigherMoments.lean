module
public import BCCK.WhiteMildChaosCoefficients
public import BCCK.ChaosNelson
public import BCCK.LpSeriesTransport

/-! # White heat chaos convergence in the original real-order L^q

The homogeneous Nelson estimate and exact source kernel energy bound give
absolute convergence in L^q above the white critical damping rate. The
continuous probability-space inclusion identifies the sum with the actual
original solution value in L².
-/

@[expose] public section
noncomputable section

namespace BCCK.WhiteChaosHigherMoments
open MeasureTheory
open scoped NNReal ENNReal
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧ (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x, p t x x ≤ C * t ^ (-r))
  (hr : r < 1) (hC : 0 ≤ C) (β : ℝ)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))


local notation "K" => WhiteSourceChaosSum.kernels μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb
local notation "I" => HilbertWienerTransport.integral D basis
local notation "U" => (fun (t : ℝ) (ht : 0 < t) (x : X) (n : ℕ) ↦ I n (K t ht x n))
local notation "R" => (fun q ρ : ℝ ↦ (q-1) * (β^2 * WhiteHeatChainEnergy.lagConstant r C ρ))

private theorem norm_toLp_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (q : ℝ≥0∞) (z : Lp ℝ 2 P) (h : MemLp z q P)
    (a : ℝ) (ha : 0 ≤ a) (hz : eLpNorm z q P ≤ ENNReal.ofReal a * eLpNorm z 2 P) :
    ‖h.toLp z‖ ≤ a * ‖z‖ := by
  rw [← Lp.enorm_def, ← ofReal_norm] at hz
  have hm := ENNReal.toReal_mono (by finiteness) hz
  simpa only [Lp.norm_toLp, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal (norm_nonneg _)] using hm

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem norm_lift_le (q : ℝ) (hq : 2 ≤ q) (ρ : ℝ) (hρ : 0 < ρ)
    (t : ℝ) (ht : 0 < t) (x : X) (n : ℕ) :
    ‖(ChaosNelson.memLp_integral D basis q hq n (K t ht x n)).toLp (U t ht x n)‖ ≤
      lpNorm u₀ ∞ μ * Real.exp (ρ*t/2) * (Real.sqrt (R q ρ))^n := by
  let z := U t ht x n
  let f := (ChaosNelson.memLp_integral D basis q hq n (K t ht x n)).toLp z
  have hq1 : 0 < q-1 := by linarith
  have hκ : 0 ≤ β^2 * WhiteHeatChainEnergy.lagConstant r C ρ :=
    mul_nonneg (sq_nonneg _) (WhiteHeatChainEnergy.lagConstant_nonneg r C ρ hr hC hρ)
  have hR : 0 ≤ R q ρ := mul_nonneg hq1.le hκ
  have hLp : ‖f‖ ≤ (q-1)^((n:ℝ)/2) * ‖z‖ :=
    norm_toLp_le P _ z _ _ (Real.rpow_nonneg hq1.le _)
      (ChaosNelson.eLpNorm_integral_le_rpow D basis q hq n (K t ht x n))
  have hf : ‖z‖ ^ 2 ≤ (lpNorm u₀ ∞ μ) ^ 2 * Real.exp (ρ*t) *
      (β^2 * WhiteHeatChainEnergy.lagConstant r C ρ)^n :=
    by simpa only [z, mul_right_comm] using
      WhiteSourceChaosSum.norm_integral_sq_le μ p hp hn hmass hsym hCK r C hu hr hC
        β u₀ h₀ hb D basis ρ hρ t ht x n
  have hn : ((q-1)^((n:ℝ)/2))^2 = (q-1)^n := by
    rw [← Real.rpow_mul_natCast hq1.le]
    norm_num
  change ‖f‖ ≤ _
  have hf0 : 0 ≤ ‖f‖ := by rw [Lp.norm_def]; exact ENNReal.toReal_nonneg
  apply (sq_le_sq₀ hf0 (mul_nonneg
    (mul_nonneg lpNorm_nonneg (Real.exp_pos _).le) (pow_nonneg (Real.sqrt_nonneg _) _))).mp
  calc
    _ ≤ ((q-1)^((n:ℝ)/2) * ‖z‖)^2 := (sq_le_sq₀ hf0 (by positivity)).mpr hLp
    _ = (q-1)^n * ‖z‖^2 := by rw [mul_pow, hn]
    _ ≤ (q-1)^n * ((lpNorm u₀ ∞ μ)^2 * Real.exp (ρ*t) *
        (β^2 * WhiteHeatChainEnergy.lagConstant r C ρ)^n) :=
      mul_le_mul_of_nonneg_left hf (by positivity)
    _ = (lpNorm u₀ ∞ μ * Real.exp (ρ*t/2) * (Real.sqrt (R q ρ))^n)^2 := by
      have hpow : ((Real.sqrt (R q ρ))^n)^2 = (R q ρ)^n := by
        calc
          _ = ((Real.sqrt (R q ρ))^2)^n := by rw [← pow_mul, ← pow_mul, Nat.mul_comm n 2]
          _ = _ := by rw [Real.sq_sqrt hR]
      have hexp : (Real.exp (ρ*t/2))^2 = Real.exp (ρ*t) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      simp only [mul_pow, hpow, hexp]
      ring

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
/-- Actual heat chaos converges in the original L^q as soon as the geometric ratio is below one. -/
theorem hasSum_lp (q : ℝ) (hq : 2 ≤ q) (ρ : ℝ) (hρ : 0 < ρ)
    (hratio : R q ρ < 1) (t : ℝ) (ht : 0 < t) (x : X) :
    letI : Fact (1 ≤ ENNReal.ofReal q) :=
      ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)⟩
    ∃ h : MemLp (WhiteSourceChaosSum.value μ p hp hn hmass hsym hCK r C hu hr hC
      β u₀ h₀ hb D basis t ht x) (ENNReal.ofReal q) P,
      HasSum (fun n ↦ (ChaosNelson.memLp_integral D basis q hq n (K t ht x n)).toLp (U t ht x n))
        (h.toLp _) ∧
      ‖h.toLp _‖ ≤ lpNorm u₀ ∞ μ * Real.exp (ρ*t/2) * (∑' n : ℕ, (Real.sqrt (R q ρ))^n) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hq' : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa using (ENNReal.ofReal_le_ofReal hq)
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨le_trans (by norm_num) hq'⟩
  let f := fun n : ℕ ↦ (ChaosNelson.memLp_integral D basis q hq n (K t ht x n)).toLp (U t ht x n)
  let a := lpNorm u₀ ∞ μ * Real.exp (ρ*t/2)
  have hsqrt : Real.sqrt (R q ρ) < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hratio)
  have hgeom := summable_geometric_of_lt_one (Real.sqrt_nonneg _) hsqrt
  have hmajor := hgeom.mul_left a
  have hbound : ∀ n, ‖f n‖ ≤ a * (Real.sqrt (R q ρ))^n :=
    norm_lift_le μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis q hq ρ hρ t ht x
  have habs := Summable.of_nonneg_of_le (fun n ↦ norm_nonneg (f n)) hbound hmajor
  have hs := WhiteSourceChaosSum.hasSum_value μ p hp hn hmass hsym hCK r C hu hr hC
    β u₀ h₀ hb D basis t ht x
  obtain ⟨hv, hvsum⟩ := LpSeriesTransport.memLp_hasSum_of_summable P (ENNReal.ofReal q) hq'
    (U t ht x) _ hs (fun n ↦ ChaosNelson.memLp_integral D basis q hq n (K t ht x n)) habs
  refine ⟨hv, hvsum, ?_⟩
  have hsum : ‖∑' n, f n‖ ≤ a * ∑' n : ℕ, (Real.sqrt (R q ρ))^n := by
    rw [← tsum_mul_left]
    exact (norm_tsum_le_tsum_norm habs).trans (habs.tsum_le_tsum hbound hmajor)
  rw [← hvsum.tsum_eq]
  exact hsum

/-- The original white one-step constant with its damping power factored out. -/
def whiteConstant (r C : ℝ) : ℝ := C * 2 ^ (-r) * Real.Gamma (1-r)

/-- Strict damping at the exact white critical rate, including zero coupling. -/
theorem ratio_lt_one_iff (q : ℝ) (hq : 2 ≤ q) (ρ : ℝ) (hρ : 0 < ρ)
    (hr : r < 1) (hC : 0 ≤ C) :
    R q ρ < 1 ↔ (whiteConstant r C * (q-1) * β^2) ^ (1-r)⁻¹ < ρ := by
  let d := 1-r
  have hd : 0 < d := by dsimp [d]; linarith
  let a := whiteConstant r C * (q-1) * β^2
  have ha : 0 ≤ a := mul_nonneg (mul_nonneg
    (mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (by norm_num) _))
      (Real.Gamma_pos_of_pos hd).le) (by linarith)) (sq_nonneg _)
  have he : R q ρ = a / ρ ^ d := by
    have hd' : -r + 1 = d := by dsimp [d]; ring
    simp only [a, whiteConstant, WhiteHeatChainEnergy.lagConstant, hd', div_eq_mul_inv, one_mul, Real.inv_rpow hρ.le]
    change (q-1) * (β^2 * (C * 2 ^ (-r) * ((ρ ^ d)⁻¹ * Real.Gamma d))) =
      C * 2 ^ (-r) * Real.Gamma d * (q-1) * β^2 * (ρ ^ d)⁻¹
    ring
  rw [he, div_lt_iff₀ (Real.rpow_pos_of_pos hρ _), one_mul]
  have hai := Real.rpow_nonneg ha d⁻¹
  rw [← Real.rpow_lt_rpow_iff hai hρ.le hd, Real.rpow_inv_rpow ha hd.ne']

variable (u : WhiteMildCompetitor.Solution μ p hp D basis u₀ β)

include hn hmass hsym hCK hu hr hC h₀ hb in
/-- The original solution's real-order norm bound at each fixed positive time and point. -/
theorem solution_lpNorm_le (q : ℝ) (hq : 2 ≤ q) (ρ : ℝ) (hρ : 0 < ρ)
    (hratio : R q ρ < 1) (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X) :
    MemLp (fun ω ↦ u.value ((T,x),ω)) (ENNReal.ofReal q) P ∧
      lpNorm (fun ω ↦ u.value ((T,x),ω)) (ENNReal.ofReal q) P ≤
        lpNorm u₀ ∞ μ * Real.exp (ρ*T/2) * (∑' n : ℕ, (Real.sqrt (R q ρ))^n) := by
  obtain ⟨hv, _, hbnd⟩ := hasSum_lp μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb
    D basis q hq ρ hρ hratio (T : ℝ) hT x
  have hrep := (WhiteMildCompetitor.noiseValue_ae μ p hp D basis u₀ β u T x).symm
  rw [WhiteMildChaosCoefficients.noiseValue_eq μ p hp hn hmass hsym hCK r C hu hr hC
    β u₀ h₀ hb D basis u T hT x] at hrep
  refine ⟨hv.ae_eq hrep.symm, ?_⟩
  exact ((congrArg ENNReal.toReal (eLpNorm_congr_ae hrep)).trans
    (Lp.norm_toLp _ hv).symm).le.trans hbnd

end BCCK.WhiteChaosHigherMoments

module
public import BCCK.ColoredSourceChaosSum
public import BCCK.GeometricChaosLp
/-! # Original colored heat-chaos convergence in every finite real-order Lq

The exact original Gamma/Laplace coefficient gives the strict critical damping
threshold. Proved original heat-kernel energies and homogeneous Nelson bounds
then give actual Lq convergence to the SAME original colored L² chaos sum.
This unit asserts no colored mild identity or new source Gaussian model.
-/

@[expose] public section
open scoped NNReal ENNReal
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredChaosHigherMoments

/-- The exact ORIGINAL positive-order coefficient Cγ, before damping or coupling. -/
def constant (γ r C : ℝ) : ℝ :=
  HeatExponentialEnergy.coefficient γ r C * Real.Gamma (2*γ-r+1)

/-- Nelson multiplies the actual colored one-step coefficient by exactly q−1. -/
def ratio (γ r C β q ρ : ℝ) : ℝ :=
  (q-1)*ColoredHeatChainEnergy.lagConstant γ r C ρ β

/-- The exact real-order critical damping, with source exponent 1/(1+2γ−r). -/
def critical (γ r C β q : ℝ) : ℝ :=
  (constant γ r C * (q-1) * β^2) ^ (1+2*γ-r)⁻¹

/-- The actual source Gamma domain proves the coefficient nonnegative, allowing C=0. -/
theorem constant_nonneg (γ r C : ℝ) (hγ : 0 < γ) (hγr : 2*γ < r)
    (hC : 0 ≤ C) (hD : 0 < 1+2*γ-r) : 0 ≤ constant γ r C :=
  mul_nonneg (HeatExponentialEnergy.coefficient_nonneg γ r C hγ hγr hC)
    (Real.Gamma_pos_of_pos (by linarith)).le

/-- The actual real-order critical rate is nonnegative, including zero coupling. -/
theorem critical_nonneg (γ r C β q : ℝ) (hq : 2 ≤ q) (hγ : 0 < γ)
    (hγr : 2*γ < r) (hC : 0 ≤ C) (hD : 0 < 1+2*γ-r) :
    0 ≤ critical γ r C β q :=
  Real.rpow_nonneg (mul_nonneg (mul_nonneg
    (constant_nonneg γ r C hγ hγr hC hD) (by linarith)) (sq_nonneg β)) _

/-- The genuine strict geometric ratio is equivalent to the exact critical threshold. -/
theorem ratio_lt_one_iff (γ r C β q ρ : ℝ) (hq : 2 ≤ q) (hρ : 0 < ρ)
    (hγ : 0 < γ) (hγr : 2*γ < r) (hC : 0 ≤ C) (hD : 0 < 1+2*γ-r) :
    ratio γ r C β q ρ < 1 ↔ critical γ r C β q < ρ := by
  let d := 1+2*γ-r
  have hd : 0 < d := hD
  let a := constant γ r C * (q-1) * β^2
  have ha : 0 ≤ a := mul_nonneg (mul_nonneg
    (constant_nonneg γ r C hγ hγr hC hD) (by linarith)) (sq_nonneg β)
  have he : ratio γ r C β q ρ = a / ρ^d := by
    rw [ratio,ColoredHeatDamping.lag_eq γ r C ρ β hρ]
    have hd' : 2*γ-r+1 = d := by dsimp [d]; ring
    simp only [hd',Real.rpow_neg hρ.le,div_eq_mul_inv]
    dsimp only [a,constant]
    rw [hd']
    ring
  change ratio γ r C β q ρ < 1 ↔ a^d⁻¹ < ρ
  rw [he,div_lt_iff₀ (Real.rpow_pos_of_pos hρ _),one_mul]
  have hai := Real.rpow_nonneg ha d⁻¹
  rw [← Real.rpow_lt_rpow_iff hai hρ.le hd,Real.rpow_inv_rpow ha hd.ne']


open MeasureTheory
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2*γ < r) (hC : 0 ≤ C) (hD : 0 < 1+2*γ-r)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (β : ℝ)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
local notation "Hγ" => RieszSobolev.Sobolev μ γ p k.measurable
variable (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p k.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ
    (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p k.measurable)))
local notation "K" => ColoredSourceChaosSum.kernels μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β
local notation "V" => ColoredSourceChaosSum.value μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis
local notation "I" => HilbertWienerTransport.integral D basis

/-- Actual higher-integrability series data retain their same original Lq norm bound. -/
theorem lpNorm_from_hasSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {F : Lp ℝ 2 P} {f : ℕ → Lp ℝ q P} {B : ℝ}
    (hdata : ∃ h : MemLp F q P, HasSum f (h.toLp F) ∧ ‖h.toLp F‖ ≤ B) :
    MemLp F q P ∧ lpNorm F q P ≤ B := by
  obtain ⟨h,_,hb⟩ := hdata
  exact ⟨h,(Lp.norm_toLp _ h).symm.le.trans hb⟩

/-- The ORIGINAL colored heat-chaos L² sum is its genuinely convergent original Lq sum. -/
abbrev hasSum_lp (q : ℝ) (hq : 2 ≤ q) (ρ : ℝ) (hρ : 0 < ρ)
    (hratio : ratio γ r C β q ρ < 1) (t : ℝ) (ht : 0 < t) (x : X) :=
  GeometricChaosLp.hasSum_lp (H := RieszSobolev.Sobolev μ γ p k.measurable)
    (Ω := Ω) (P := P) D basis (K t ht x) (V t ht x)
    (ColoredSourceChaosSum.hasSum_value μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β
      D basis t ht x) (lpNorm u₀ ∞ μ)
    (ColoredHeatChainEnergy.lagConstant γ r C ρ β) (ρ*t) lpNorm_nonneg
    (ColoredHeatChainEnergy.lagConstant_nonneg r C γ hγ hγr hC β ρ hρ hD)
    (fun n ↦ ColoredSourceChaosSum.norm_integral_sq_le μ p k r C hu γ hγ hγr hC hD
      u₀ h₀ hb β D basis ρ hρ t ht x n) q hq hratio

/-- The exact original colored class has the real-order geometric norm bound. -/
abbrev lpNorm_value_le (q : ℝ) (hq : 2 ≤ q) (ρ : ℝ) (hρ : 0 < ρ)
    (hratio : ratio γ r C β q ρ < 1) (t : ℝ) (ht : 0 < t) (x : X) :=
  letI : Fact (1 ≤ ENNReal.ofReal q) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)⟩
  lpNorm_from_hasSum (hasSum_lp μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β
    D basis q hq ρ hρ hratio t ht x)
end BCCK.ColoredChaosHigherMoments

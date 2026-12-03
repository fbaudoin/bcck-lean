module
public import BCCK.FundamentalColoredReversal

/-! # Damped all-order energy on the original singular Riesz endpoint chain -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.FundamentalColoredEnergy
open FundamentalColoredHalf

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (β : ℝ)
  (hp : Measurable (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s+t) x y)
  (γ r C : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hC : 0 ≤ C)
  (hD : 0 < 1+2*γ-r)
  (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))

local notation "κ" => RieszKernel.kernel γ p
local notation "L" => ColoredHeatChainEnergy.lagConstant γ r C
local notation "E" => energy μ p β (K := κ)

include hp hn hmass hsym hCK hγ h2γr hC hD hu in
/-- The late half gains the original Riesz lag coefficient at the true endpoint scale. -/
theorem lateEnergy_damped (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X)
    (ρ B : ℝ) (hρ : 0 < ρ) (hB : 0 ≤ B)
    (hprior : ∀ s > 0, ∀ z, E n s z y ≤
      ENNReal.ofReal (B*s^(-2*r)*Real.exp (ρ*s))) :
    lateEnergy μ p β (K := κ) n T x y ≤
      ENNReal.ofReal ((B*(T/2)^(-2*r))*L ρ β*Real.exp (ρ*T)) := by
  let B' := B*(T/2)^(-2*r)
  have hB' : 0 ≤ B' := mul_nonneg hB (Real.rpow_nonneg (half_pos hT).le _)
  let I := Ico (T/2) T ∩ Ioi (0:ℝ)
  have hsub : I ⊆ Ioo 0 T := fun _ hs ↦ ⟨hs.2,hs.1.2⟩
  let M := fun s : ℝ ↦ ENNReal.ofReal (B'*Real.exp (ρ*s))
  have hm : ∀ s ∈ I, ∀ z, E n s z y ≤ M s := by
    intro s hs z
    refine (hprior s hs.2 z).trans (ENNReal.ofReal_le_ofReal ?_)
    have hs' := Real.rpow_le_rpow_of_nonpos (half_pos hT) hs.1.1
      (show -2*r ≤ 0 by nlinarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs' hB)
      (Real.exp_pos _).le
  refine (lateEnergy_le μ (RieszKernel.measurable γ p hp) p β hp n T x y M hm).trans ?_
  let A := β^2 * HeatExponentialEnergy.coefficient γ r C
  let H := fun s : ℝ ↦ M s*ENNReal.ofReal (A*(T-s)^(2*γ-r))
  have hA : 0 ≤ A := mul_nonneg (sq_nonneg _) (HeatExponentialEnergy.coefficient_nonneg γ r C hγ h2γr hC)
  calc
    _ ≤ ∫⁻ s in I, H s := by
      apply setLIntegral_mono' (measurableSet_Ico.inter measurableSet_Ioi)
      intro s hs
      exact mul_le_mul' le_rfl (ColoredHeatChainEnergy.row_energy_le μ p hp hn hmass hsym hCK
        r C hu γ hγ h2γr hC β (T-s) (sub_pos.mpr hs.1.2) x)
    _ ≤ ∫⁻ s in Ioo 0 T, H s := lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
    _ ≤ _ := by
      refine (HeatExponentialEnergy.integral_le (2*γ-r) ρ A B' T (by linarith)
        hρ hA hB' hT).trans_eq ?_
      congr 1
      unfold ColoredHeatChainEnergy.lagConstant
      dsimp [A,B']
      ring

include hp hn hmass hsym hCK hγ h2γr hC hD hu in
/-- The literal nonsmoothed colored endpoint chain has its full two-half damping bound. -/
theorem damped_energy (ρ : ℝ) (hρ : 0 < ρ) (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :
    E n T x y ≤ ENNReal.ofReal
      (C^2*(2*2^(2*r)*L ρ β)^n*T^(-2*r)*Real.exp (ρ*T)) := by
  let R := 2*2^(2*r)*L ρ β
  have hL : 0 ≤ L ρ β := ColoredHeatChainEnergy.lagConstant_nonneg r C γ hγ h2γr hC β ρ hρ hD
  have hR : 0 ≤ R := mul_nonneg (by positivity) hL
  induction n generalizing T x y with
  | zero =>
    unfold energy
    rw [ColoredHeatChainMeasure.energy_zero]
    simp only [pow_zero,mul_one]
    apply ENNReal.ofReal_le_ofReal
    have h := pow_le_pow_left₀ (hn T hT x y) (hu T hT x y) 2
    have hpow : (T^(-r))^2 = T^(-2*r) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hT.le]
      congr 1
      norm_num
      ring
    rw [mul_pow,hpow] at h
    exact h.trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (mul_nonneg hρ.le hT.le)))
  | succ n ih =>
    have hB : 0 ≤ C^2*R^n := mul_nonneg (sq_nonneg _) (pow_nonneg hR _)
    have hx := lateEnergy_damped μ p β hp hn hmass hsym hCK γ r C hγ h2γr hC hD hu n T hT x y
      ρ (C^2*R^n) hρ hB (fun s hs z ↦ ih s hs z y)
    have hy := lateEnergy_damped μ p β hp hn hmass hsym hCK γ r C hγ h2γr hC hD hu n T hT y x
      ρ (C^2*R^n) hρ hB (fun s hs z ↦ ih s hs z x)
    have hh : (T/2)^(-2*r) = T^(-2*r)*2^(2*r) := by
      rw [Real.div_rpow hT.le (by norm_num),show -2*r = -(2*r) by ring,
        Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul]
    refine (FundamentalColoredReversal.energy_le_halves μ (RieszKernel.measurable γ p hp)
      p β hp hsym n T x y).trans ((add_le_add hx hy).trans_eq ?_)
    have hB0 : 0 ≤ (C^2*R^n*(T/2)^(-2*r))*L ρ β*Real.exp (ρ*T) :=
      mul_nonneg (mul_nonneg (mul_nonneg hB (Real.rpow_nonneg (half_pos hT).le _)) hL)
        (Real.exp_pos _).le
    rw [← ENNReal.ofReal_add hB0 hB0,hh]
    congr 1
    simp only [pow_succ,R]
    ring

end BCCK.FundamentalColoredEnergy

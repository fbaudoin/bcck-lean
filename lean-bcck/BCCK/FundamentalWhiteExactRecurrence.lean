module
public import BCCK.FundamentalWhiteTensor

/-! # The source half-time recurrence for the actual white Hilbert norm supremum -/

@[expose] public section
open MeasureTheory Set Filter
open scoped NNReal ENNReal TensorProduct
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.FundamentalWhiteExactRecurrence

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (β : ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C)
  (hU : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))

local notation "E" => FundamentalWhiteEnergy.energy μ p β
local notation "L" => FundamentalWhiteEnergy.lateEnergy μ p β
local notation "G" => FundamentalWhiteTensor.kernel μ p β heat r C hr hr1 hC hU
local notation "hd" => fun t ht x ↦ hU t ht x x

/-- Endpoint supremum of the actual chronological white energy. -/
def energySup (n : ℕ) (T : ℝ) : ℝ≥0∞ := ⨆ x : X, ⨆ y : X, E n T x y
local notation "M" => energySup μ p β

omit [SigmaFinite μ] in
theorem energy_le_sup (n : ℕ) (T : ℝ) (x y : X) : E n T x y ≤ M n T :=
  le_iSup_of_le x (le_iSup_of_le y le_rfl)

include heat hr hr1 hC hU in
theorem energySup_le_damped (ρ : ℝ) (hρ : 0 < ρ) (n : ℕ) (T : ℝ) (hT : 0 < T) :
    M n T ≤ ENNReal.ofReal (C^2*(2*β^2*2^(2*r)*WhiteHeatChainEnergy.lagConstant r C ρ)^n *
        T^(-2*r)*Real.exp (ρ*T)) :=
  iSup_le fun x ↦ iSup_le fun y ↦ FundamentalWhiteEnergy.damped_energy μ p β
    heat.measurable heat.symmetric heat.chapman r C hd hr hr1 hC heat.nonneg hU ρ hρ n T hT x y

include heat hr hr1 hC hU in
theorem energySup_lt_top (n : ℕ) (T : ℝ) (hT : 0 < T) : M n T < ⊤ :=
  (energySup_le_damped μ p β heat r C hr hr1 hC hU 1 zero_lt_one n T hT).trans_lt
    ENNReal.ofReal_lt_top

/-- The preceding finite supremum is the original real supremum of Hilbert norms. -/
theorem energySup_toReal (n : ℕ) (T : ℝ) (hT : 0 < T) :
    (M n T).toReal = ⨆ x : X, ⨆ y : X, (n.factorial : ℝ)*‖(G n T hT x y).val‖^2 := by
  have hM := energySup_lt_top μ p β heat r C hr hr1 hC hU n T hT
  unfold energySup
  rw [ENNReal.toReal_iSup (fun x ↦
    ((le_iSup (fun x : X ↦ ⨆ y : X, E n T x y) x).trans_lt hM).ne)]
  congr 1
  funext x
  rw [ENNReal.toReal_iSup (fun y ↦ ((energy_le_sup μ p β n T x y).trans_lt hM).ne)]
  congr 1
  funext y
  exact (FundamentalWhiteTensor.factorial_norm_sq μ p β heat r C hr hr1 hC hU n T hT x y).symm

private theorem lintegral_lag (T : ℝ) (F : ℝ → ℝ≥0∞) :
    (∫⁻ s in Ioo 0 T ∩ Ico (T/2) T, F s) = ∫⁻ u in Ioc 0 (T/2), F (T-u) := by
  let e : ℝ ≃ᵐ ℝ :=
    ⟨⟨(fun u ↦ T-u), (fun u ↦ T-u), (fun u ↦ by ring), (fun u ↦ by ring)⟩,
      by change Measurable (fun u : ℝ ↦ T-u); fun_prop,
      by change Measurable (fun u : ℝ ↦ T-u); fun_prop⟩
  have hs : (fun u : ℝ ↦ T-u) ⁻¹' (Ioo 0 T ∩ Ico (T/2) T) = Ioc 0 (T/2) := by
    ext u
    change ((0 < T-u ∧ T-u < T) ∧ (T/2 ≤ T-u ∧ T-u < T)) ↔ (0 < u ∧ u ≤ T/2)
    constructor
    · rintro ⟨⟨_, h₁⟩, h₂, _⟩
      exact ⟨by linarith,by linarith⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  rw [← hs]
  exact ((volume.measurePreserving_sub_left T).setLIntegral_comp_preimage_emb
    e.measurableEmbedding F _).symm

include heat hr hr1 hC hU in
theorem lateEnergy_le_sup (n : ℕ) (T : ℝ) (x y : X) :
    L n T x y ≤ ENNReal.ofReal (β^2*(C*2^(-r))) *
      ∫⁻ u in Ioc 0 (T/2), ENNReal.ofReal (u^(-r)) * M n (T-u) := by
  have hprior (s : ℝ) (_hs : s ∈ Ico (T/2) T) (hs' : 0 < s) (z : X) :
      E n s z y ≤ ENNReal.ofReal ((M n s).toReal) := by
    rw [ENNReal.ofReal_toReal (energySup_lt_top μ p β heat r C hr hr1 hC hU n s hs').ne]
    exact energy_le_sup μ p β n s z y
  have h := FundamentalWhiteEnergy.lateEnergy_le μ p β heat.measurable heat.symmetric heat.chapman
    r C hd n T x y (fun s ↦ (M n s).toReal) hprior
  refine h.trans_eq ?_
  rw [lintegral_lag]
  simp only [sub_sub_cancel]
  have hc : 0 ≤ C*2^(-r) := mul_nonneg hC (Real.rpow_nonneg (by norm_num) _)
  have he :
      (∫⁻ u in Ioc 0 (T/2), ENNReal.ofReal ((M n (T-u)).toReal) *
        ENNReal.ofReal ((C*2^(-r))*u^(-r))) =
      ∫⁻ u in Ioc 0 (T/2), ENNReal.ofReal (C*2^(-r)) *
        (ENNReal.ofReal (u^(-r)) * M n (T-u)) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hs : 0 < T-u := by linarith [hu.1,hu.2]
    rw [ENNReal.ofReal_toReal (energySup_lt_top μ p β heat r C hr hr1 hC hU n (T-u) hs).ne,
      ENNReal.ofReal_mul hc]
    ac_rfl
  rw [he,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (sq_nonneg _)]

include heat hr hr1 hC hU in
/-- The actual white factorial-norm supremum obeys the source half-time recurrence. -/
theorem energySup_succ_le (n : ℕ) (T : ℝ) :
    M (n+1) T ≤ ENNReal.ofReal (2*β^2*(C*2^(-r))) *
      ∫⁻ u in Ioc 0 (T/2), ENNReal.ofReal (u^(-r)) * M n (T-u) := by
  apply iSup_le
  intro x
  apply iSup_le
  intro y
  refine (FundamentalWhiteEnergy.energy_le_halves μ p β heat.measurable heat.symmetric n T x y).trans ?_
  have h₁ := lateEnergy_le_sup μ p β heat r C hr hr1 hC hU n T x y
  have h₂ := lateEnergy_le_sup μ p β heat r C hr hr1 hC hU n T y x
  refine (add_le_add h₁ h₂).trans_eq ?_
  have hc : 0 ≤ β^2*(C*2^(-r)) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg hC (Real.rpow_nonneg (by norm_num) _))
  rw [← add_mul, ← ENNReal.ofReal_add hc hc]
  congr 2
  ring

end BCCK.FundamentalWhiteExactRecurrence

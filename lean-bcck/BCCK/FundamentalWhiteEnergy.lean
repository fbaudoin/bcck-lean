module
public import BCCK.FundamentalKernel
public import BCCK.FundamentalHalfEnergy
public import BCCK.WhiteHeatChainEnergy

/-! # The literal white fundamental energy and its all-degree damped bound -/
@[expose] public section
noncomputable section
namespace BCCK.FundamentalWhiteEnergy
open MeasureTheory Set
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (β : ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧ (∫ z, p s x z * p t z y ∂μ) = p (s+t) x y)

local notation "P" => WhiteHeatChainMeasure.tuple μ
local notation "C" => WhiteHeatChainRecursion.chain p
local notation "initial" => fun y s z ↦ p s z y

/-- The exact ordered white fundamental-chain squared energy with two heat endpoints. -/
def energy (n : ℕ) (T : ℝ) (x y : X) : ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal (C ((initial) y) β n w T x ^ 2) ∂P n

/-- The actual white energy on the late-last region. -/
def lateEnergy (n : ℕ) (T : ℝ) (x y : X) : ℝ≥0∞ :=
  ∫⁻ w in {w : Fin (n+1) → ℝ × X | T/2 ≤ (w (Fin.last n)).1},
    ENNReal.ofReal (C ((initial) y) β (n+1) w T x ^ 2) ∂P (n+1)

set_option maxHeartbeats 1200000 in
include hp hsym in
/-- The literal two-half bound for the actual white squared energy, at swapped endpoints. -/
theorem energy_le_halves (n : ℕ) (T : ℝ) (x y : X) :
    energy μ p β (n+1) T x y ≤ lateEnergy μ p β n T x y + lateEnergy μ p β n T y x := by
  let F := fun w : Fin (n+1) → ℝ × X ↦ ENNReal.ofReal (C ((initial) y) β (n+1) w T x ^ 2)
  let G := fun w : Fin (n+1) → ℝ × X ↦ ENNReal.ofReal (C ((initial) x) β (n+1) w T y ^ 2)
  have hi (v : X) : Measurable (Function.uncurry ((initial) v)) :=
    hp.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have hm (a b : X) : Measurable (fun w : Fin (n+1) → ℝ × X ↦
      ENNReal.ofReal (C ((initial) b) β (n+1) w T a ^ 2)) :=
    (((WhiteHeatChainRecursion.measurable_chain p ((initial) b) β hp (hi b) (n+1)).comp
      (measurable_const.prodMk measurable_const |>.prodMk measurable_id)).pow_const 2).ennreal_ofReal
  change (∫⁻ w, F w ∂P (n+1)) ≤
    (∫⁻ w in {w | T/2 ≤ (w (Fin.last n)).1}, F w ∂P (n+1)) +
    (∫⁻ w in {w | T/2 ≤ (w (Fin.last n)).1}, G w ∂P (n+1))
  refine FundamentalHalfEnergy.half_bound μ T n F G (hm x y) (hm y x) ?_ ?_
  · intro w hw
    dsimp only [F]
    rw [← FundamentalKernel.ordered_eq_chain p β y]
    simp [FundamentalKernel.ordered,hw]
  · intro w
    dsimp only [F,G]
    rw [← FundamentalKernel.ordered_eq_chain p β y, ← FundamentalKernel.ordered_eq_chain p β x,
      FundamentalKernel.ordered_reverse p hsym]


/-- The same earlier chain with last time read on the half interval. -/
def halfPrior (n : ℕ) (T : ℝ) (y : X) (q : (ℝ × (Fin n → ℝ × X)) × X) : ℝ :=
  if T/2 ≤ q.1.1 then WhiteHeatChainEnergy.earlier p ((initial) y) β n q else 0

include hp in
theorem measurable_halfPrior (n : ℕ) (T : ℝ) (y : X) :
    Measurable (halfPrior p β n T y) := by
  have hi : Measurable (Function.uncurry ((initial) y)) :=
    hp.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  exact Measurable.ite (measurableSet_le measurable_const measurable_fst.fst)
    (WhiteHeatChainEnergy.measurable_earlier p ((initial) y) β hp hi n) measurable_const

include hp in
/-- Last-slot transport with the actual late region inserted before any bound. -/
theorem lateEnergy_eq (n : ℕ) (T : ℝ) (x y : X) :
    lateEnergy μ p β n T x y =
      ENNReal.ofReal (β^2) *
        ∫⁻ q, ENNReal.ofReal ((RandomCovarianceEnergy.temporalWeighted
          (AdditiveHeatConvolution.kernel p T x) (halfPrior p β n T y) q)^2)
          ∂(TemporalNoise.timeMeasure.prod (P n)).prod μ := by
  have hf := ((RandomCovarianceEnergy.measurable_temporalWeighted
    (AdditiveHeatConvolution.measurable_kernel p hp T x)
    (measurable_halfPrior p β hp n T y)).pow_const 2).ennreal_ofReal
  let L : Set (Fin (n+1) → ℝ × X) := {w | T/2 ≤ (w (Fin.last n)).1}
  have hL : MeasurableSet L := measurableSet_le measurable_const (measurable_pi_apply _).fst
  unfold lateEnergy
  rw [← lintegral_indicator hL, ← WhiteHeatChainMeasure.lintegral_reshape μ n _ hf,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro w
  by_cases hw : w ∈ L
  · rw [indicator_of_mem hw,WhiteHeatChainEnergy.chain_reshape p ((initial) y) β n]
    have hh : T/2 ≤ (WhiteHeatChainMeasure.reshape n w).1.1 := by
      rw [WhiteHeatChainMeasure.reshape_apply]
      exact hw
    simp only [halfPrior,RandomCovarianceEnergy.temporalWeighted,ite_eq_left hh,
      WhiteHeatChainEnergy.weighted,mul_pow,ENNReal.ofReal_mul (sq_nonneg β)]
  · rw [indicator_of_notMem hw]
    have hh : ¬T/2 ≤ (WhiteHeatChainMeasure.reshape n w).1.1 := by
      rw [WhiteHeatChainMeasure.reshape_apply]
      exact hw
    simp [halfPrior,RandomCovarianceEnergy.temporalWeighted,hh]


variable (r Cdiag : ℝ) (hu : ∀ t > 0, ∀ x, p t x x ≤ Cdiag*t^(-r))

set_option maxHeartbeats 900000 in
include hp hsym hCK hu in
/-- The late-half estimate uses only earlier coefficients on the matching original time interval. -/
theorem lateEnergy_le (n : ℕ) (T : ℝ) (x y : X) (M : ℝ → ℝ)
    (hprior : ∀ s ∈ Ico (T/2) T, 0 < s → ∀ z,
      energy μ p β n s z y ≤ ENNReal.ofReal (M s)) :
    lateEnergy μ p β n T x y ≤ ENNReal.ofReal (β^2) *
      ∫⁻ s in Ioo 0 T ∩ Ico (T/2) T,
        ENNReal.ofReal (M s) * ENNReal.ofReal ((Cdiag*2^(-r))*(T-s)^(-r)) := by
  let H := fun s : ℝ ↦ if T/2 ≤ s then M s else 0
  have hH : ∀ s ∈ Ioo (0:ℝ) T, ∀ z,
      (∫⁻ w, ENNReal.ofReal (halfPrior p β n T y ((s,w),z)^2) ∂P n) ≤ ENNReal.ofReal (H s) := by
    intro s hs z
    by_cases h : T/2 ≤ s
    · simpa only [halfPrior,ite_eq_left h,H,WhiteHeatChainEnergy.earlier,energy] using
        hprior s ⟨h,hs.2⟩ hs.1 z
    · simp [halfPrior,H,h]
  rw [lateEnergy_eq μ p β hp]
  refine mul_le_mul' le_rfl
    ((TimeWeightedWhiteHeatEnergy.energy_le (P n) μ p hp hsym hCK r Cdiag hu
      T x (halfPrior p β n T y) (measurable_halfPrior p β hp n T y) H hH).trans_eq ?_)
  let A := fun s : ℝ ↦ ENNReal.ofReal (M s) * ENNReal.ofReal ((Cdiag*2^(-r))*(T-s)^(-r))
  let I := Ico (T/2) T
  rw [inter_comm,← Measure.restrict_restrict measurableSet_Ico,← lintegral_indicator measurableSet_Ico]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  change ENNReal.ofReal (H s) * _ = I.indicator A s
  by_cases h : T/2 ≤ s
  · rw [indicator_of_mem (show s ∈ I from ⟨h,hs.2⟩)]
    simp only [H,ite_eq_left h,A]
  · rw [indicator_of_notMem (show s ∉ I from fun h' ↦ h h'.1)]
    simp only [H,ite_eq_right h,ENNReal.ofReal_zero,zero_mul]


set_option maxHeartbeats 1400000 in
include hp hsym hCK hu in
/-- Actual half-energy obeys the exact damped bound at the smaller observation time. -/
theorem lateEnergy_damped (hr : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ Cdiag)
    (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) (ρ B : ℝ) (hρ : 0 < ρ) (hB : 0 ≤ B)
    (hprior : ∀ s > 0, ∀ z, energy μ p β n s z y ≤
      ENNReal.ofReal (B*s^(-2*r)*Real.exp (ρ*s))) :
    lateEnergy μ p β n T x y ≤
      ENNReal.ofReal (β^2*(B*(T/2)^(-2*r))*WhiteHeatChainEnergy.lagConstant r Cdiag ρ *
        Real.exp (ρ*T)) := by
  let B' := B*(T/2)^(-2*r)
  have hb' : 0 ≤ B' := mul_nonneg hB (Real.rpow_nonneg (half_pos hT).le _)
  have he : ∀ s ∈ Ioo (0:ℝ) T, ∀ z,
      (∫⁻ w, ENNReal.ofReal (halfPrior p β n T y ((s,w),z)^2) ∂P n) ≤
        ENNReal.ofReal (B'*Real.exp (ρ*s)) := by
    intro s hs z
    by_cases h : T/2 ≤ s
    · have ht := Real.rpow_le_rpow_of_nonpos (half_pos hT) h
        (show -2*r ≤ 0 by linarith)
      have hM := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hB) (Real.exp_pos (ρ*s)).le)
      simpa only [halfPrior,ite_eq_left h,WhiteHeatChainEnergy.earlier,energy] using
        (hprior s hs.1 z).trans hM
    · simp [halfPrior,h]
  have hb := TimeWeightedWhiteHeatEnergy.exponential_bound (P n) μ p hp hsym hCK r Cdiag hu
    hr1 hC T hT x (halfPrior p β n T y) (measurable_halfPrior p β hp n T y)
    ρ B' hρ hb' he
  rw [lateEnergy_eq μ p β hp]
  refine (mul_le_mul' le_rfl hb).trans_eq ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg β)]
  congr 1
  unfold WhiteHeatChainEnergy.lagConstant
  ring

set_option maxHeartbeats 1400000 in
include hp hsym hCK hu in
/-- White endpoint-chain energy has the all-degree source damping bound. -/
theorem damped_energy (hr : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ Cdiag)
    (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
    (hU : ∀ t > 0, ∀ x y, p t x y ≤ Cdiag*t^(-r))
    (ρ : ℝ) (hρ : 0 < ρ) (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :
    energy μ p β n T x y ≤
      ENNReal.ofReal (Cdiag^2*(2*β^2*2^(2*r)*WhiteHeatChainEnergy.lagConstant r Cdiag ρ)^n *
        T^(-2*r)*Real.exp (ρ*T)) := by
  let L := WhiteHeatChainEnergy.lagConstant r Cdiag ρ
  let R := 2*β^2*2^(2*r)*L
  have hR : 0 ≤ R := by
    dsimp only [R,L]
    exact mul_nonneg (by positivity) (WhiteHeatChainEnergy.lagConstant_nonneg r Cdiag ρ hr1 hC hρ)
  induction n generalizing T x y with
  | zero =>
    simp only [energy,WhiteHeatChainRecursion.chain,lintegral_const,measure_univ,mul_one,pow_zero]
    apply ENNReal.ofReal_le_ofReal
    have h := pow_le_pow_left₀ (hn T hT x y) (hU T hT x y) 2
    have hpow : (T^(-r))^2 = T^(-2*r) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hT.le]
      congr 1
      norm_num
      ring
    rw [mul_pow,hpow] at h
    exact h.trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (mul_nonneg hρ.le hT.le)))
  | succ n ih =>
    have hB : 0 ≤ Cdiag^2*R^n := mul_nonneg (sq_nonneg _) (pow_nonneg hR _)
    have hx := lateEnergy_damped μ p β hp hsym hCK r Cdiag hu hr hr1 hC n T hT x y
      ρ (Cdiag^2*R^n) hρ hB (fun s hs z ↦ ih s hs z y)
    have hy := lateEnergy_damped μ p β hp hsym hCK r Cdiag hu hr hr1 hC n T hT y x
      ρ (Cdiag^2*R^n) hρ hB (fun s hs z ↦ ih s hs z x)
    have hh : (T/2)^(-2*r) = T^(-2*r)*2^(2*r) := by
      rw [Real.div_rpow hT.le (by norm_num),show -2*r = -(2*r) by ring,
        Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul]
    refine (energy_le_halves μ p β hp hsym n T x y).trans
      ((add_le_add hx hy).trans_eq ?_)
    have hL : 0 ≤ WhiteHeatChainEnergy.lagConstant r Cdiag ρ :=
      WhiteHeatChainEnergy.lagConstant_nonneg r Cdiag ρ hr1 hC hρ
    have hB0 : 0 ≤ β^2*(Cdiag^2*R^n*(T/2)^(-2*r))*
        WhiteHeatChainEnergy.lagConstant r Cdiag ρ*Real.exp (ρ*T) :=
      mul_nonneg
        (mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg hB (Real.rpow_nonneg (half_pos hT).le _))) hL)
        (Real.exp_pos _).le
    rw [← ENNReal.ofReal_add hB0 hB0,hh]
    congr 1
    simp only [pow_succ,R,L]
    ring

end BCCK.FundamentalWhiteEnergy

module
public import BCCK.FundamentalColoredLatePairing

/-! The real Lebesgue form of the source first-half signed pairing identity. -/

@[expose] public section
open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.FundamentalColoredLatePairingReal
open PositiveMixedCovariance FundamentalColoredMixedTensor FundamentalColoredLatePairing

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

local notation "RK" => RieszKernel.kernel γ p
local notation "hRK" => RieszKernel.measurable γ p hp
local notation "TM" => PositiveTimePiL2Equivalence.realMeasure
local notation "PX" => FiniteProductL2Tensor.tupleMeasure μ
local notation "FK" => FiniteFactorKernel.kernel (K := RK)
local notation "Pair" => pairing μ p β hp hn hmass hsym hCK γ r C hγ h2γr hC hD hu
local notation "Late" => FundamentalColoredHalf.lateEnergy μ p β (K := RK)

theorem pairing_nonneg (hβ : 0 ≤ β) (n : ℕ) (s : ℝ) (z z' y : X) : 0 ≤ Pair n s z z' y := by
  by_cases hs : 0 < s
  · rw [pairing, dite_eq_left hs, factorial_inner_eq μ p β hp hn hmass hsym hCK
      γ r C hγ h2γr hC hD hu hβ n s hs z z' y]
    exact ENNReal.toReal_nonneg
  · simp [pairing,hs]

include hp in
private theorem measurable_mixed_raw (n : ℕ) (y : X) :
    Measurable (fun q : ℝ × (X × X) ↦ mixed (TM n) (PX n) (K := FK n)
      (FundamentalColoredTensor.raw p β n q.1 q.2.1 y)
      (FundamentalColoredTensor.raw p β n q.1 q.2.2 y)) := by
  let F := fun q : ((ℝ × (Fin n → ℝ)) × X) × (Fin n → X) ↦
    FundamentalColoredTensor.raw p β n q.1.1.1 q.1.2 y (q.1.1.2,q.2)
  have hF : Measurable F := by
    have hmp := FundamentalWhiteJoint.measurable_ordered p β hp n
    have hmap : Measurable (fun q : ((ℝ × (Fin n → ℝ)) × X) × (Fin n → X) ↦
        ((q.1.1.1,(q.1.2,y)),fun i ↦ (q.1.1.2 i,q.2 i))) :=
      (measurable_fst.fst.fst.prodMk (measurable_fst.snd.prodMk measurable_const)).prodMk
        (Measurable.of_eval fun i ↦ ((measurable_pi_apply i).comp measurable_fst.fst.snd).prodMk
          ((measurable_pi_apply i).comp measurable_snd))
    unfold F FundamentalColoredTensor.raw ColoredHeatChainMeasure.separatedChain
    simp_rw [← FundamentalKernel.ordered_eq_chain]
    exact hmp.comp hmap
  let U := ExtendedCovarianceEnergy.integratedPrior (PX n) F (L := FK n)
  have hU : Measurable U := ExtendedCovarianceEnergy.measurable_integratedPrior (PX n)
    (FiniteFactorKernel.measurable_kernel hRK n) F hF
  let V := fun q : (ℝ × (X × X)) × ((Fin n → ℝ) × (Fin n → X)) ↦
    U (((q.1.1,q.2.1),q.2.2),q.1.2.1) * U (((q.1.1,q.2.1),q.2.2),q.1.2.2)
  have hV : Measurable V :=
    (hU.comp (((measurable_fst.fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd).prodMk
      measurable_fst.snd.fst)).mul
    (hU.comp (((measurable_fst.fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd).prodMk
      measurable_fst.snd.snd))
  exact hV.lintegral_prod_right' (ν := (TM n).prod (PX n))

set_option maxHeartbeats 1000000 in
theorem measurable_pairing (hβ : 0 ≤ β) (n : ℕ) (y : X) :
    Measurable (fun q : ℝ × (X × X) ↦ Pair n q.1 q.2.1 q.2.2 y) := by
  let P : Set (ℝ × (X × X)) := {q | 0 < q.1}
  let F := fun q : ℝ × (X × X) ↦ (mixed (TM n) (PX n) (K := FK n)
    (FundamentalColoredTensor.raw p β n q.1 q.2.1 y)
    (FundamentalColoredTensor.raw p β n q.1 q.2.2 y)).toReal
  have hP : MeasurableSet P := measurableSet_lt measurable_const measurable_fst
  have hF : Measurable F := (measurable_mixed_raw μ p β hp γ n y).ennreal_toReal
  have hEq : (fun q : ℝ × (X × X) ↦ Pair n q.1 q.2.1 q.2.2 y) = P.indicator F := by
    funext q
    by_cases h : 0 < q.1
    · rw [pairing, dite_eq_left h, indicator_of_mem (show q ∈ P from h)]
      exact factorial_inner_eq μ p β hp hn hmass hsym hCK γ r C hγ h2γr hC hD hu hβ n q.1 h q.2.1 q.2.2 y
    · rw [pairing, dite_eq_right h, indicator_of_notMem (show q ∉ P from h)]
  rw [hEq]
  exact hF.indicator hP

set_option maxHeartbeats 1200000 in
/-- The exact source mixed-pairing formula on the first half as a finite real
Lebesgue integral, with the original (G_{2gamma}) covariance representative. -/
theorem lateEnergy_eq_real_pairing (hβ : 0 < β) (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :
    (Late n T x y).toReal =
      β^2 * ∫ u in (0:ℝ)..(T/2), ∫ z, ∫ z',
        p u x z * p u x z' * (RieszKernel.kernel (2*γ) p z z').toReal *
          Pair n (T-u) z z' y ∂μ ∂μ := by
  let J := Ioc 0 (T/2)
  let dt : Measure ℝ := volume.restrict J
  let W := fun q : ℝ × (X × X) ↦
    (ENNReal.ofReal (p q.1 x q.2.1) * ENNReal.ofReal (p q.1 x q.2.2) *
      RieszKernel.kernel (2*γ) p q.2.1 q.2.2) *
      ENNReal.ofReal (Pair n (T-q.1) q.2.1 q.2.2 y)
  have hW : Measurable W := ((hp.comp
    (measurable_fst.prodMk (measurable_const.prodMk measurable_snd.fst))).ennreal_ofReal.mul
    (hp.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd.snd))).ennreal_ofReal |>.mul
    ((RieszKernel.measurable (2*γ) p hp).comp measurable_snd)).mul
    (((measurable_pairing μ p β hp hn hmass hsym hCK γ r C hγ h2γr hC hD hu hβ.le n y).comp
      ((measurable_const.sub measurable_fst).prodMk measurable_snd)).ennreal_ofReal)
  have hTon : (∫⁻ q, W q ∂dt.prod (μ.prod μ)) =
      ∫⁻ u, ∫⁻ z, ∫⁻ z', W (u,(z,z')) ∂μ ∂μ ∂dt := by
    rw [lintegral_prod _ hW.aemeasurable]
    apply lintegral_congr
    intro u
    exact lintegral_prod _ (hW.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have he := lateEnergy_eq_pairing μ p β hp hn hmass hsym hCK γ r C hγ h2γr hC hD hu hβ.le n T x y
  change Late n T x y = ENNReal.ofReal (β^2) *
    ∫⁻ u, ∫⁻ z, ∫⁻ z', W (u,(z,z')) ∂μ ∂μ ∂dt at he
  rw [← hTon] at he
  have hLate : Late n T x y < ⊤ := by
    refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt ?_
    exact (FundamentalColoredEnergy.damped_energy μ p β hp hn hmass hsym hCK
      γ r C hγ h2γr hC hD hu 1 zero_lt_one (n+1) T hT x y).trans_lt ENNReal.ofReal_lt_top
  have hfin : (∫⁻ q, W q ∂dt.prod (μ.prod μ)) ≠ ⊤ := by
    intro hz
    rw [he,hz,ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hβ 2))] at hLate
    exact (lt_irrefl _ hLate)
  have hI := integrable_toReal_of_lintegral_ne_top hW.aemeasurable hfin
  rw [he, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
    ← integral_toReal hW.aemeasurable (ae_lt_top hW hfin),
    intervalIntegral.integral_of_le (half_pos hT).le, integral_prod _ hI]
  congr 1
  change (∫ u, ∫ q : X × X, (W (u,q)).toReal ∂μ.prod μ ∂dt) = _
  apply integral_congr_ae
  have hmem : ∀ᵐ u ∂dt, u ∈ J := ae_restrict_mem measurableSet_Ioc
  filter_upwards [hmem,hI.prod_right_ae] with u huMem hrow
  rw [integral_prod _ hrow]
  apply integral_congr_ae
  filter_upwards with z
  apply integral_congr_ae
  filter_upwards with z'
  simp only [W, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hn u huMem.1 x z),
    ENNReal.toReal_ofReal (hn u huMem.1 x z'),
    ENNReal.toReal_ofReal (pairing_nonneg μ p β hp hn hmass hsym hCK
      γ r C hγ h2γr hC hD hu hβ.le n (T-u) z z' y)]

end BCCK.FundamentalColoredLatePairingReal

module
public import BCCK.SourceWhiteIncrementEnergy
public import BCCK.HeatStochasticDecomposition
public import BCCK.LocalWeightedTerms
public import BCCK.StochasticIncrementMoments

/-! # Actual original white stochastic heat increments at the source exponents -/
@[expose] public section
open MeasureTheory Set
open scoped NNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
namespace BCCK.SourceWhiteStochasticIncrement

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (k : ℝ → X → X → ℝ) (heat : SourceHeatKernelProperties.Properties μ k)
  (r dw q c C : ℝ) (hr : 0 ≤ r) (hq : 0 < q) (hc : 0 < c) (hC : 0 < C)
  (hlower : ∀ t > 0, ∀ x z,
    c * t ^ (-r) * Real.exp (-(C * (dist x z ^ dw / t) ^ q)) ≤ k t x z)
  (hupper : ∀ t > 0, ∀ x z,
    k t x z ≤ C * t ^ (-r) * Real.exp (-(c * (dist x z ^ dw / t) ^ q)))
  (sdata : SourceHeatKernelProperties.SemigroupData μ k)
  (κ W θx θt : ℝ) (hW : 0 < W)
  (hw : HeatSpatialSmoothing.WeakBakryEmery μ k κ dw W)
  (hx : 0 < θx) (hx1 : θx < 1) (ht : 0 < θt) (ht1 : θt < 1)
  (hax : -1 < -r-2*κ*θx/dw) (hat : -1 < -r-2*θt)

/-- Scalar prefactor from the two integrated original heat comparisons, the
short interval, and the moment cap. It is independent of the noise and field. -/
def windowConstant (r dw C κ θx θt : ℝ) (T : ℝ≥0) (p M Lx Lt : ℝ) : ℝ :=
  let ex := -r-2*κ*θx/dw
  let et := -r-2*θt
  let H := GivenGridBracket.constant p ^ (2/p) * M ^ (2/p)
  let Kx := H * Lx * ((T:ℝ)^(ex+1)/(ex+1))
  let Kt := H * Lt * ((T:ℝ)^(et+1)/(et+1))
  let Ks := H * (C*2^(-r)) * ((T:ℝ)^(-r+1-2*θt)/(-r+1))
  (3:ℝ)^(p-1)*(Kx^(p/2)+Kt^(p/2)+Ks^(p/2))

/-- All stochastic increment factors are numerical. -/
def constant (r dw q c C κ W θx θt : ℝ) (T : ℝ≥0) (p M : ℝ) : ℝ :=
  windowConstant r dw C κ θx θt T p M
    (SourceHeatAbsoluteSpaceDifference.whiteCoefficient r dw q c C κ W θx)
    (SourceHeatAbsoluteTimeDifference.whiteCoefficient r q c C θt)

local notation "Kfixed" => constant r dw q c C κ W θx θt

omit [MetricSpace X] [MeasurableSpace X] [SigmaFinite μ] in
include hax hat hC ht in
theorem constant_nonneg (T : ℝ≥0) (p M : ℝ) (hp : 2 ≤ p) (hM : 0 ≤ M) :
    0 ≤ Kfixed T p M := by
  have hLx : 0 ≤ SourceHeatAbsoluteSpaceDifference.whiteCoefficient r dw q c C κ W θx := by
    unfold SourceHeatAbsoluteSpaceDifference.whiteCoefficient
    positivity
  have hLt : 0 ≤ SourceHeatAbsoluteTimeDifference.whiteCoefficient r q c C θt := by
    unfold SourceHeatAbsoluteTimeDifference.whiteCoefficient
    positivity
  have hx : 0 < -r-2*κ*θx/dw+1 := by linarith
  have ht : 0 < -r-2*θt+1 := by linarith
  have hs : 0 < -r+1 := by linarith
  have hC' : 0 ≤ C * 2^(-r) := mul_nonneg hC.le (Real.rpow_nonneg (by norm_num) _)
  have hP : 0 ≤ GivenGridBracket.constant p ^ (2/p) * M ^ (2/p) :=
    mul_nonneg (Real.rpow_nonneg (GivenGridBracket.constant_pos p hp).le _)
      (Real.rpow_nonneg hM _)
  dsimp only [constant, windowConstant]
  positivity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (Lp ℝ 2 μ)))
  (T : ℝ≥0) (U : (ℝ × Ω) × X → ℝ) (hU : Measurable U)
  (p M : ℝ) (hp : 2 ≤ p) (hM : 0 ≤ M)
  (hi : ∀ s ∈ Ioc (0 : ℝ) (T : ℝ), ∀ y, Integrable (fun ω ↦ |U ((s,ω),y)| ^ p) P)
  (hb : ∀ s ∈ Ioc (0 : ℝ) (T : ℝ), ∀ y, (∫ ω, |U ((s,ω),y)| ^ p ∂P) ≤ M)
  (ha : ∀ᵐ s ∂GivenWhiteScalarIntegral.timeMeasure T, ∀ᵐ y ∂μ,
    AEStronglyMeasurable[D.filtration s.toNNReal] (fun ω ↦ U ((s,ω),y)) P)

local notation "V" => WhiteScalarTerms.value basis
local notation "Raw" => fun G ↦ RandomCovarianceEnergy.temporalWeighted G U
local notation "mkTerm" => LocalWeightedTerms.White.term μ D T
local notation "Hp" => GivenGridBracket.constant p ^ (2/p) * M ^ (2/p)

include heat hr hq hc hC hlower hupper sdata hW hw hx hx1 ht ht1 hax hat
  hU hp hM hi hb ha in
/-- The actual white stochastic convolution increment has the original space and time powers. -/
theorem moment_le_fixed :
    0 ≤ Kfixed T p M ∧ ∀ s t : ℝ≥0, 0 < s → s ≤ t → t ≤ T → ∀ x y : X,
      ∀ l e : WhiteScalarTerms.Term μ D,
      l.field = (Raw) (AdditiveHeatConvolution.kernel k t x) →
      e.field = (Raw) (AdditiveHeatConvolution.kernel k s y) →
      t ≤ l.horizon → s ≤ e.horizon →
      Integrable (fun ω ↦ |V l ω - V e ω| ^ p) P ∧
      (∫ ω, |V l ω - V e ω| ^ p ∂P) ≤
        (Kfixed T p M)*(dist x y^(κ*θx*p)+((t:ℝ)-(s:ℝ))^(θt*p)) := by
  let Lx := SourceHeatAbsoluteSpaceDifference.whiteCoefficient r dw q c C κ W θx
  let Lt := SourceHeatAbsoluteTimeDifference.whiteCoefficient r q c C θt
  have hLx : 0 ≤ Lx := by unfold Lx SourceHeatAbsoluteSpaceDifference.whiteCoefficient; positivity
  have hLt : 0 ≤ Lt := by unfold Lt SourceHeatAbsoluteTimeDifference.whiteCoefficient; positivity
  have hxMass := SourceWhiteIncrementEnergy.space_fixed μ k heat r dw q c C
    hq hc hC hlower hupper κ W θx hW hw hx hx1 hax
  have htMass := SourceWhiteIncrementEnergy.time_fixed μ k heat r dw q c C
    hr hq hc hC hlower hupper sdata θt ht ht1 hat
  let ex := -r-2*κ*θx/dw
  let et := -r-2*θt
  let sh := C * 2^(-r)
  have hshort : 2*θt ≤ -r+1 := by linarith
  have hbase : -1 < -r := by linarith
  have hpw : 0 ≤ Hp := mul_nonneg
    (Real.rpow_nonneg (GivenGridBracket.constant_pos p hp).le _) (Real.rpow_nonneg hM _)
  let Kx := Hp * Lx * ((T:ℝ)^(ex+1)/(ex+1))
  let Kt := Hp * Lt * ((T:ℝ)^(et+1)/(et+1))
  let Ks := Hp * sh * ((T:ℝ)^(-r+1-2*θt)/(-r+1))
  have hKx : 0 ≤ Kx := mul_nonneg (mul_nonneg hpw hLx)
    (div_nonneg (Real.rpow_nonneg T.coe_nonneg _) (by dsimp [ex]; linarith))
  have hKt : 0 ≤ Kt := mul_nonneg (mul_nonneg hpw hLt)
    (div_nonneg (Real.rpow_nonneg T.coe_nonneg _) (by dsimp [et]; linarith))
  have hsh : 0 ≤ sh := mul_nonneg hC.le (Real.rpow_nonneg (by norm_num) _)
  have hKs : 0 ≤ Ks := mul_nonneg (mul_nonneg hpw hsh)
    (div_nonneg (Real.rpow_nonneg T.coe_nonneg _) (by linarith))
  have hK : Kfixed T p M = (3:ℝ)^(p-1)*(Kx^(p/2)+Kt^(p/2)+Ks^(p/2)) := rfl
  rw [hK]
  refine ⟨by positivity,?_⟩
  intro s t hs hst htT x y l e hl he hlt hes
  have hsR : (0:ℝ) < (s : ℝ) := by exact_mod_cast hs
  have htR : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast htT
  have hstR : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
  have hsTR : (s : ℝ) ≤ (T : ℝ) := hstR.trans htR
  have hΔ : 0 ≤ (t:ℝ)-(s:ℝ) := sub_nonneg.mpr hstR
  have hΔT : (t:ℝ)-(s:ℝ) ≤ T := by linarith
  let Gx := HeatIncrementWeights.space k t x y
  let Gt := HeatIncrementWeights.time k t s y
  let Gs := HeatIncrementWeights.short k t s y
  have Gxm := HeatIncrementWeights.measurable_space k heat.measurable t x y
  have Gtm := HeatIncrementWeights.measurable_time k heat.measurable t s y
  have Gsm := HeatIncrementWeights.measurable_short k heat.measurable t s y
  have hx' := hxMass T t t.coe_nonneg htR x y
  have ht' := htMass T s t s.coe_nonneg hstR htR y
  have hs' := SourceWhiteIncrementEnergy.short μ k heat r dw q c C hc hC hupper hbase
    T s t hsR hstR htR y
  let A := mkTerm Gx Gxm U hU p M hp hM hi hb ha hx'.1
  let B := mkTerm Gt Gtm U hU p M hp hM hi hb ha ht'.1
  let S := mkTerm Gs Gsm U hU p M hp hM hi hb ha hs'.1
  have hA := LocalWeightedTerms.White.moment_bounds μ D basis T Gx Gxm U hU p M hp hM hi hb ha hx'.1
  have hB := LocalWeightedTerms.White.moment_bounds μ D basis T Gt Gtm U hU p M hp hM hi hb ha ht'.1
  have hS := LocalWeightedTerms.White.moment_bounds μ D basis T Gs Gsm U hU p M hp hM hi hb ha hs'.1
  have hsum := HeatStochasticDecomposition.white μ k U D basis t s x y l e A B S
    hl he rfl rfl rfl hlt hes htT (hst.trans htT) htT
  have h1 : (∫ ω, |V A ω| ^ p ∂P)^(2/p) ≤ Kx*(dist x y^(κ*θx))^2 := by
    refine hA.2.trans ((mul_le_mul_of_nonneg_left hx'.2 hpw).trans ?_)
    have hlag := StochasticIncrementMoments.terminal_mass_le t.coe_nonneg htR hax
    have hh := mul_le_mul_of_nonneg_left hlag
      (mul_nonneg (mul_nonneg hpw hLx) (Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) (2*κ*θx)))
    rw [← Real.rpow_natCast,← Real.rpow_mul (dist_nonneg (x := x) (y := y))]
    norm_num only [Nat.cast_ofNat]
    have he : κ*θx*(2:ℝ) = 2*κ*θx := by ring
    rw [he]
    dsimp only [Kx,ex]
    nlinarith only [hh]
  have h2 : (∫ ω, |V B ω| ^ p ∂P)^(2/p) ≤ Kt*(((t:ℝ)-(s:ℝ))^θt)^2 := by
    refine hB.2.trans ((mul_le_mul_of_nonneg_left ht'.2 hpw).trans ?_)
    have hlag := StochasticIncrementMoments.terminal_mass_le s.coe_nonneg hsTR hat
    have hh := mul_le_mul_of_nonneg_left hlag
      (mul_nonneg (mul_nonneg hpw hLt) (Real.rpow_nonneg hΔ (2*θt)))
    rw [← Real.rpow_natCast,← Real.rpow_mul hΔ]
    norm_num only [Nat.cast_ofNat]
    rw [show θt*(2:ℝ) = 2*θt by ring]
    dsimp only [Kt,et]
    nlinarith only [hh]
  have h3 : (∫ ω, |V S ω| ^ p ∂P)^(2/p) ≤ Ks*(((t:ℝ)-(s:ℝ))^θt)^2 := by
    refine hS.2.trans ((mul_le_mul_of_nonneg_left hs'.2 hpw).trans ?_)
    have hlag := StochasticIncrementMoments.short_mass_le hΔ hΔT ht.le hbase hshort
    have hh := mul_le_mul_of_nonneg_left hlag (mul_nonneg hpw hsh)
    rw [← Real.rpow_natCast,← Real.rpow_mul hΔ]
    norm_num only [Nat.cast_ofNat]
    rw [show θt*(2:ℝ) = 2*θt by ring]
    dsimp only [Ks,sh] at *
    nlinarith only [hh]
  have hm : AEMeasurable (fun ω ↦ V l ω - V e ω) P := ((LocalWeightedTerms.White.measurable_value μ D basis l).sub
    (LocalWeightedTerms.White.measurable_value μ D basis e)).aemeasurable
  have hh := StochasticIncrementMoments.moment_le P p hp hm hsum hA.1 hB.1 hS.1
    (dist x y^(κ*θx)) (((t:ℝ)-(s:ℝ))^θt) Kx Kt Ks
    (Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) _) (Real.rpow_nonneg hΔ _) hKx hKt hKs h1 h2 h3
  simpa only [← Real.rpow_mul (dist_nonneg (x := x) (y := y)),← Real.rpow_mul hΔ] using hh

include heat hr hq hc hC hlower hupper sdata hW hw hx hx1 ht ht1 hax hat
  hU hp hM hi hb ha in
/-- The original existential white stochastic increment bound. -/
theorem moment_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s t : ℝ≥0, 0 < s → s ≤ t → t ≤ T → ∀ x y : X,
      ∀ l e : WhiteScalarTerms.Term μ D,
      l.field = (Raw) (AdditiveHeatConvolution.kernel k t x) →
      e.field = (Raw) (AdditiveHeatConvolution.kernel k s y) →
      t ≤ l.horizon → s ≤ e.horizon →
      Integrable (fun ω ↦ |V l ω - V e ω| ^ p) P ∧
      (∫ ω, |V l ω - V e ω| ^ p ∂P) ≤
        K*(dist x y^(κ*θx*p)+((t:ℝ)-(s:ℝ))^(θt*p)) := by
  have h := moment_le_fixed μ k heat r dw q c C hr hq hc hC hlower hupper sdata
    κ W θx θt hW hw hx hx1 ht ht1 hax hat D basis T U hU p M hp hM hi hb ha
  exact ⟨Kfixed T p M,h.1,h.2⟩

end BCCK.SourceWhiteStochasticIncrement

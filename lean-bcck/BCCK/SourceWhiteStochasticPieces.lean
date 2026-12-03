module
public import BCCK.SourceWhiteIncrementEnergy
public import BCCK.HeatStochasticDecomposition
public import BCCK.LocalWeightedTerms
public import BCCK.StochasticIncrementMoments

public import BCCK.SourceIncrementLagIntegral

/-! # The three literal source stochastic moments before and after time integration -/
@[expose] public section
open MeasureTheory Set
open scoped Topology
open scoped NNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2300000
namespace BCCK.SourceWhiteStochasticPieces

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
  hU hp hM hi hb ha basis in
/-- The actual three scalar integrals have the individual source estimates with literal real lag integrals. -/
theorem moment_bounds :
    ∃ Cx Ct Cs : ℝ, 0 ≤ Cx ∧ 0 ≤ Ct ∧ 0 ≤ Cs ∧
      ∀ s t : ℝ≥0, 0 < s → s ≤ t → t ≤ T → ∀ x y : X,
      ∃ A₁ A₂ A₃ : WhiteScalarTerms.Term μ D,
        A₁.field = (Raw) (HeatIncrementWeights.space k t x y) ∧
        A₂.field = (Raw) (HeatIncrementWeights.time k t s y) ∧
        A₃.field = (Raw) (HeatIncrementWeights.short k t s y) ∧
        A₁.horizon = T ∧ A₂.horizon = T ∧ A₃.horizon = T ∧
        (∫ ω, |V A₁ ω|^p ∂P)^(2/p) ≤ Cx*dist x y^(2*κ*θx) *
          (∫ τ in (0:ℝ)..t, ((t:ℝ)-τ)^(-r-2*κ*θx/dw)) ∧
        (∫ ω, |V A₂ ω|^p ∂P)^(2/p) ≤ Ct*((t:ℝ)-(s:ℝ))^(2*θt) *
          (∫ τ in (0:ℝ)..s, ((s:ℝ)-τ)^(-r-2*θt)) ∧
        (∫ ω, |V A₃ ω|^p ∂P)^(2/p) ≤ Cs *
          (∫ τ in (s:ℝ)..t, ((t:ℝ)-τ)^(-r)) ∧
        (∫ ω, |V A₁ ω|^p ∂P)^(2/p) ≤ (Cx*((T:ℝ)^(-r-2*κ*θx/dw+1)/(-r-2*κ*θx/dw+1))) *
          dist x y^(2*κ*θx) ∧
        (∫ ω, |V A₂ ω|^p ∂P)^(2/p) ≤ (Ct*((T:ℝ)^(-r-2*θt+1)/(-r-2*θt+1))) *
          ((t:ℝ)-(s:ℝ))^(2*θt) := by
  obtain ⟨Lx,hLx,hxMass⟩ := SourceWhiteIncrementEnergy.space μ k heat r dw q c C
    hq hc hC hlower hupper κ W θx hW hw hx hx1 hax
  obtain ⟨Lt,hLt,htMass⟩ := SourceWhiteIncrementEnergy.time μ k heat r dw q c C
    hr hq hc hC hlower hupper sdata θt ht ht1 hat
  let ex := -r-2*κ*θx/dw
  let et := -r-2*θt
  let sh := C * 2^(-r)
  have hbase : -1 < -r := by linarith
  have hpw : 0 ≤ Hp := mul_nonneg
    (Real.rpow_nonneg (GivenGridBracket.constant_pos p hp).le _) (Real.rpow_nonneg hM _)
  have hshort : 2*θt ≤ -r+1 := by linarith
  have hbase : -1 < -r := by linarith
  have hpw : 0 ≤ Hp := mul_nonneg
    (Real.rpow_nonneg (GivenGridBracket.constant_pos p hp).le _) (Real.rpow_nonneg hM _)
  let Kx := Hp * Lx * ((T:ℝ)^(ex+1)/(ex+1))
  let Kt := Hp * Lt * ((T:ℝ)^(et+1)/(et+1))
  let Ks := Hp * sh * ((T:ℝ)^(-r+1-2*θt)/(-r+1))
  have hKx : 0 ≤ Kx := mul_nonneg (mul_nonneg hpw hLx.le)
    (div_nonneg (Real.rpow_nonneg T.coe_nonneg _) (by dsimp [ex]; linarith))
  have hKt : 0 ≤ Kt := mul_nonneg (mul_nonneg hpw hLt.le)
    (div_nonneg (Real.rpow_nonneg T.coe_nonneg _) (by dsimp [et]; linarith))
  have hsh : 0 ≤ sh := mul_nonneg hC.le (Real.rpow_nonneg (by norm_num) _)
  refine ⟨Hp*Lx,Hp*Lt,Hp*sh,mul_nonneg hpw hLx.le,mul_nonneg hpw hLt.le,mul_nonneg hpw hsh,?_⟩
  intro s t hs hst htT x y
  have hsR : (0:ℝ) < (s : ℝ) := by exact_mod_cast hs
  have htR : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast htT
  have hstR : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
  have hsTR : (s : ℝ) ≤ (T : ℝ) := hstR.trans htR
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
  have hA' := hA.2.trans (mul_le_mul_of_nonneg_left hx'.2 hpw)
  have hB' := hB.2.trans (mul_le_mul_of_nonneg_left ht'.2 hpw)
  have hS' := hS.2.trans (mul_le_mul_of_nonneg_left hs'.2 hpw)
  refine ⟨A,B,S,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_⟩
  · rw [SourceIncrementLagIntegral.integral _ _ _ hax,sub_zero]
    exact hA'.trans_eq (by ring)
  · rw [SourceIncrementLagIntegral.integral _ _ _ hat,sub_zero]
    exact hB'.trans_eq (by ring)
  · rw [SourceIncrementLagIntegral.integral _ _ _ hbase]
    exact hS'.trans_eq (by ring)
  · refine hA'.trans ?_
    rw [show Hp * (Lx*dist x y^(2*κ*θx)*((t:ℝ)^(ex+1)/(ex+1))) =
        (Hp*Lx*dist x y^(2*κ*θx))*((t:ℝ)^(ex+1)/(ex+1)) by ring]
    have hh := mul_le_mul_of_nonneg_left (StochasticIncrementMoments.terminal_mass_le t.coe_nonneg htR hax)
      (mul_nonneg (mul_nonneg hpw hLx.le) (Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) (2*κ*θx)))
    exact hh.trans_eq (by ring)
  · refine hB'.trans ?_
    rw [show Hp * (Lt*((t:ℝ)-(s:ℝ))^(2*θt)*((s:ℝ)^(et+1)/(et+1))) =
        (Hp*Lt*((t:ℝ)-(s:ℝ))^(2*θt))*((s:ℝ)^(et+1)/(et+1)) by ring]
    have hh := mul_le_mul_of_nonneg_left (StochasticIncrementMoments.terminal_mass_le s.coe_nonneg hsTR hat)
      (mul_nonneg (mul_nonneg hpw hLt.le) (Real.rpow_nonneg (sub_nonneg.mpr hstR) (2*θt)))
    exact hh.trans_eq (by ring)

end BCCK.SourceWhiteStochasticPieces

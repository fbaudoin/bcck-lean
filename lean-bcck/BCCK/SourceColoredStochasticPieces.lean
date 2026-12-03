module
public import BCCK.SourceColoredIncrementEnergy
public import BCCK.HeatStochasticDecomposition
public import BCCK.LocalWeightedTerms
public import BCCK.StochasticIncrementMoments

public import BCCK.SourceIncrementLagIntegral

/-! # The three literal source stochastic moments before and after time integration -/
@[expose] public section
open MeasureTheory Set
open scoped Topology
open scoped ENNReal NNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
namespace BCCK.SourceColoredStochasticPieces

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (k : ℝ → X → X → ℝ) (heat : SourceHeatKernelProperties.Properties μ k)
  (r dw q c C : ℝ) (hr : 0 ≤ r) (hq : 0 < q) (hc : 0 < c) (hC : 0 < C)
  (hlower : ∀ t > 0, ∀ x z,
    c * t ^ (-r) * Real.exp (-(C * (dist x z ^ dw / t) ^ q)) ≤ k t x z)
  (hupper : ∀ t > 0, ∀ x z,
    k t x z ≤ C * t ^ (-r) * Real.exp (-(c * (dist x z ^ dw / t) ^ q)))
  (sdata : SourceHeatKernelProperties.SemigroupData μ k)
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r)
  (κ W θx θt : ℝ) (hW : 0 < W)
  (hw : HeatSpatialSmoothing.WeakBakryEmery μ k κ dw W)
  (hx : 0 < θx) (hx1 : θx < 1) (ht : 0 < θt) (ht1 : θt < 1)
  (hax : -1 < 2*γ-r-2*κ*θx/dw) (hat : -1 < 2*γ-r-2*θt)

variable {Cov : X → X → ℝ≥0∞} (CovMeas : Measurable (Function.uncurry Cov))
  (hCov : Cov = RieszKernel.kernel γ k)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (AdmissibleJointFields.Hilbert μ CovMeas) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (AdmissibleJointFields.Hilbert μ CovMeas)))
  (T : ℝ≥0) (U : (ℝ × Ω) × X → ℝ) (hU : Measurable U)
  (p M : ℝ) (hp : 2 ≤ p) (hM : 0 ≤ M)
  (hi : ∀ s ∈ Ioc (0 : ℝ) (T : ℝ), ∀ y, Integrable (fun ω ↦ |U ((s,ω),y)| ^ p) P)
  (hb : ∀ s ∈ Ioc (0 : ℝ) (T : ℝ), ∀ y, (∫ ω, |U ((s,ω),y)| ^ p ∂P) ≤ M)
  (ha : ∀ᵐ s ∂GivenScalarIntegral.timeMeasure T, ∀ᵐ y ∂μ,
    AEStronglyMeasurable[D.filtration s.toNNReal] (fun ω ↦ U ((s,ω),y)) P)

local notation "V" => (@ColoredScalarTerms.value X Ω _ _ μ _ Cov CovMeas P _ D ι basis)
local notation "Raw" => fun G ↦ RandomCovarianceEnergy.temporalWeighted G U
local notation "mkTerm" => (@LocalWeightedTerms.Colored.term X Ω _ _ μ _ Cov CovMeas P _ D T)
local notation "Term" => (@ColoredScalarTerms.Term X Ω _ _ μ _ Cov CovMeas P _ D)
local notation "Hp" => GivenGridBracket.constant p ^ (2/p) * M ^ (2/p)

include heat hr hq hc hC hlower hupper sdata hγ h2γr hW hw hx hx1 ht ht1 hax hat
  hU hp hM hi hb ha hCov basis in
/-- The actual three scalar integrals have the individual source estimates with literal real lag integrals. -/
theorem moment_bounds :
    ∃ Cx Ct Cs : ℝ, 0 ≤ Cx ∧ 0 ≤ Ct ∧ 0 ≤ Cs ∧
      ∀ s t : ℝ≥0, 0 < s → s ≤ t → t ≤ T → ∀ x y : X,
      ∃ A₁ A₂ A₃ : Term,
        A₁.field = (Raw) (HeatIncrementWeights.space k t x y) ∧
        A₂.field = (Raw) (HeatIncrementWeights.time k t s y) ∧
        A₃.field = (Raw) (HeatIncrementWeights.short k t s y) ∧
        A₁.horizon = T ∧ A₂.horizon = T ∧ A₃.horizon = T ∧
        (∫ ω, |V A₁ ω|^p ∂P)^(2/p) ≤ Cx*dist x y^(2*κ*θx) *
          (∫ τ in (0:ℝ)..t, ((t:ℝ)-τ)^(2*γ-r-2*κ*θx/dw)) ∧
        (∫ ω, |V A₂ ω|^p ∂P)^(2/p) ≤ Ct*((t:ℝ)-(s:ℝ))^(2*θt) *
          (∫ τ in (0:ℝ)..s, ((s:ℝ)-τ)^(2*γ-r-2*θt)) ∧
        (∫ ω, |V A₃ ω|^p ∂P)^(2/p) ≤ Cs *
          (∫ τ in (s:ℝ)..t, ((t:ℝ)-τ)^(2*γ-r)) ∧
        (∫ ω, |V A₁ ω|^p ∂P)^(2/p) ≤ (Cx*((T:ℝ)^(2*γ-r-2*κ*θx/dw+1)/(2*γ-r-2*κ*θx/dw+1))) *
          dist x y^(2*κ*θx) ∧
        (∫ ω, |V A₂ ω|^p ∂P)^(2/p) ≤ (Ct*((T:ℝ)^(2*γ-r-2*θt+1)/(2*γ-r-2*θt+1))) *
          ((t:ℝ)-(s:ℝ))^(2*θt) := by
  obtain ⟨Lx,hLx,hxMass⟩ := SourceColoredIncrementEnergy.space μ k heat r dw q c C
    hq hc hC hlower hupper γ hγ h2γr κ W θx hW hw hx hx1 hax
  obtain ⟨Lt,hLt,htMass⟩ := SourceColoredIncrementEnergy.time μ k heat r dw q c C
    hr hq hc hC hlower hupper γ hγ h2γr sdata θt ht ht1 hat
  let ex := 2*γ-r-2*κ*θx/dw
  let et := 2*γ-r-2*θt
  let sh := (C * Real.Gamma (r-2*γ) / Real.Gamma r)*2^(2*γ-r)
  have hbase : -1 < 2*γ-r := by linarith
  have hpw : 0 ≤ Hp := mul_nonneg
    (Real.rpow_nonneg (GivenGridBracket.constant_pos p hp).le _) (Real.rpow_nonneg hM _)
  have hshort : 2*θt ≤ 2*γ-r+1 := by linarith
  have hbase : -1 < 2*γ-r := by linarith
  have hpw : 0 ≤ Hp := mul_nonneg
    (Real.rpow_nonneg (GivenGridBracket.constant_pos p hp).le _) (Real.rpow_nonneg hM _)
  let Kx := Hp * Lx * ((T:ℝ)^(ex+1)/(ex+1))
  let Kt := Hp * Lt * ((T:ℝ)^(et+1)/(et+1))
  let Ks := Hp * sh * ((T:ℝ)^(2*γ-r+1-2*θt)/(2*γ-r+1))
  have hKx : 0 ≤ Kx := mul_nonneg (mul_nonneg hpw hLx.le)
    (div_nonneg (Real.rpow_nonneg T.coe_nonneg _) (by dsimp [ex]; linarith))
  have hKt : 0 ≤ Kt := mul_nonneg (mul_nonneg hpw hLt.le)
    (div_nonneg (Real.rpow_nonneg T.coe_nonneg _) (by dsimp [et]; linarith))
  have hsh : 0 ≤ sh := mul_nonneg (div_nonneg
    (mul_nonneg hC.le (Real.Gamma_pos_of_pos (sub_pos.mpr h2γr)).le)
    (Real.Gamma_pos_of_pos ((mul_pos two_pos hγ).trans h2γr)).le)
    (Real.rpow_nonneg (by norm_num) _)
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
  have hs' := SourceColoredIncrementEnergy.short μ k heat r dw q c C hc hC hupper γ hγ h2γr hbase
    T s t hsR hstR htR y
  have hxFin : AdmissibleJointFields.energy (GivenScalarIntegral.timeMeasure T) μ (K := Cov) Gx < ∞ := by
    rw [hCov]
    exact hx'.1
  have htFin : AdmissibleJointFields.energy (GivenScalarIntegral.timeMeasure T) μ (K := Cov) Gt < ∞ := by
    rw [hCov]
    exact ht'.1
  have hsFin : AdmissibleJointFields.energy (GivenScalarIntegral.timeMeasure T) μ (K := Cov) Gs < ∞ := by
    rw [hCov]
    exact hs'.1
  let A : Term := by
    set_option backward.isDefEq.respectTransparency true in
      with_reducible exact mkTerm Gx Gxm U hU p M hp hM hi hb ha hxFin
  let B : Term := by
    set_option backward.isDefEq.respectTransparency true in
      with_reducible exact mkTerm Gt Gtm U hU p M hp hM hi hb ha htFin
  let S : Term := by
    set_option backward.isDefEq.respectTransparency true in
      with_reducible exact mkTerm Gs Gsm U hU p M hp hM hi hb ha hsFin
  set_option backward.isDefEq.respectTransparency true in
    with_reducible have hA := @LocalWeightedTerms.Colored.moment_bounds X Ω _ _ μ _ Cov CovMeas P _ D ι basis T Gx Gxm U hU p M hp hM hi hb ha hxFin
  set_option backward.isDefEq.respectTransparency true in
    with_reducible have hB := @LocalWeightedTerms.Colored.moment_bounds X Ω _ _ μ _ Cov CovMeas P _ D ι basis T Gt Gtm U hU p M hp hM hi hb ha htFin
  set_option backward.isDefEq.respectTransparency true in
    with_reducible have hS := @LocalWeightedTerms.Colored.moment_bounds X Ω _ _ μ _ Cov CovMeas P _ D ι basis T Gs Gsm U hU p M hp hM hi hb ha hsFin
  have hxBd : (AdmissibleJointFields.energy (GivenScalarIntegral.timeMeasure T) μ (K := Cov) Gx).toReal ≤
      Lx*dist x y^(2*κ*θx)*((t:ℝ)^(ex+1)/(ex+1)) := by
    rw [hCov]
    exact hx'.2
  have htBd : (AdmissibleJointFields.energy (GivenScalarIntegral.timeMeasure T) μ (K := Cov) Gt).toReal ≤
      Lt*((t:ℝ)-(s:ℝ))^(2*θt)*((s:ℝ)^(et+1)/(et+1)) := by
    rw [hCov]
    exact ht'.2
  have hsBd : (AdmissibleJointFields.energy (GivenScalarIntegral.timeMeasure T) μ (K := Cov) Gs).toReal ≤
      sh*(((t:ℝ)-(s:ℝ))^(2*γ-r+1)/(2*γ-r+1)) := by
    rw [hCov]
    exact hs'.2
  have hA' := hA.2.trans (mul_le_mul_of_nonneg_left hxBd hpw)
  have hB' := hB.2.trans (mul_le_mul_of_nonneg_left htBd hpw)
  have hS' := hS.2.trans (mul_le_mul_of_nonneg_left hsBd hpw)
  refine ⟨A,B,S,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_⟩
  · rw [SourceIncrementLagIntegral.integral _ _ _ hax,sub_zero]
    exact hA'.trans_eq (by dsimp only [ex]; ring)
  · rw [SourceIncrementLagIntegral.integral _ _ _ hat,sub_zero]
    exact hB'.trans_eq (by dsimp only [et]; ring)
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

end BCCK.SourceColoredStochasticPieces

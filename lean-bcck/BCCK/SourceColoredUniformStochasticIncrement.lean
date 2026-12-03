module
public import BCCK.SourceColoredIncrementEnergy
public import BCCK.HeatStochasticDecomposition
public import BCCK.LocalWeightedTerms
public import BCCK.StochasticIncrementMoments

/-! # Uniform constants for original colored stochastic heat increments -/
@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace BCCK.SourceColoredUniformStochasticIncrement

/-- The Riesz stochastic increment factor depends only on the scalar data. -/
def coefficient (γ r dw q c C κ W θx θt : ℝ) (T : ℝ≥0) (p M : ℝ) : ℝ :=
  let H := GivenGridBracket.constant p^(2/p)*M^(2/p)
  let ex := 2*γ-r-2*κ*θx/dw
  let et := 2*γ-r-2*θt
  let sh := (C*Real.Gamma (r-2*γ)/Real.Gamma r)*2^(2*γ-r)
  let Lx := SourceHeatAbsoluteSpaceDifference.coefficient γ r dw q c C κ W θx
  let Lt := SourceHeatAbsoluteTimeDifference.coefficient γ r q c C θt
  let Kx := H*Lx*((T:ℝ)^(ex+1)/(ex+1))
  let Kt := H*Lt*((T:ℝ)^(et+1)/(et+1))
  let Ks := H*sh*((T:ℝ)^(2*γ-r+1-2*θt)/(2*γ-r+1))
  (3:ℝ)^(p-1)*(Kx^(p/2)+Kt^(p/2)+Ks^(p/2))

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

variable (T : ℝ≥0) (p M : ℝ) (hp : 2 ≤ p) (hM : 0 ≤ M)

local notation "Hp" => GivenGridBracket.constant p ^ (2/p) * M ^ (2/p)

include heat hr hq hc hC hlower hupper sdata hγ h2γr hW hw hx hx1 ht ht1 hax hat
  hp hM in
/-- The full Riesz bound uses one constant for all original noise spaces and adapted coefficient fields with the stated moment cap. -/
theorem moment_le :
    0 ≤ coefficient γ r dw q c C κ W θx θt T p M ∧
      ∀ {Cov : X → X → ℝ≥0∞} (CovMeas : Measurable (Function.uncurry Cov)),
      Cov = RieszKernel.kernel γ k →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete],
      ∀ (D : IsonormalData.Data (AdmissibleJointFields.Hilbert μ CovMeas) Ω P)
        {ι : Type*} (basis : HilbertBasis ι ℝ
          (TemporalNoise.Space (AdmissibleJointFields.Hilbert μ CovMeas))),
      ∀ (U : (ℝ × Ω) × X → ℝ), Measurable U →
      (∀ s ∈ Ioc (0 : ℝ) (T : ℝ), ∀ y, Integrable (fun ω ↦ |U ((s,ω),y)| ^ p) P) →
      (∀ s ∈ Ioc (0 : ℝ) (T : ℝ), ∀ y, (∫ ω, |U ((s,ω),y)| ^ p ∂P) ≤ M) →
      (∀ᵐ s ∂GivenScalarIntegral.timeMeasure T, ∀ᵐ y ∂μ,
        AEStronglyMeasurable[D.filtration s.toNNReal] (fun ω ↦ U ((s,ω),y)) P) →
      ∀ s t : ℝ≥0, 0 < s → s ≤ t → t ≤ T → ∀ x y : X,
      ∀ l e : (ColoredScalarTerms.Term μ (K := Cov) CovMeas D),
      l.field = RandomCovarianceEnergy.temporalWeighted (AdditiveHeatConvolution.kernel k t x) U →
      e.field = RandomCovarianceEnergy.temporalWeighted (AdditiveHeatConvolution.kernel k s y) U →
      t ≤ l.horizon → s ≤ e.horizon →
      Integrable (fun ω ↦ |ColoredScalarTerms.value basis l ω - ColoredScalarTerms.value basis e ω| ^ p) P ∧
      (∫ ω, |ColoredScalarTerms.value basis l ω - ColoredScalarTerms.value basis e ω| ^ p ∂P) ≤
        coefficient γ r dw q c C κ W θx θt T p M *
          (dist x y^(κ*θx*p)+((t:ℝ)-(s:ℝ))^(θt*p)) := by
  let Lx := SourceHeatAbsoluteSpaceDifference.coefficient γ r dw q c C κ W θx
  let Lt := SourceHeatAbsoluteTimeDifference.coefficient γ r q c C θt
  have hLx : 0 ≤ Lx := by unfold Lx SourceHeatAbsoluteSpaceDifference.coefficient; positivity
  have hLt : 0 ≤ Lt := by unfold Lt SourceHeatAbsoluteTimeDifference.coefficient; positivity
  have hxMass := SourceColoredIncrementEnergy.space_fixed μ k heat r dw q c C
    hq hc hC hlower hupper γ hγ h2γr κ W θx hW hw hx hx1 hax
  have htMass := SourceColoredIncrementEnergy.time_fixed μ k heat r dw q c C
    hr hq hc hC hlower hupper γ hγ h2γr sdata θt ht ht1 hat
  let ex := 2*γ-r-2*κ*θx/dw
  let et := 2*γ-r-2*θt
  let sh := (C * Real.Gamma (r-2*γ) / Real.Gamma r)*2^(2*γ-r)
  have hshort : 2*θt ≤ 2*γ-r+1 := by linarith
  have hbase : -1 < 2*γ-r := by linarith
  have hpw : 0 ≤ Hp := mul_nonneg
    (Real.rpow_nonneg (GivenGridBracket.constant_pos p hp).le _) (Real.rpow_nonneg hM _)
  let Kx := Hp * Lx * ((T:ℝ)^(ex+1)/(ex+1))
  let Kt := Hp * Lt * ((T:ℝ)^(et+1)/(et+1))
  let Ks := Hp * sh * ((T:ℝ)^(2*γ-r+1-2*θt)/(2*γ-r+1))
  have hKx : 0 ≤ Kx := mul_nonneg (mul_nonneg hpw hLx)
    (div_nonneg (Real.rpow_nonneg T.coe_nonneg _) (by dsimp [ex]; linarith))
  have hKt : 0 ≤ Kt := mul_nonneg (mul_nonneg hpw hLt)
    (div_nonneg (Real.rpow_nonneg T.coe_nonneg _) (by dsimp [et]; linarith))
  have hsh : 0 ≤ sh := mul_nonneg (div_nonneg
    (mul_nonneg hC.le (Real.Gamma_pos_of_pos (sub_pos.mpr h2γr)).le)
    (Real.Gamma_pos_of_pos ((mul_pos two_pos hγ).trans h2γr)).le)
    (Real.rpow_nonneg (by norm_num) _)
  have hKs : 0 ≤ Ks := mul_nonneg (mul_nonneg hpw hsh)
    (div_nonneg (Real.rpow_nonneg T.coe_nonneg _) (by linarith))
  have hK : coefficient γ r dw q c C κ W θx θt T p M =
      (3:ℝ)^(p-1)*(Kx^(p/2)+Kt^(p/2)+Ks^(p/2)) := rfl
  rw [hK]
  refine ⟨by positivity,?_⟩
  intro Cov CovMeas hCov Ω mΩ P hComplete D ι basis U hU hi hb ha s t hs hst htT x y l e hl he hlt hes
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
  let A : ColoredScalarTerms.Term μ (K := Cov) CovMeas D := by
    set_option backward.isDefEq.respectTransparency true in
      with_reducible exact @LocalWeightedTerms.Colored.term X Ω _ _ μ _ Cov CovMeas P _ D T Gx Gxm U hU p M hp hM hi hb ha hxFin
  let B : ColoredScalarTerms.Term μ (K := Cov) CovMeas D := by
    set_option backward.isDefEq.respectTransparency true in
      with_reducible exact @LocalWeightedTerms.Colored.term X Ω _ _ μ _ Cov CovMeas P _ D T Gt Gtm U hU p M hp hM hi hb ha htFin
  let S : ColoredScalarTerms.Term μ (K := Cov) CovMeas D := by
    set_option backward.isDefEq.respectTransparency true in
      with_reducible exact @LocalWeightedTerms.Colored.term X Ω _ _ μ _ Cov CovMeas P _ D T Gs Gsm U hU p M hp hM hi hb ha hsFin
  set_option backward.isDefEq.respectTransparency true in
    with_reducible have hA := @LocalWeightedTerms.Colored.moment_bounds X Ω _ _ μ _ Cov CovMeas P _ D ι basis T Gx Gxm U hU p M hp hM hi hb ha hxFin
  set_option backward.isDefEq.respectTransparency true in
    with_reducible have hB := @LocalWeightedTerms.Colored.moment_bounds X Ω _ _ μ _ Cov CovMeas P _ D ι basis T Gt Gtm U hU p M hp hM hi hb ha htFin
  set_option backward.isDefEq.respectTransparency true in
    with_reducible have hS := @LocalWeightedTerms.Colored.moment_bounds X Ω _ _ μ _ Cov CovMeas P _ D ι basis T Gs Gsm U hU p M hp hM hi hb ha hsFin
  have hAl : t ≤ A.horizon := by change t ≤ T; exact htT
  have hBl : s ≤ B.horizon := by change s ≤ T; exact hst.trans htT
  have hSl : t ≤ S.horizon := by change t ≤ T; exact htT
  have hAfield : A.field = RandomCovarianceEnergy.temporalWeighted Gx U := rfl
  have hBfield : B.field = RandomCovarianceEnergy.temporalWeighted Gt U := rfl
  have hSfield : S.field = RandomCovarianceEnergy.temporalWeighted Gs U := rfl
  set_option backward.isDefEq.respectTransparency true in
    with_reducible have hsum := (HeatStochasticDecomposition.colored μ k U CovMeas D basis
      t s x y l e A B S hl he hAfield hBfield hSfield hlt hes hAl hBl hSl)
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
  have h1 : (∫ ω, |ColoredScalarTerms.value basis A ω| ^ p ∂P)^(2/p) ≤ Kx*(dist x y^(κ*θx))^2 := by
    refine hA.2.trans ((mul_le_mul_of_nonneg_left hxBd hpw).trans ?_)
    have hlag := StochasticIncrementMoments.terminal_mass_le t.coe_nonneg htR hax
    have hh := mul_le_mul_of_nonneg_left hlag
      (mul_nonneg (mul_nonneg hpw hLx) (Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) (2*κ*θx)))
    rw [← Real.rpow_natCast,← Real.rpow_mul (dist_nonneg (x := x) (y := y))]
    norm_num only [Nat.cast_ofNat]
    have he : κ*θx*(2:ℝ) = 2*κ*θx := by ring
    rw [he]
    dsimp only [Kx,ex]
    nlinarith only [hh]
  have h2 : (∫ ω, |ColoredScalarTerms.value basis B ω| ^ p ∂P)^(2/p) ≤ Kt*(((t:ℝ)-(s:ℝ))^θt)^2 := by
    refine hB.2.trans ((mul_le_mul_of_nonneg_left htBd hpw).trans ?_)
    have hlag := StochasticIncrementMoments.terminal_mass_le s.coe_nonneg hsTR hat
    have hh := mul_le_mul_of_nonneg_left hlag
      (mul_nonneg (mul_nonneg hpw hLt) (Real.rpow_nonneg hΔ (2*θt)))
    rw [← Real.rpow_natCast,← Real.rpow_mul hΔ]
    norm_num only [Nat.cast_ofNat]
    rw [show θt*(2:ℝ) = 2*θt by ring]
    dsimp only [Kt,et]
    nlinarith only [hh]
  have h3 : (∫ ω, |ColoredScalarTerms.value basis S ω| ^ p ∂P)^(2/p) ≤ Ks*(((t:ℝ)-(s:ℝ))^θt)^2 := by
    refine hS.2.trans ((mul_le_mul_of_nonneg_left hsBd hpw).trans ?_)
    have hlag := StochasticIncrementMoments.short_mass_le hΔ hΔT ht.le hbase hshort
    have hh := mul_le_mul_of_nonneg_left hlag (mul_nonneg hpw hsh)
    rw [← Real.rpow_natCast,← Real.rpow_mul hΔ]
    norm_num only [Nat.cast_ofNat]
    rw [show θt*(2:ℝ) = 2*θt by ring]
    dsimp only [Ks,sh] at *
    nlinarith only [hh]
  have hm : AEMeasurable (fun ω ↦ ColoredScalarTerms.value basis l ω - ColoredScalarTerms.value basis e ω) P := ((LocalWeightedTerms.Colored.measurable_value μ (K := Cov) CovMeas D basis l).sub
    (LocalWeightedTerms.Colored.measurable_value μ (K := Cov) CovMeas D basis e)).aemeasurable
  have hh := StochasticIncrementMoments.moment_le P p hp hm hsum hA.1 hB.1 hS.1
    (dist x y^(κ*θx)) (((t:ℝ)-(s:ℝ))^θt) Kx Kt Ks
    (Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) _) (Real.rpow_nonneg hΔ _) hKx hKt hKs h1 h2 h3
  simpa only [← Real.rpow_mul (dist_nonneg (x := x) (y := y)),← Real.rpow_mul hΔ] using hh

end BCCK.SourceColoredUniformStochasticIncrement

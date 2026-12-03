module

public import BCCK.GaussianPrimitiveEnergyBound
public import BCCK.EuclideanGaussianClosedForm
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # The Gaussian form bounds the square norm of an almost-everywhere derivative -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.GaussianPrimitiveEnergyBound

open NestedIntervalReflectedLaw NestedIntervalReflectedDensity EuclideanGaussianClosedForm
open EuclideanGaussianSemigroup EuclideanGaussianSource
local notation "ν" => (volume : Measure Line)
local notation "γ" => stdGaussian Line
local notation "s" => semigroup 1
local notation "j" => inclusion 1
local notation "p" => sourceKernel 1
local notation "E" => energy 1
local notation "ρ" => (((1:ℕ):ℝ)/2)
local notation "C" => upperConstant 1
local notation "hc" => continuousOn_sourceKernel 1
local notation "hn" => (properties 1).nonneg
local notation "hm" => (properties 1).mass
local notation "hs" => (fun t (_ : 0 < t) x y ↦ (properties 1).symmetric t x y)
local notation "hu" => uniform_upper 1

private theorem integrable_increment_sq {F : Line → ℝ} (hmF : Measurable F)
    (hF : MemLp F 2 ν) (a : ℝ) :
    Integrable (fun q : Line × Line ↦ (F (q.1 + a • q.2) - F q.1)^2) ((ν).prod γ) := by
  let A (q : Line × Line) := (F q.1)^2
  let B (q : Line × Line) := (F (q.1+a • q.2))^2
  have hFA : Integrable A ((ν).prod γ) := hF.integrable_sq.comp_fst γ
  have hBm : Measurable B := (hmF.comp (by fun_prop)).pow_const 2
  have hFB : Integrable B ((ν).prod γ) := by
    apply (integrable_prod_iff' hBm.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall (fun z ↦ (hF.comp_measurePreserving
      (measurePreserving_add_right ν (a • z))).integrable_sq), ?_⟩
    have he (z : Line) : (∫ x, ‖B (x,z)‖) = ∫ x, (F x)^2 := by
      have hnorm (x : Line) : ‖B (x,z)‖ = B (x,z) := Real.norm_of_nonneg (sq_nonneg _)
      simp_rw [hnorm]
      exact integral_add_right_eq_self (fun x ↦ (F x)^2) (a • z)
    simp_rw [he]
    exact integrable_const _
  apply ((hFA.const_mul 2).add (hFB.const_mul 2)).mono'
  · exact ((hmF.comp (by fun_prop)).sub (hmF.comp measurable_fst)).pow_const 2 |>.aestronglyMeasurable
  · exact Eventually.of_forall fun q ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      change (F (q.1 + a • q.2) - F q.1)^2 ≤ 2*(F q.1)^2 + 2*(F (q.1+a • q.2))^2
      nlinarith [sq_nonneg (F q.1 + F (q.1+a • q.2))]

/-- Fatou on the literal Gaussian difference quotient gives the exact lower
bound on the form energy for a representative with the specified derivative. -/
theorem derivative_energy_le (u : SpaceOfForm 1) {f g : ℝ → ℝ}
    (hrep : (j u : Line → ℝ) =ᵐ[ν] f ∘ coord)
    (hf : Measurable f) (hg : MemLp g 2 volume)
    (hd : ∀ᵐ r ∂(volume : Measure ℝ), HasDerivAt f (g r) r) :
    (∫ r, (g r)^2) ≤ E u u := by
  let τ (n : ℕ) := ((n:ℝ)+1)⁻¹
  let a (n : ℕ) := Real.sqrt (2*τ n)
  let F : Line → ℝ := f ∘ coord
  let W (n : ℕ) (q : Line × Line) := ((F (q.1 + a n • q.2) - F q.1) / a n)^2
  let T (q : Line × Line) := (g (coord q.1) * coord q.2)^2
  have hτ (n : ℕ) : 0 < τ n := by dsimp only [τ]; positivity
  have ha (n : ℕ) : 0 < a n := by dsimp only [a]; exact Real.sqrt_pos.2 (by positivity)
  have hasq (n : ℕ) : (a n)^2 = 2*τ n := Real.sq_sqrt (by positivity)
  have hτlim : Tendsto τ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa only [τ, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)), Eventually.of_forall hτ⟩
  have halim : Tendsto a atTop (𝓝[≠] 0) := by
    have hz : Tendsto τ atTop (𝓝 0) := hτlim.mono_right nhdsWithin_le_nhds
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall (fun n ↦ (ha n).ne'),⟩
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp (hz.const_mul 2)
    change Tendsto (fun n : ℕ ↦ Real.sqrt (2*τ n)) atTop (𝓝 (Real.sqrt (2*(0:ℝ)))) at h
    simpa only [mul_zero, Real.sqrt_zero] using h
  have hFm : Measurable F := hf.comp coord.continuous.measurable
  have hmLp : MemLp F 2 ν := MemLp.ae_eq hrep (Lp.memLp (j u))
  have hWm (n : ℕ) : Measurable (W n) :=
    (((hFm.comp (by fun_prop)).sub (hFm.comp measurable_fst)).div_const _).pow_const 2
  have hWI (n : ℕ) : Integrable (W n) ((ν).prod γ) := by
    simp only [W, div_pow]
    exact (integrable_increment_sq hFm hmLp (a n)).div_const _
  have hE (n : ℕ) : (∫ q, W n q ∂(ν).prod γ) = SemigroupEnergyEstimates.finiteEnergy (s).operator (τ n) (j u) := by
    let D (q : Line × Line) := ((j u q.1 - j u (q.1 + a n • q.2)) / a n)^2
    have hDm : Measurable D := by
      have hm₀ := (Lp.stronglyMeasurable (j u)).measurable
      exact (((hm₀.comp measurable_fst).sub (hm₀.comp (by fun_prop))).div_const _).pow_const 2
    have he : W n =ᵐ[(ν).prod γ] D := by
      change ∀ᵐ q ∂(ν).prod γ, W n q = D q
      have measEqPoint := measurableSet_eq_fun (hWm n) hDm
      rw [Measure.ae_prod_iff_ae_ae measEqPoint, Measure.ae_ae_comm measEqPoint]
      apply Eventually.of_forall
      intro z
      filter_upwards [hrep, (measurePreserving_add_right ν (a n • z)).quasiMeasurePreserving.ae_eq_comp hrep]
        with x hx hx'
      change ((F (x+a n • z)-F x)/a n)^2 = ((j u x-j u (x+a n • z))/a n)^2
      rw [show j u x = F x from hx, show j u (x+a n • z) = F (x+a n • z) from hx']
      ring
    rw [integral_congr_ae he, integral_prod D ((hWI n).congr he)]
    simp_rw [D, div_pow, integral_div]
    rw [hasq n]
    have h := EuclideanGaussianDifferenceEnergy.finite_energy 1 (τ n).toNNReal
      (Real.toNNReal_pos.mpr (hτ n)) (j u)
    rw [Real.coe_toNNReal _ (hτ n).le] at h
    exact h.symm
  have hD := axisIso.symm.measurePreserving.quasiMeasurePreserving.ae hd
  have hDP : ∀ᵐ q ∂(ν).prod γ, HasDerivAt f (g (coord q.1)) (coord q.1) :=
    Measure.quasiMeasurePreserving_fst.ae hD
  have hpoint : ∀ᵐ q ∂(ν).prod γ,
      Tendsto (fun n ↦ ENNReal.ofReal (W n q)) atTop (𝓝 (ENNReal.ofReal (T q))) := by
    filter_upwards [hDP] with q hq
    have hx : HasDerivAt f (g (coord q.1)) (coord q.1) := hq
    have hr : HasDerivAt (fun r : ℝ ↦ coord q.1 + r*coord q.2) (coord q.2) 0 := by
      simpa using (((hasDerivAt_id (0:ℝ)).mul_const (coord q.2)).const_add (coord q.1))
    have hcomp := (show HasDerivAt f (g (coord q.1)) (coord q.1+0*coord q.2) by simpa using hx).comp 0 hr
    have hh := hcomp.tendsto_slope_zero.comp halim
    change Tendsto (fun n ↦ (a n)⁻¹ • (f (coord q.1 + (0+a n)*coord q.2) -
      f (coord q.1 + 0*coord q.2))) atTop (𝓝 (g (coord q.1)*coord q.2)) at hh
    have hq' : Tendsto (fun n ↦ (F (q.1+a n • q.2)-F q.1)/a n) atTop
        (𝓝 (g (coord q.1)*coord q.2)) := by
      simpa only [F, Function.comp_apply, zero_add, zero_mul, add_zero, smul_eq_mul,
        div_eq_inv_mul, map_add, map_smul] using hh
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hq'.pow 2)
  have hTheo : Tendsto (fun n ↦ SemigroupEnergyEstimates.finiteEnergy (s).operator (τ n) (j u))
      atTop (𝓝 (E u u)) :=
    (OriginalHeatEnergy.tendsto_finiteEnergy ν p hc hn hm hs ρ C hu s u).comp hτlim
  have hLI (n : ℕ) : (∫⁻ q, ENNReal.ofReal (W n q) ∂(ν).prod γ) =
      ENNReal.ofReal (SemigroupEnergyEstimates.finiteEnergy (s).operator (τ n) (j u)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hWI n) (Eventually.of_forall fun _ ↦ sq_nonneg _), hE]
  have hFatou := lintegral_liminf_le (u := (atTop : Filter ℕ)) (μ := (ν).prod γ) (fun n ↦ (hWm n).ennreal_ofReal)
  rw [lintegral_congr_ae (hpoint.mono fun q hq ↦ hq.liminf_eq)] at hFatou
  simp_rw [hLI] at hFatou
  have hlimOfReal : Tendsto
      (fun n ↦ ENNReal.ofReal (SemigroupEnergyEstimates.finiteEnergy (s).operator (τ n) (j u)))
      atTop (𝓝 (ENNReal.ofReal (E u u))) := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hTheo
  rw [hlimOfReal.liminf_eq] at hFatou
  have hI₁ : Integrable (fun x : Line ↦ (g (coord x))^2) ν :=
    (hg.comp_measurePreserving axisIso.symm.measurePreserving).integrable_sq
  have hI₂ : Integrable (fun z : Line ↦ (coord z)^2) γ :=
    (IsGaussian.memLp_dual γ coord 2 (by norm_num)).integrable_sq
  have hTI : Integrable T ((ν).prod γ) := by
    simp only [T, mul_pow]
    exact hI₁.mul_prod hI₂
  rw [← ofReal_integral_eq_lintegral_ofReal hTI (Eventually.of_forall fun _ ↦ sq_nonneg _)] at hFatou
  have hval : (∫ q, T q ∂(ν).prod γ) = ∫ r, (g r)^2 := by
    simp only [T, mul_pow]
    rw [integral_prod_mul (fun x : Line ↦ (g (coord x))^2) (fun z : Line ↦ (coord z)^2),
      integral_gaussian_coord_sq, mul_one]
    exact axisIso.symm.measurePreserving.integral_comp axisIso.symm.toMeasurableEquiv.measurableEmbedding
      (fun r : ℝ ↦ (g r)^2)
  rw [hval] at hFatou
  have hEn : 0 ≤ E u u := ge_of_tendsto hTheo (Eventually.of_forall fun n ↦ by
    rw [← hE n]
    exact integral_nonneg (fun _ ↦ sq_nonneg _))
  exact (ENNReal.ofReal_le_ofReal_iff hEn).mp hFatou

end BCCK.GaussianPrimitiveEnergyBound

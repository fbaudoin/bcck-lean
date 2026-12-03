module

public import BCCK.UnboundedSpectralHeat
public import PAM.L2Pairing
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.LinearAlgebra.LinearPMap

/-! # Actual inverse spectral multiplication and its singular domain

The nonnegative spectral parameter has no uniform upper or lower positive bound.
Positive-order inverse energy is an extended integral: its weight is infinite
at zero frequency. Thus finite energy cannot silently discard a nonzero zero
component by using the real convention for a negative power of zero.
This is the actual multiplication model, not a spectral theorem for the source
Dirichlet generator.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal InnerProductSpace

noncomputable section

namespace BCCK.SpectralInverseMultiplication

variable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)

/-- The real inverse multiplier representative, used only with its proved singular domain. -/
def inverseValue (γ : ℝ) (spectrum : Y → ℝ) (f : Y → ℝ) (y : Y) : ℝ :=
  spectrum y ^ (-γ) * f y

/-- Genuine positive-order inverse energy, retaining infinite zero-frequency weight. -/
def energy (γ : ℝ) (spectrum : Y → ℝ) (f : Lp ℝ 2 ν) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (spectrum y) ^ (-2 * γ) * ENNReal.ofReal ((f y) ^ 2) ∂ν

/-- The inverse multiplier is strongly measurable for an actual L² representative. -/
theorem inverseValue_aestronglyMeasurable (γ : ℝ) (spectrum : Y → ℝ)
    (hm : Measurable spectrum) (f : Lp ℝ 2 ν) :
    AEStronglyMeasurable (inverseValue γ spectrum f) ν :=
  (hm.pow_const (-γ)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)

/-- The actual energy integrand is measurable, including its infinite values. -/
theorem measurable_energyIntegrand (γ : ℝ) (spectrum : Y → ℝ)
    (hm : Measurable spectrum) (f : Lp ℝ 2 ν) :
    Measurable (fun y ↦ ENNReal.ofReal (spectrum y) ^ (-2 * γ) *
      ENNReal.ofReal ((f y) ^ 2)) :=
  (hm.ennreal_ofReal.pow_const _).mul
    ((Lp.stronglyMeasurable f).measurable.pow_const 2).ennreal_ofReal

/-- Zero projection vanishes exactly when the original representative vanishes on zero frequency. -/
theorem zeroPart_eq_zero_iff (spectrum : Y → ℝ) (hm : Measurable spectrum) (f : Lp ℝ 2 ν) :
    UnboundedSpectralHeat.zeroPart ν spectrum hm f = 0 ↔
      ∀ᵐ y ∂ν, spectrum y = 0 → f y = 0 := by
  constructor
  · intro h
    have hz := (Lp.eq_zero_iff_ae_eq_zero).mp h
    filter_upwards [UnboundedSpectralHeat.coeFn_zeroPart ν spectrum hm f, hz] with y hp hy
    intro hs
    have he := hp.symm.trans hy
    simpa [hs] using he
  · intro h
    apply Lp.ext
    filter_upwards [UnboundedSpectralHeat.coeFn_zeroPart ν spectrum hm f, h,
      Lp.coeFn_zero ℝ 2 ν] with y hp hy hz
    rw [hp, hz]
    by_cases hs : spectrum y = 0
    · simp [hs, hy hs]
    · simp [hs]

/-- Finite extended energy forces the original zero-frequency component to vanish. -/
theorem zero_ae_of_energy_lt_top (γ : ℝ) (hγ : 0 < γ) (spectrum : Y → ℝ)
    (hm : Measurable spectrum) (f : Lp ℝ 2 ν) (hf : energy ν γ spectrum f < ∞) :
    ∀ᵐ y ∂ν, spectrum y = 0 → f y = 0 := by
  have he := ae_lt_top (measurable_energyIntegrand ν γ spectrum hm f) hf.ne
  filter_upwards [he] with y hy
  intro hz
  by_contra hn
  have hp : 0 < ENNReal.ofReal ((f y) ^ 2) := ENNReal.ofReal_pos.mpr (sq_pos_iff.mpr hn)
  have hneg : -2 * γ < 0 := by linarith
  have hbad : (∞ : ℝ≥0∞) < ∞ := by
    simpa only [hz, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg hneg,
      ENNReal.top_mul hp.ne'] using hy
  exact (lt_irrefl _ hbad)

omit [MeasurableSpace Y] in
/-- The extended energy density agrees with the inverse square only after removing zero mass. -/
theorem energyIntegrand_eq (γ : ℝ) (spectrum : Y → ℝ) (hn : ∀ y, 0 ≤ spectrum y)
    (f : Y → ℝ) (y : Y) (hz : spectrum y = 0 → f y = 0) :
    ENNReal.ofReal (spectrum y) ^ (-2 * γ) * ENNReal.ofReal ((f y) ^ 2) =
      ENNReal.ofReal ((inverseValue γ spectrum f y) ^ 2) := by
  by_cases hs : spectrum y = 0
  · simp [hs, hz hs, inverseValue]
  · have hp : 0 < spectrum y := (hn y).lt_of_ne (Ne.symm hs)
    have hpow : spectrum y ^ (-2 * γ) = (spectrum y ^ (-γ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]
      congr 1
      ring
    rw [ENNReal.ofReal_rpow_of_pos hp, ← ENNReal.ofReal_mul (Real.rpow_nonneg (hn y) _)]
    simp only [inverseValue, hpow, mul_pow]

/-- On the actual zero-free component, the extended energy is the genuine squared integral. -/
theorem energy_eq_lintegral_sq (γ : ℝ) (spectrum : Y → ℝ) (hn : ∀ y, 0 ≤ spectrum y)
    (f : Lp ℝ 2 ν) (hz : ∀ᵐ y ∂ν, spectrum y = 0 → f y = 0) :
    energy ν γ spectrum f = ∫⁻ y, ENNReal.ofReal ((inverseValue γ spectrum f y) ^ 2) ∂ν := by
  apply lintegral_congr_ae
  filter_upwards [hz] with y hy
  exact energyIntegrand_eq γ spectrum hn f y hy

/-- Exact inverse-domain criterion, retaining zero projection and true square integrability. -/
theorem energy_lt_top_iff (γ : ℝ) (hγ : 0 < γ) (spectrum : Y → ℝ)
    (hm : Measurable spectrum) (hn : ∀ y, 0 ≤ spectrum y) (f : Lp ℝ 2 ν) :
    energy ν γ spectrum f < ∞ ↔
      UnboundedSpectralHeat.zeroPart ν spectrum hm f = 0 ∧
        MemLp (inverseValue γ spectrum f) 2 ν := by
  have hmeas := inverseValue_aestronglyMeasurable ν γ spectrum hm f
  constructor
  · intro hf
    have hz := zero_ae_of_energy_lt_top ν γ hγ spectrum hm f hf
    refine ⟨(zeroPart_eq_zero_iff ν spectrum hm f).mpr hz, ?_⟩
    apply (memLp_two_iff_integrable_sq hmeas).mpr
    apply (lintegral_ofReal_ne_top_iff_integrable (hmeas.pow 2)
      (Eventually.of_forall (fun _ ↦ sq_nonneg _))).mp
    simp only [Pi.pow_apply]
    rw [← energy_eq_lintegral_sq ν γ spectrum hn f hz]
    exact hf.ne
  · rintro ⟨hz, hf⟩
    rw [energy_eq_lintegral_sq ν γ spectrum hn f ((zeroPart_eq_zero_iff ν spectrum hm f).mp hz)]
    exact lt_top_iff_ne_top.mpr ((lintegral_ofReal_ne_top_iff_integrable (hmeas.pow 2)
      (Eventually.of_forall (fun _ ↦ sq_nonneg _))).mpr hf.integrable_sq)

/-- Actual inverse representatives respect L² addition almost everywhere. -/
theorem inverseValue_add_ae (γ : ℝ) (spectrum : Y → ℝ) (f g : Lp ℝ 2 ν) :
    inverseValue γ spectrum (f + g : Lp ℝ 2 ν) =ᵐ[ν]
      inverseValue γ spectrum f + inverseValue γ spectrum g := by
  filter_upwards [Lp.coeFn_add f g] with y hy
  simp only [inverseValue, Pi.add_apply] at *
  rw [hy]
  ring

/-- Actual inverse representatives respect real scalar multiplication a.e. -/
theorem inverseValue_smul_ae (γ : ℝ) (spectrum : Y → ℝ) (a : ℝ) (f : Lp ℝ 2 ν) :
    inverseValue γ spectrum (a • f : Lp ℝ 2 ν) =ᵐ[ν] a • inverseValue γ spectrum f := by
  filter_upwards [Lp.coeFn_smul a f] with y hy
  simp only [inverseValue, Pi.smul_apply, smul_eq_mul] at *
  rw [hy]
  ring

/-- Actual zero-free inverse domain. At positive order this is exactly finite extended energy. -/
def domain (γ : ℝ) (spectrum : Y → ℝ) : Submodule ℝ (Lp ℝ 2 ν) where
  carrier := {f | (∀ᵐ y ∂ν, spectrum y = 0 → f y = 0) ∧ MemLp (inverseValue γ spectrum f) 2 ν}
  zero_mem' := by
    have he : inverseValue γ spectrum (0 : Lp ℝ 2 ν) =ᵐ[ν] (0 : Y → ℝ) := by
      filter_upwards [Lp.coeFn_zero ℝ 2 ν] with y hy
      simp only [inverseValue, hy, Pi.zero_apply, mul_zero]
    refine ⟨?_, (memLp_congr_ae he).mpr MemLp.zero⟩
    filter_upwards [Lp.coeFn_zero ℝ 2 ν] with y hy
    intro _
    exact hy
  add_mem' := by
    intro f g hf hg
    refine ⟨?_, (memLp_congr_ae (inverseValue_add_ae ν γ spectrum f g)).mpr (hf.2.add hg.2)⟩
    filter_upwards [hf.1, hg.1, Lp.coeFn_add f g] with y hfy hgy hy
    intro hs
    rw [hy]
    simp only [Pi.add_apply, hfy hs, hgy hs, add_zero]
  smul_mem' := by
    intro a f hf
    refine ⟨?_, (memLp_congr_ae (inverseValue_smul_ae ν γ spectrum a f)).mpr (hf.2.const_smul a)⟩
    filter_upwards [hf.1, Lp.coeFn_smul a f] with y hfy hy
    intro hs
    rw [hy]
    simp only [Pi.smul_apply, smul_eq_mul, hfy hs, mul_zero]

/-- Membership in the genuine linear domain is exactly the source-shaped infinite energy test. -/
theorem mem_domain_iff_energy (γ : ℝ) (hγ : 0 < γ) (spectrum : Y → ℝ)
    (hm : Measurable spectrum) (hn : ∀ y, 0 ≤ spectrum y) (f : Lp ℝ 2 ν) :
    f ∈ domain ν γ spectrum ↔ energy ν γ spectrum f < ∞ := by
  rw [energy_lt_top_iff ν γ hγ spectrum hm hn f]
  exact and_congr_left (fun _ ↦ (zeroPart_eq_zero_iff ν spectrum hm f).symm)

/-- Actual inverse image of a vector in its proved linear domain. -/
def inverse (γ : ℝ) (spectrum : Y → ℝ) (f : domain ν γ spectrum) : Lp ℝ 2 ν :=
  f.property.2.toLp (inverseValue γ spectrum (f : Lp ℝ 2 ν))

/-- The inverse is represented by literal inverse-power multiplication a.e. -/
theorem coeFn_inverse (γ : ℝ) (spectrum : Y → ℝ) (f : domain ν γ spectrum) :
    inverse ν γ spectrum f =ᵐ[ν] inverseValue γ spectrum (f : Lp ℝ 2 ν) :=
  MemLp.coeFn_toLp _

/-- Actual inverse-domain addition gives actual L² addition of inverse images. -/
theorem inverse_add (γ : ℝ) (spectrum : Y → ℝ) (f g : domain ν γ spectrum) :
    inverse ν γ spectrum (f + g) = inverse ν γ spectrum f + inverse ν γ spectrum g := by
  apply Lp.ext
  filter_upwards [coeFn_inverse ν γ spectrum (f + g), coeFn_inverse ν γ spectrum f,
    coeFn_inverse ν γ spectrum g, inverseValue_add_ae ν γ spectrum
      (f : Lp ℝ 2 ν) (g : Lp ℝ 2 ν),
    Lp.coeFn_add (inverse ν γ spectrum f) (inverse ν γ spectrum g)] with y hfg hf hg he hsum
  rw [hfg, hsum]
  simp only [Pi.add_apply]
  rw [hf, hg]
  exact he

/-- Actual inverse-domain scalar multiplication gives actual L² scalar multiplication. -/
theorem inverse_smul (γ : ℝ) (spectrum : Y → ℝ) (a : ℝ) (f : domain ν γ spectrum) :
    inverse ν γ spectrum (a • f) = a • inverse ν γ spectrum f := by
  apply Lp.ext
  filter_upwards [coeFn_inverse ν γ spectrum (a • f), coeFn_inverse ν γ spectrum f,
    inverseValue_smul_ae ν γ spectrum a (f : Lp ℝ 2 ν),
    Lp.coeFn_smul a (inverse ν γ spectrum f)] with y haf hf he hout
  rw [haf, hout]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hf]
  exact he

/-- A genuine linear inverse transform on its actual domain, with no boundedness assertion. -/
def linearInverse (γ : ℝ) (spectrum : Y → ℝ) : domain ν γ spectrum →ₗ[ℝ] Lp ℝ 2 ν where
  toFun := inverse ν γ spectrum
  map_add' := inverse_add ν γ spectrum
  map_smul' := inverse_smul ν γ spectrum

/-- The inverse is a partially defined linear operator, never asserted globally bounded. -/
def operator (γ : ℝ) (spectrum : Y → ℝ) : Lp ℝ 2 ν →ₗ.[ℝ] Lp ℝ 2 ν where
  domain := domain ν γ spectrum
  toFun := linearInverse ν γ spectrum

/-- The squared norm of the actual inverse is its actual spatial square integral. -/
theorem norm_sq_inverse (γ : ℝ) (spectrum : Y → ℝ) (f : domain ν γ spectrum) :
    ‖inverse ν γ spectrum f‖ ^ 2 =
      ∫ y, (inverseValue γ spectrum (f : Lp ℝ 2 ν) y) ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_inverse ν γ spectrum f] with y hy
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hy]

/-- Extended domain energy is precisely the finite squared norm of the inverse image. -/
theorem energy_eq_norm_sq_inverse (γ : ℝ) (spectrum : Y → ℝ) (hn : ∀ y, 0 ≤ spectrum y)
    (f : domain ν γ spectrum) :
    energy ν γ spectrum (f : Lp ℝ 2 ν) = ENNReal.ofReal (‖inverse ν γ spectrum f‖ ^ 2) := by
  rw [energy_eq_lintegral_sq ν γ spectrum hn f f.property.1,
    ← ofReal_integral_eq_lintegral_ofReal f.property.2.integrable_sq
      (Eventually.of_forall (fun _ ↦ sq_nonneg _)), norm_sq_inverse]

/-- Multiplying back by the forward power recovers every original domain vector a.e. -/
theorem forward_inverse_ae (γ : ℝ) (spectrum : Y → ℝ) (hn : ∀ y, 0 ≤ spectrum y)
    (f : domain ν γ spectrum) :
    (fun y ↦ spectrum y ^ γ * inverse ν γ spectrum f y) =ᵐ[ν] (f : Lp ℝ 2 ν) := by
  filter_upwards [coeFn_inverse ν γ spectrum f, f.property.1] with y hi hz
  rw [hi]
  by_cases hs : spectrum y = 0
  · simp only [inverseValue, hz hs, mul_zero]
  · have hp : 0 < spectrum y := (hn y).lt_of_ne (Ne.symm hs)
    simp only [inverseValue]
    rw [← mul_assoc, ← Real.rpow_add hp, add_neg_cancel, Real.rpow_zero, one_mul]

/-- The actual source-weighted heat vector on positive time, with an auxiliary total extension. -/
def weightedHeat (γ : ℝ) (spectrum : Y → ℝ) (hm : Measurable spectrum)
    (hn : ∀ y, 0 ≤ spectrum y) (f : Lp ℝ 2 ν) (t : ℝ) : Lp ℝ 2 ν :=
  t ^ (γ - 1) • UnboundedSpectralHeat.heat ν spectrum hm hn t.toNNReal f

/-- Strong orbit continuity supplies actual strong measurability of the weighted Bochner vector. -/
theorem weightedHeat_aestronglyMeasurable (γ : ℝ) (spectrum : Y → ℝ)
    (hm : Measurable spectrum) (hn : ∀ y, 0 ≤ spectrum y) (f : Lp ℝ 2 ν) :
    AEStronglyMeasurable (weightedHeat ν γ spectrum hm hn f) (volume.restrict (Ioi 0)) := by
  have hc := (UnboundedSpectralHeat.continuous_orbit ν spectrum hm hn f).comp
    continuous_real_toNNReal
  exact (measurable_id.pow_const (γ - 1)).aestronglyMeasurable.smul hc.aestronglyMeasurable

/-- The source norm-integrability hypothesis is exactly actual Bochner integrability here. -/
theorem weightedHeat_integrable_iff (γ : ℝ) (spectrum : Y → ℝ)
    (hm : Measurable spectrum) (hn : ∀ y, 0 ≤ spectrum y) (f : Lp ℝ 2 ν) :
    IntegrableOn (weightedHeat ν γ spectrum hm hn f) (Ioi 0) ↔
      IntegrableOn (fun t : ℝ ↦ t ^ (γ - 1) *
        ‖UnboundedSpectralHeat.heat ν spectrum hm hn t.toNNReal f‖) (Ioi 0) := by
  simp only [IntegrableOn]
  rw [← integrable_norm_iff (weightedHeat_aestronglyMeasurable ν γ spectrum hm hn f)]
  apply integrable_congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp only [weightedHeat, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg ht.le _)]

/-- Zero-frequency restriction of actual heat evolution is unchanged. -/
theorem zeroPart_heat (spectrum : Y → ℝ) (hm : Measurable spectrum)
    (hn : ∀ y, 0 ≤ spectrum y) (t : ℝ≥0) (f : Lp ℝ 2 ν) :
    UnboundedSpectralHeat.zeroPart ν spectrum hm
      (UnboundedSpectralHeat.heat ν spectrum hm hn t f) =
        UnboundedSpectralHeat.zeroPart ν spectrum hm f := by
  apply Lp.ext
  change (UnboundedSpectralHeat.zeroPart ν spectrum hm
      (UnboundedSpectralHeat.evolve ν spectrum hm hn t f) : Y → ℝ) =ᵐ[ν] _
  filter_upwards [UnboundedSpectralHeat.coeFn_zeroPart ν spectrum hm
    (UnboundedSpectralHeat.evolve ν spectrum hm hn t f),
    UnboundedSpectralHeat.coeFn_zeroPart ν spectrum hm f,
    UnboundedSpectralHeat.coeFn_evolve ν spectrum hm hn t f] with y hpf hp hh
  rw [hpf, hp]
  by_cases hz : spectrum y = 0
  · simpa [hz, UnboundedSpectralHeat.weight] using hh
  · simp [hz]

/-- Actual weighted Bochner integrability cannot hide a nonzero zero-frequency component. -/
theorem zeroPart_eq_zero_of_weightedHeat_integrable (γ : ℝ) (spectrum : Y → ℝ)
    (hm : Measurable spectrum) (hn : ∀ y, 0 ≤ spectrum y) (f : Lp ℝ 2 ν)
    (hf : IntegrableOn (weightedHeat ν γ spectrum hm hn f) (Ioi 0)) :
    UnboundedSpectralHeat.zeroPart ν spectrum hm f = 0 := by
  have hg := (weightedHeat_integrable_iff ν γ spectrum hm hn f).mp hf
  have hnorm (t : ℝ≥0) : ‖UnboundedSpectralHeat.zeroPart ν spectrum hm f‖ ≤
      ‖UnboundedSpectralHeat.heat ν spectrum hm hn t f‖ := by
    rw [← zeroPart_heat ν spectrum hm hn t f]
    exact UnboundedSpectralHeat.norm_zeroPart_le ν spectrum hm _
  have hsmall : IntegrableOn (fun t : ℝ ↦ t ^ (γ - 1) *
      ‖UnboundedSpectralHeat.zeroPart ν spectrum hm f‖) (Ioi 0) := by
    apply hg.mono' ((measurable_id.pow_const (γ - 1)).mul_const _).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [id_eq]
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hnorm t.toNNReal) (Real.rpow_nonneg ht.le _)
  by_contra hz
  have hne : ‖UnboundedSpectralHeat.zeroPart ν spectrum hm f‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hp : IntegrableOn (fun t : ℝ ↦ t ^ (γ - 1)) (Ioi 0) := by
    simp only [IntegrableOn]
    convert hsmall.div_const ‖UnboundedSpectralHeat.zeroPart ν spectrum hm f‖ using 1
    funext t
    exact (mul_div_cancel_right₀ _ hne).symm
  exact (not_integrableOn_Ioi_rpow (γ - 1)) hp

/-- Exact scalar Gamma heat formula, before any unjustified L² point evaluation. -/
theorem scalar_gamma (γ a b : ℝ) (hγ : 0 < γ) (ha : 0 < a) :
    (∫ t in Ioi (0 : ℝ), t ^ (γ - 1) * (Real.exp (-(t * a)) * b)) =
      Real.Gamma γ * (a ^ (-γ) * b) := by
  have he : (fun t : ℝ ↦ t ^ (γ - 1) * (Real.exp (-(t * a)) * b)) =
      (fun t : ℝ ↦ (t ^ (γ - 1) * Real.exp (-(a * t))) * b) := by
    funext t
    rw [mul_comm t a]
    ring
  rw [he, integral_mul_const, Real.integral_rpow_mul_exp_neg_mul_Ioi hγ ha,
    one_div, Real.inv_rpow ha.le, ← Real.rpow_neg ha.le]
  ring

/-- The scalar Gamma density is genuinely integrable, not merely a nonzero default integral. -/
theorem scalar_gamma_integrable (γ a b : ℝ) (hγ : 0 < γ) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t ^ (γ - 1) * (Real.exp (-(t * a)) * b)) (Ioi 0) := by
  have hi : IntegrableOn (fun t : ℝ ↦ t ^ (γ - 1) * Real.exp (-(a * t))) (Ioi 0) := by
    by_contra hn
    have he := Real.integral_rpow_mul_exp_neg_mul_Ioi hγ ha
    rw [integral_undef hn] at he
    have hp := mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr ha) γ)
      (Real.Gamma_pos_of_pos hγ)
    linarith
  simp only [IntegrableOn]
  convert hi.mul_const b using 1
  funext t
  rw [mul_comm t a]
  ring

/-- Weighted heat has the literal positive-time multiplication representative a.e. -/
theorem coeFn_weightedHeat (γ : ℝ) (spectrum : Y → ℝ) (hm : Measurable spectrum)
    (hn : ∀ y, 0 ≤ spectrum y) (f : Lp ℝ 2 ν) (t : ℝ) (ht : 0 < t) :
    weightedHeat ν γ spectrum hm hn f t =ᵐ[ν]
      (fun y ↦ t ^ (γ - 1) * (Real.exp (-(t * spectrum y)) * f y)) := by
  filter_upwards [Lp.coeFn_smul (t ^ (γ - 1))
    (UnboundedSpectralHeat.heat ν spectrum hm hn t.toNNReal f),
    UnboundedSpectralHeat.coeFn_evolve ν spectrum hm hn t.toNNReal f] with y hs hh
  change (t ^ (γ - 1) • UnboundedSpectralHeat.heat ν spectrum hm hn t.toNNReal f) y = _
  rw [hs]
  simp only [Pi.smul_apply, smul_eq_mul, UnboundedSpectralHeat.heat_apply, hh,
    UnboundedSpectralHeat.weight, Real.coe_toNNReal t ht.le]

/-- Actual L² Cauchy--Schwarz controls the integral of a product of absolute representatives. -/
theorem integral_norm_mul_le (f g : Lp ℝ 2 ν) :
    (∫ y, ‖f y * g y‖ ∂ν) ≤ ‖f‖ * ‖g‖ := by
  let F : Lp ℝ 2 ν := (Lp.memLp f).norm.toLp (fun y ↦ ‖f y‖)
  let G : Lp ℝ 2 ν := (Lp.memLp g).norm.toLp (fun y ↦ ‖g y‖)
  have hF : F =ᵐ[ν] (fun y ↦ ‖f y‖) := MemLp.coeFn_toLp _
  have hG : G =ᵐ[ν] (fun y ↦ ‖g y‖) := MemLp.coeFn_toLp _
  have hnF : ‖F‖ = ‖f‖ := by
    rw [show F = (Lp.memLp f).norm.toLp (fun y ↦ ‖f y‖) from rfl, Lp.norm_toLp,
      eLpNorm_norm f (Lp.aestronglyMeasurable f), ← Lp.norm_def]
  have hnG : ‖G‖ = ‖g‖ := by
    rw [show G = (Lp.memLp g).norm.toLp (fun y ↦ ‖g y‖) from rfl, Lp.norm_toLp,
      eLpNorm_norm g (Lp.aestronglyMeasurable g), ← Lp.norm_def]
  calc
    _ = inner ℝ F G := by
      rw [PAM.L2Pairing.inner_eq_integral_mul]
      apply integral_congr_ae
      filter_upwards [hF, hG] with y hf hg
      rw [hf, hg, norm_mul]
    _ ≤ ‖F‖ * ‖G‖ := real_inner_le_norm _ _
    _ = ‖f‖ * ‖g‖ := by rw [hnF, hnG]

/-- Pairing the actual Bochner integral with an L² vector commutes with time integration. -/
theorem inner_weightedHeat_integral (γ : ℝ) (spectrum : Y → ℝ) (hm : Measurable spectrum)
    (hn : ∀ y, 0 ≤ spectrum y) (f g : Lp ℝ 2 ν)
    (hf : IntegrableOn (weightedHeat ν γ spectrum hm hn f) (Ioi 0)) :
    inner ℝ g (∫ t in Ioi (0 : ℝ), weightedHeat ν γ spectrum hm hn f t) =
      ∫ t in Ioi (0 : ℝ), ∫ y,
        t ^ (γ - 1) * (Real.exp (-(t * spectrum y)) * (f y * g y)) ∂ν := by
  have he := (innerSL ℝ g).integral_comp_comm hf
  simp only [innerSL_apply_apply] at he
  rw [he.symm]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [PAM.L2Pairing.inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [coeFn_weightedHeat ν γ spectrum hm hn f t ht] with y hy
  rw [hy]
  ring

/-- Fubini is justified by the actual L² norm-integrability of weighted heat. -/
theorem pairing_density_integrable [SigmaFinite ν] (γ : ℝ) (spectrum : Y → ℝ)
    (hm : Measurable spectrum) (hn : ∀ y, 0 ≤ spectrum y) (f g : Lp ℝ 2 ν)
    (hf : IntegrableOn (weightedHeat ν γ spectrum hm hn f) (Ioi 0)) :
    Integrable (fun z : ℝ × Y ↦ z.1 ^ (γ - 1) *
      (Real.exp (-(z.1 * spectrum z.2)) * (f z.2 * g z.2)))
      ((volume.restrict (Ioi 0)).prod ν) := by
  let F : ℝ × Y → ℝ := fun z ↦ z.1 ^ (γ - 1) *
    (Real.exp (-(z.1 * spectrum z.2)) * (f z.2 * g z.2))
  have hF : Measurable F := by
    exact (measurable_fst.pow_const _).mul
      (((measurable_fst.mul (hm.comp measurable_snd)).neg.exp).mul
        (((Lp.stronglyMeasurable f).measurable.comp measurable_snd).mul
          ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)))
  have he : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      (fun y ↦ F (t, y)) =ᵐ[ν]
        (fun y ↦ weightedHeat ν γ spectrum hm hn f t y * g y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    filter_upwards [coeFn_weightedHeat ν γ spectrum hm hn f t ht] with y hy
    dsimp [F]
    rw [hy]
    ring
  apply (integrable_prod_iff hF.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [he] with t ht
    exact (PAM.L2Pairing.integrable_mul _ g).congr ht.symm
  · apply (hf.norm.mul_const ‖g‖).mono'
      hF.aestronglyMeasurable.norm.integral_prod_right'
    filter_upwards [he] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))]
    calc
      _ = ∫ y, ‖weightedHeat ν γ spectrum hm hn f t y * g y‖ ∂ν :=
        integral_congr_ae (ht.fun_comp fun x : ℝ ↦ ‖x‖)
      _ ≤ ‖weightedHeat ν γ spectrum hm hn f t‖ * ‖g‖ := integral_norm_mul_le ν _ _

/-- Exact weak Gamma formula for the actual Bochner integral. -/
theorem inner_weightedHeat_gamma [SigmaFinite ν] (γ : ℝ) (hγ : 0 < γ)
    (spectrum : Y → ℝ) (hm : Measurable spectrum) (hn : ∀ y, 0 ≤ spectrum y)
    (f g : Lp ℝ 2 ν)
    (hf : IntegrableOn (weightedHeat ν γ spectrum hm hn f) (Ioi 0)) :
    inner ℝ g (∫ t in Ioi (0 : ℝ), weightedHeat ν γ spectrum hm hn f t) =
      ∫ y, Real.Gamma γ * (inverseValue γ spectrum f y * g y) ∂ν := by
  rw [inner_weightedHeat_integral ν γ spectrum hm hn f g hf,
    integral_integral_swap (pairing_density_integrable ν γ spectrum hm hn f g hf)]
  apply integral_congr_ae
  have hz := (zeroPart_eq_zero_iff ν spectrum hm f).mp
    (zeroPart_eq_zero_of_weightedHeat_integrable ν γ spectrum hm hn f hf)
  filter_upwards [hz] with y hy
  by_cases hs : spectrum y = 0
  · simp [hs, hy hs, inverseValue]
  · exact scalar_gamma γ (spectrum y) (f y * g y) hγ
      (lt_of_le_of_ne (hn y) (Ne.symm hs)) |>.trans (by simp [inverseValue, mul_assoc])

/-- Absolute integrability of every inverse/test pairing follows from vector time integrability. -/
theorem inverse_mul_integrable [SigmaFinite ν] (γ : ℝ) (hγ : 0 < γ)
    (spectrum : Y → ℝ) (hm : Measurable spectrum) (hn : ∀ y, 0 ≤ spectrum y)
    (f g : Lp ℝ 2 ν)
    (hf : IntegrableOn (weightedHeat ν γ spectrum hm hn f) (Ioi 0)) :
    Integrable (fun y ↦ inverseValue γ spectrum f y * g y) ν := by
  have hi := (pairing_density_integrable ν γ spectrum hm hn f g hf).integral_prod_right
  have hz := (zeroPart_eq_zero_iff ν spectrum hm f).mp
    (zeroPart_eq_zero_of_weightedHeat_integrable ν γ spectrum hm hn f hf)
  have he : (fun y ↦ ∫ t in Ioi (0 : ℝ), t ^ (γ - 1) *
      (Real.exp (-(t * spectrum y)) * (f y * g y))) =ᵐ[ν]
      (fun y ↦ Real.Gamma γ * (inverseValue γ spectrum f y * g y)) := by
    filter_upwards [hz] with y hy
    by_cases hs : spectrum y = 0
    · simp [hs, hy hs, inverseValue]
    · exact (scalar_gamma γ (spectrum y) (f y * g y) hγ
        (lt_of_le_of_ne (hn y) (Ne.symm hs))).trans (by simp [inverseValue, mul_assoc])
  have hj := hi.congr he
  have hk := hj.const_mul (Real.Gamma γ)⁻¹
  simpa only [← mul_assoc, inv_mul_cancel₀ (Real.Gamma_pos_of_pos hγ).ne', one_mul] using hk

/-- On its actual singular domain, the inverse is the normalized weighted Bochner heat integral. -/
theorem weightedHeat_integral_eq [SigmaFinite ν] (γ : ℝ) (hγ : 0 < γ)
    (spectrum : Y → ℝ) (hm : Measurable spectrum) (hn : ∀ y, 0 ≤ spectrum y)
    (f : domain ν γ spectrum)
    (hf : IntegrableOn (weightedHeat ν γ spectrum hm hn f.val) (Ioi 0)) :
    (∫ t in Ioi (0 : ℝ), weightedHeat ν γ spectrum hm hn f.val t) =
      Real.Gamma γ • inverse ν γ spectrum f := by
  apply ext_inner_left ℝ
  intro g
  rw [inner_weightedHeat_gamma ν γ hγ spectrum hm hn f.val g hf, inner_smul_right,
    PAM.L2Pairing.inner_eq_integral_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [coeFn_inverse ν γ spectrum f] with y hy
  rw [hy]
  ring

/-- Finite-measure indicator tests recover an actual representative from all L² pairings. -/
theorem ae_eq_of_L2_pairings [SigmaFinite ν] (w : Y → ℝ) (B : Lp ℝ 2 ν)
    (hi : ∀ g : Lp ℝ 2 ν, Integrable (fun y ↦ w y * g y) ν)
    (he : ∀ g : Lp ℝ 2 ν, (∫ y, w y * g y ∂ν) = inner ℝ g B) :
    w =ᵐ[ν] B := by
  have htest (s : Set Y) (hs : MeasurableSet s) (hνs : ν s < ∞) :
      IntegrableOn w s ν ∧ (∫ y in s, w y ∂ν) = ∫ y in s, B y ∂ν := by
    let g : Lp ℝ 2 ν := indicatorConstLp 2 hs hνs.ne 1
    have hg : g =ᵐ[ν] s.indicator (fun _ ↦ (1 : ℝ)) := indicatorConstLp_coeFn
    have hwi : (fun y ↦ w y * g y) =ᵐ[ν] s.indicator w := by
      filter_upwards [hg] with y hy
      rw [hy]
      by_cases hy : y ∈ s <;> simp [hy]
    have hBi : (fun y ↦ g y * B y) =ᵐ[ν] s.indicator (fun y ↦ B y) := by
      filter_upwards [hg] with y hy
      rw [hy]
      by_cases hy : y ∈ s <;> simp [hy]
    constructor
    · exact (integrable_indicator_iff hs).mp ((hi g).congr hwi)
    · calc
        _ = ∫ y, w y * g y ∂ν := by
          rw [← integral_indicator hs]
          exact (integral_congr_ae hwi).symm
        _ = inner ℝ g B := he g
        _ = ∫ y in s, B y ∂ν := by
          rw [PAM.L2Pairing.inner_eq_integral_mul, integral_congr_ae hBi,
            integral_indicator hs]
  exact ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s hs hνs ↦ (htest s hs hνs).1)
    (fun s _ hνs ↦ integrableOn_Lp_of_measure_ne_top B (by norm_num) hνs.ne)
    (fun s hs hνs ↦ (htest s hs hνs).2)

/-- Actual weighted Bochner integrability implies membership in the singular inverse domain. -/
theorem mem_domain_of_weightedHeat_integrable [SigmaFinite ν] (γ : ℝ) (hγ : 0 < γ)
    (spectrum : Y → ℝ) (hm : Measurable spectrum) (hn : ∀ y, 0 ≤ spectrum y)
    (f : Lp ℝ 2 ν)
    (hf : IntegrableOn (weightedHeat ν γ spectrum hm hn f) (Ioi 0)) :
    f ∈ domain ν γ spectrum := by
  let B : Lp ℝ 2 ν := (Real.Gamma γ)⁻¹ •
    ∫ t in Ioi (0 : ℝ), weightedHeat ν γ spectrum hm hn f t
  have he : inverseValue γ spectrum f =ᵐ[ν] B := by
    apply ae_eq_of_L2_pairings ν _ B
    · exact fun g ↦ inverse_mul_integrable ν γ hγ spectrum hm hn f g hf
    · intro g
      dsimp [B]
      rw [inner_smul_right, inner_weightedHeat_gamma ν γ hγ spectrum hm hn f g hf,
        integral_const_mul, ← mul_assoc, inv_mul_cancel₀ (Real.Gamma_pos_of_pos hγ).ne',
        one_mul]
  exact ⟨(zeroPart_eq_zero_iff ν spectrum hm f).mp
    (zeroPart_eq_zero_of_weightedHeat_integrable ν γ spectrum hm hn f hf),
    (Lp.memLp B).ae_eq he.symm⟩

/-- Source-style norm integrability yields genuine finite inverse energy, including at zero. -/
theorem energy_lt_top_of_weightedHeat_integrable [SigmaFinite ν] (γ : ℝ) (hγ : 0 < γ)
    (spectrum : Y → ℝ) (hm : Measurable spectrum) (hn : ∀ y, 0 ≤ spectrum y)
    (f : Lp ℝ 2 ν)
    (hf : IntegrableOn (weightedHeat ν γ spectrum hm hn f) (Ioi 0)) :
    energy ν γ spectrum f < ∞ := by
  exact (mem_domain_iff_energy ν γ hγ spectrum hm hn f).mp
    (mem_domain_of_weightedHeat_integrable ν γ hγ spectrum hm hn f hf)

/-- Full Gamma formula with the singular inverse domain derived from the time hypothesis. -/
theorem bochner_gamma [SigmaFinite ν] (γ : ℝ) (hγ : 0 < γ)
    (spectrum : Y → ℝ) (hm : Measurable spectrum) (hn : ∀ y, 0 ≤ spectrum y)
    (f : Lp ℝ 2 ν)
    (hf : IntegrableOn (weightedHeat ν γ spectrum hm hn f) (Ioi 0)) :
    ∃ hdom : f ∈ domain ν γ spectrum,
      inverse ν γ spectrum ⟨f, hdom⟩ =
        (Real.Gamma γ)⁻¹ • ∫ t in Ioi (0 : ℝ), weightedHeat ν γ spectrum hm hn f t := by
  let hd := mem_domain_of_weightedHeat_integrable ν γ hγ spectrum hm hn f hf
  refine ⟨hd, ?_⟩
  rw [weightedHeat_integral_eq ν γ hγ spectrum hm hn ⟨f, hd⟩ hf,
    smul_smul, inv_mul_cancel₀ (Real.Gamma_pos_of_pos hγ).ne', one_smul]

end BCCK.SpectralInverseMultiplication

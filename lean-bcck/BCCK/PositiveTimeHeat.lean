module

public import BCCK.AhlforsSeparability
public import BCCK.RieszContinuity
public import BCCK.RieszConvolution

/-! # Measurable zero extension of a positive-time heat kernel

The source assumes joint continuity only for positive times. The extension here
is prescribed to be zero at every nonpositive time. Its measurability is proved
from that positive-time continuity, not assumed for an arbitrary extension.
Positive-time symmetry, real Chapman--Kolmogorov integrability, and all Riesz
integrals are preserved. No Dirichlet form or diffusion is constructed here.
-/

@[expose] public section

open MeasureTheory Set
open scoped Topology ENNReal

noncomputable section

namespace BCCK.PositiveTimeHeat

/-- Prescribed zero extension; the original values at nonpositive times are ignored. -/
def zeroExtend {X : Type*} (p : ℝ → X → X → ℝ) (t : ℝ) (x y : X) : ℝ :=
  if 0 < t then p t x y else 0

/-- Every positive-time value is unchanged. -/
@[simp] theorem zeroExtend_of_pos {X : Type*} (p : ℝ → X → X → ℝ)
    {t : ℝ} (ht : 0 < t) (x y : X) : zeroExtend p t x y = p t x y := by
  simp only [zeroExtend, ite_eq_left ht]

/-- Nonpositive-time values are zero, regardless of the original total function. -/
@[simp] theorem zeroExtend_of_nonpos {X : Type*} (p : ℝ → X → X → ℝ)
    {t : ℝ} (ht : t ≤ 0) (x y : X) : zeroExtend p t x y = 0 := by
  simp only [zeroExtend, ite_eq_right (not_lt.mpr ht)]

/-- Only positive-time data can affect the prescribed extension. -/
theorem zeroExtend_congr {X : Type*} {p q : ℝ → X → X → ℝ}
    (h : ∀ t > 0, ∀ x y, p t x y = q t x y) : zeroExtend p = zeroExtend q := by
  funext t x y
  by_cases ht : 0 < t
  · simpa only [zeroExtend_of_pos _ ht] using h t ht x y
  · simp only [zeroExtend, ite_eq_right ht]

/-- Positive heat nonnegativity becomes all-time nonnegativity after zero extension. -/
theorem nonneg {X : Type*} (p : ℝ → X → X → ℝ)
    (hp : ∀ t > 0, ∀ x y, 0 ≤ p t x y) (t : ℝ) (x y : X) :
    0 ≤ zeroExtend p t x y := by
  by_cases ht : 0 < t
  · simpa only [zeroExtend_of_pos _ ht] using hp t ht x y
  · simp only [zeroExtend, ite_eq_right ht, le_refl]

/-- Positive-time symmetry suffices for the all-time symmetry used by Riesz factorization. -/
theorem symmetric {X : Type*} (p : ℝ → X → X → ℝ)
    (hp : ∀ t > 0, ∀ x y, p t x y = p t y x) (t : ℝ) (x y : X) :
    zeroExtend p t x y = zeroExtend p t y x := by
  by_cases ht : 0 < t
  · simpa only [zeroExtend_of_pos _ ht] using hp t ht x y
  · simp only [zeroExtend, ite_eq_right ht]

section Continuity

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
/-- Joint continuity restricted to positive time gives continuous spatial slices. -/
theorem continuous_slice (p : ℝ → X → X → ℝ)
    (hp : ContinuousOn (fun z : ℝ × (X × X) ↦ p z.1 z.2.1 z.2.2) {z | 0 < z.1})
    (t : ℝ) (ht : 0 < t) : Continuous (fun z : X × X ↦ zeroExtend p t z.1 z.2) := by
  have h := hp.comp_continuous
    (continuous_const.prodMk (continuous_id : Continuous (fun z : X × X ↦ z)))
    (fun _ ↦ ht)
  simpa only [Function.comp_def, id_eq, zeroExtend_of_pos _ ht] using h

/-- Positive-time joint continuity gives global joint measurability of the prescribed extension. -/
theorem measurable [SecondCountableTopology X] (p : ℝ → X → X → ℝ)
    (hp : ContinuousOn (fun z : ℝ × (X × X) ↦ p z.1 z.2.1 z.2.2) {z | 0 < z.1}) :
    Measurable (fun z : ℝ × (X × X) ↦ zeroExtend p z.1 z.2.1 z.2.2) := by
  have h := hp.measurable_piecewise
    (continuousOn_const : ContinuousOn (fun _ : ℝ × (X × X) ↦ (0 : ℝ)) {z | 0 < z.1}ᶜ)
    (measurableSet_lt measurable_const measurable_fst)
  change Measurable ({z : ℝ × (X × X) | 0 < z.1}.piecewise
    (fun z ↦ p z.1 z.2.1 z.2.2) (fun _ ↦ 0))
  exact h

/-- Both actual Ahlfors bounds discharge second countability before the extension proof. -/
theorem measurable_of_ahlfors (μ : Measure X) (o : X) (dh c C : ℝ) (hc : 0 < c)
    (hlower : ∀ x : X, ∀ r : ℝ, 0 < r → ENNReal.ofReal (c * r ^ dh) ≤ μ (Metric.ball x r))
    (hupper : ∀ x : X, ∀ r : ℝ, 0 < r → μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ dh))
    (p : ℝ → X → X → ℝ)
    (hp : ContinuousOn (fun z : ℝ × (X × X) ↦ p z.1 z.2.1 z.2.2) {z | 0 < z.1}) :
    Measurable (fun z : ℝ × (X × X) ↦ zeroExtend p z.1 z.2.1 z.2.2) := by
  have : SecondCountableTopology X :=
    AhlforsSeparability.secondCountable_of_ahlfors o dh c C hc hlower hupper
  exact measurable p hp

end Continuity

section Integrals

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- At positive times spatial row integrability is exactly the original integrability. -/
theorem integrable_row_iff (p : ℝ → X → X → ℝ) (t : ℝ) (ht : 0 < t) (x : X) :
    Integrable (fun y ↦ zeroExtend p t x y) μ ↔ Integrable (p t x) μ := by
  simp only [zeroExtend_of_pos _ ht]

/-- The positive-time row integral is unchanged, without an artificial convergence assumption. -/
theorem integral_row (p : ℝ → X → X → ℝ) (t : ℝ) (ht : 0 < t) (x : X) :
    (∫ y, zeroExtend p t x y ∂μ) = ∫ y, p t x y ∂μ := by
  simp only [zeroExtend_of_pos _ ht]

/-- Literal real CK and the integrability of its product are both preserved. -/
theorem chapmanKolmogorov (p : ℝ → X → X → ℝ)
    (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
      Integrable (fun z ↦ p s x z * p t z y) μ ∧
        (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y) :
    ∀ s > 0, ∀ t > 0, ∀ x y,
      Integrable (fun z ↦ zeroExtend p s x z * zeroExtend p t z y) μ ∧
        (∫ z, zeroExtend p s x z * zeroExtend p t z y ∂μ) =
          zeroExtend p (s + t) x y := by
  intro s hs t ht x y
  simpa only [zeroExtend_of_pos _ hs, zeroExtend_of_pos _ ht,
    zeroExtend_of_pos _ (add_pos hs ht)] using hCK s hs t ht x y

end Integrals

/-- Every positive-time Riesz integral is unchanged, including infinite diagonal values. -/
theorem riesz_kernel {X : Type*} (p : ℝ → X → X → ℝ) (γ : ℝ) (x y : X) :
    RieszKernel.kernel γ (zeroExtend p) x y = RieszKernel.kernel γ p x y := by
  unfold RieszKernel.kernel
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [zeroExtend_of_pos _ ht]

section Bridges

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- The actual real-CK Riesz convolution helper applies without assuming a measurable extension. -/
theorem convolution (μ : Measure X) [SFinite μ] (γ : ℝ) (hγ : 0 < γ)
    (p : ℝ → X → X → ℝ)
    (hp : ContinuousOn (fun z : ℝ × (X × X) ↦ p z.1 z.2.1 z.2.2) {z | 0 < z.1})
    (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
    (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
      Integrable (fun z ↦ p s x z * p t z y) μ ∧
        (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y) (x y : X) :
    RieszKernel.kernel (2 * γ) p x y =
      ∫⁻ z, RieszKernel.kernel γ p x z * RieszKernel.kernel γ p z y ∂μ := by
  have h := RieszConvolution.convolution μ γ hγ (zeroExtend p) (measurable p hp)
    (fun t _ht x y ↦ nonneg p hn t x y) (chapmanKolmogorov μ p hCK) x y
  simpa only [riesz_kernel] using h

/-- Off-diagonal continuity follows directly from positive-time source continuity and bounds. -/
theorem continuousAt_kernel (p : ℝ → X → X → ℝ)
    (hp : ContinuousOn (fun z : ℝ × (X × X) ↦ p z.1 z.2.1 z.2.2) {z | 0 < z.1})
    (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
    (dh dw γ c C : ℝ) (hdw : 1 < dw) (hγ : 0 < γ) (hγr : γ < dh / dw)
    (hc : 0 < c) (hC : 0 < C)
    (hu : ∀ t > 0, ∀ x y : X, p t x y ≤ C * (t ^ (-dh / dw) *
      Real.exp (-(c * (dist x y ^ dw / t) ^ (1 / (dw - 1))))))
    (z₀ : X × X) (hz : z₀.1 ≠ z₀.2) :
    ContinuousAt (Function.uncurry (RieszKernel.kernel γ p)) z₀ := by
  have h := RieszContinuity.continuousAt_kernel (zeroExtend p) (measurable p hp)
    (continuous_slice p hp) (fun t _ht x y ↦ nonneg p hn t x y)
    dh dw γ c C hdw hγ hγr hc hC
    (fun t ht x y ↦ by simpa only [zeroExtend_of_pos _ ht] using hu t ht x y) z₀ hz
  have he : Function.uncurry (RieszKernel.kernel γ (zeroExtend p)) =
      Function.uncurry (RieszKernel.kernel γ p) := by
    funext z
    exact riesz_kernel p γ z.1 z.2
  rwa [he] at h

end Bridges

end BCCK.PositiveTimeHeat

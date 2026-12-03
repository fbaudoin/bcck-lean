module

public import BCCK.HeatLaplaceResolvent
public import Mathlib.Analysis.Complex.Basic
public import PAM.SelfAdjointSpectralMeasure

/-! # Actual complex L² extension of the original real heat Laplace resolvent

Real and imaginary L² components use the original spatial measure. The literal
extension is complex linear, contractive, selfadjoint and positive. The bounded
complex spectral-measure interface applies to this actual resolvent only.
-/

@[expose] public section
open MeasureTheory
open scoped ENNReal NNReal Topology InnerProductSpace ComplexConjugate
noncomputable section
namespace BCCK.HeatResolventComplexification

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- The genuine real-part bounded map on original complex L². -/
def realPart : Lp ℂ 2 μ →L[ℝ] Lp ℝ 2 μ := Complex.reCLM.compLpL 2 μ

/-- The genuine imaginary-part bounded map on original complex L². -/
def imagPart : Lp ℂ 2 μ →L[ℝ] Lp ℝ 2 μ := Complex.imCLM.compLpL 2 μ

/-- The actual original real L² inclusion into original complex L². -/
def ofReal : Lp ℝ 2 μ →L[ℝ] Lp ℂ 2 μ := Complex.ofRealCLM.compLpL 2 μ

/-- Real-part representatives are the literal real parts a.e. on the original measure. -/
theorem realPart_ae (f : Lp ℂ 2 μ) : realPart μ f =ᵐ[μ] (fun x ↦ (f x).re) :=
  Complex.reCLM.coeFn_compLpL f

/-- Imaginary-part representatives are the literal imaginary parts a.e. -/
theorem imagPart_ae (f : Lp ℂ 2 μ) : imagPart μ f =ᵐ[μ] (fun x ↦ (f x).im) :=
  Complex.imCLM.coeFn_compLpL f

/-- The real inclusion has the literal coerced representative a.e. -/
theorem ofReal_ae (f : Lp ℝ 2 μ) : ofReal μ f =ᵐ[μ] (fun x ↦ (f x : ℂ)) :=
  Complex.ofRealCLM.coeFn_compLpL f

/-- The actual L² class is recovered from its actual real and imaginary component classes. -/
theorem decomposition (f : Lp ℂ 2 μ) :
    f = ofReal μ (realPart μ f) + Complex.I • ofReal μ (imagPart μ f) := by
  apply Lp.ext
  filter_upwards [realPart_ae μ f, imagPart_ae μ f, ofReal_ae μ (realPart μ f),
    ofReal_ae μ (imagPart μ f),
    Lp.coeFn_add (ofReal μ (realPart μ f)) (Complex.I • ofReal μ (imagPart μ f)),
    Lp.coeFn_smul Complex.I (ofReal μ (imagPart μ f))] with x hr hi hor hoi ha hs
  rw [ha]
  simp only [Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, hor, hoi, hr, hi]
  simpa only [mul_comm] using (Complex.re_add_im (f x)).symm

/-- The complex L² pairing of actual real inclusions is precisely the original real pairing. -/
theorem inner_ofReal (f g : Lp ℝ 2 μ) :
    inner ℂ (ofReal μ f) (ofReal μ g) = (inner ℝ f g : ℂ) := by
  rw [L2.inner_def, PAM.L2Pairing.inner_eq_integral_mul, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [ofReal_ae μ f, ofReal_ae μ g] with x hf hg
  simp only [hf, hg, RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

/-- Exact complex pairing of two actual real/imaginary L² decompositions. -/
theorem inner_pair (a b c d : Lp ℝ 2 μ) :
    inner ℂ (ofReal μ a + Complex.I • ofReal μ b)
      (ofReal μ c + Complex.I • ofReal μ d) =
      ((inner ℝ a c + inner ℝ b d : ℝ) : ℂ) +
        Complex.I * ((inner ℝ a d - inner ℝ b c : ℝ) : ℂ) := by
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, inner_ofReal,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Exact squared norm split on the literal real/imaginary pair construction. -/
theorem norm_sq_pair (a b : Lp ℝ 2 μ) :
    ‖ofReal μ a + Complex.I • ofReal μ b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have he := congrArg Complex.re (inner_pair μ a b a b)
  have hn := inner_self_eq_norm_sq (𝕜 := ℂ) (ofReal μ a + Complex.I • ofReal μ b)
  change (inner ℂ (ofReal μ a + Complex.I • ofReal μ b)
    (ofReal μ a + Complex.I • ofReal μ b)).re = _ at hn
  rw [hn] at he
  simpa only [pow_two, Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero,
    real_inner_self_eq_norm_sq] using he

/-- Original complex L² norm splits exactly into original real and imaginary L² norms. -/
theorem norm_sq_split (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ‖realPart μ f‖ ^ 2 + ‖imagPart μ f‖ ^ 2 := by
  conv_lhs => rw [decomposition μ f]
  exact norm_sq_pair μ _ _

/-- Complex scalar multiplication has the literal real L² component formula. -/
theorem realPart_smul (c : ℂ) (f : Lp ℂ 2 μ) :
    realPart μ (c • f) = c.re • realPart μ f - c.im • imagPart μ f := by
  apply Lp.ext
  filter_upwards [realPart_ae μ (c • f), Lp.coeFn_smul c f,
    realPart_ae μ f, imagPart_ae μ f,
    Lp.coeFn_sub (c.re • realPart μ f) (c.im • imagPart μ f),
    Lp.coeFn_smul c.re (realPart μ f), Lp.coeFn_smul c.im (imagPart μ f)]
    with x hc hs hr hi hsub hsr hsi
  simp only [hc, hsub, hs, hsr, hsi, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hr, hi,
    Complex.mul_re]

/-- Complex scalar multiplication has the literal imaginary L² component formula. -/
theorem imagPart_smul (c : ℂ) (f : Lp ℂ 2 μ) :
    imagPart μ (c • f) = c.im • realPart μ f + c.re • imagPart μ f := by
  apply Lp.ext
  filter_upwards [imagPart_ae μ (c • f), Lp.coeFn_smul c f,
    realPart_ae μ f, imagPart_ae μ f,
    Lp.coeFn_add (c.im • realPart μ f) (c.re • imagPart μ f),
    Lp.coeFn_smul c.im (realPart μ f), Lp.coeFn_smul c.re (imagPart μ f)]
    with x hc hs hr hi hadd hsr hsi
  simp only [hc, hadd, hs, hsr, hsi, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hr, hi,
    Complex.mul_im]
  ring

/-- The actual real inclusion preserves real scalars as their genuine complex scalar action. -/
theorem ofReal_smul (c : ℝ) (f : Lp ℝ 2 μ) :
    ofReal μ (c • f) = (c : ℂ) • ofReal μ f := by
  rw [map_smul]
  exact (IsScalarTower.algebraMap_smul ℂ c (ofReal μ f)).symm

/-- Complex multiplication on the actual real/imaginary pair has its exact component formula. -/
theorem pair_smul (c : ℂ) (a b : Lp ℝ 2 μ) :
    ofReal μ (c.re • a - c.im • b) + Complex.I • ofReal μ (c.im • a + c.re • b) =
      c • (ofReal μ a + Complex.I • ofReal μ b) := by
  rw [map_sub, map_add, ofReal_smul, ofReal_smul, ofReal_smul, ofReal_smul]
  have hc : c = (c.re : ℂ) + Complex.I * (c.im : ℂ) := by
    simpa only [mul_comm] using (Complex.re_add_im c).symm
  conv_rhs => rw [hc]
  simp only [add_smul, smul_add, smul_smul]
  match_scalars
  all_goals ring_nf
  simp only [Complex.I_sq, mul_neg_one]

/-- The real component of the literal pair is exactly its original real L² input. -/
theorem realPart_pair (a b : Lp ℝ 2 μ) :
    realPart μ (ofReal μ a + Complex.I • ofReal μ b) = a := by
  apply Lp.ext
  filter_upwards [realPart_ae μ (ofReal μ a + Complex.I • ofReal μ b),
    Lp.coeFn_add (ofReal μ a) (Complex.I • ofReal μ b),
    Lp.coeFn_smul Complex.I (ofReal μ b), ofReal_ae μ a, ofReal_ae μ b]
    with x hr ha hs hea heb
  simp only [hr, ha, hs, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hea, heb,
    Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]

/-- The imaginary component of the literal pair is exactly its original real L² input. -/
theorem imagPart_pair (a b : Lp ℝ 2 μ) :
    imagPart μ (ofReal μ a + Complex.I • ofReal μ b) = b := by
  apply Lp.ext
  filter_upwards [imagPart_ae μ (ofReal μ a + Complex.I • ofReal μ b),
    Lp.coeFn_add (ofReal μ a) (Complex.I • ofReal μ b),
    Lp.coeFn_smul Complex.I (ofReal μ b), ofReal_ae μ a, ofReal_ae μ b]
    with x hi ha hs hea heb
  simp only [hi, ha, hs, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hea, heb,
    Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, one_mul, zero_mul, zero_add]

/-- Genuine real-part cancellation for the actual real L² inclusion. -/
theorem realPart_ofReal (a : Lp ℝ 2 μ) : realPart μ (ofReal μ a) = a := by
  simpa only [map_zero, smul_zero, add_zero] using realPart_pair μ a 0

/-- The actual real L² inclusion has zero imaginary L² component. -/
theorem imagPart_ofReal (a : Lp ℝ 2 μ) : imagPart μ (ofReal μ a) = 0 := by
  simpa only [map_zero, smul_zero, add_zero] using imagPart_pair μ a 0

variable [SFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (hc : HeatLaplaceResolvent.OrbitContinuous μ p hp hn hmass hsym r C hu)
local notation "R" => HeatLaplaceResolvent.operator μ p hp hn hmass hsym r C hu hc

/-- Literal bounded real-linear extension using both actual original L² components. -/
def extendedReal : Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ :=
  (ofReal μ).comp ((R).comp (realPart μ)) +
    Complex.I • (ofReal μ).comp ((R).comp (imagPart μ))

/-- The extension's exact real/imaginary construction formula. -/
theorem extendedReal_apply (f : Lp ℂ 2 μ) :
    extendedReal μ p hp hn hmass hsym r C hu hc f =
      ofReal μ (R (realPart μ f)) + Complex.I • ofReal μ (R (imagPart μ f)) := rfl

/-- The literal extension is genuinely complex linear, not only real linear. -/
theorem extendedReal_smul (c : ℂ) (f : Lp ℂ 2 μ) :
    extendedReal μ p hp hn hmass hsym r C hu hc (c • f) =
      c • extendedReal μ p hp hn hmass hsym r C hu hc f := by
  rw [extendedReal_apply, realPart_smul, imagPart_smul, map_sub, map_add,
    map_smul, map_smul, map_smul, map_smul, pair_smul, extendedReal_apply]

/-- Exact norm splitting proves contraction from the two genuine original real contractions. -/
theorem norm_extendedReal_le (f : Lp ℂ 2 μ) :
    ‖extendedReal μ p hp hn hmass hsym r C hu hc f‖ ≤ ‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    _ = ‖R (realPart μ f)‖ ^ 2 + ‖R (imagPart μ f)‖ ^ 2 := by
      rw [extendedReal_apply, norm_sq_pair]
    _ ≤ ‖realPart μ f‖ ^ 2 + ‖imagPart μ f‖ ^ 2 := by
      apply add_le_add
      · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
          (HeatLaplaceResolvent.norm_value_le μ p hp hn hmass hsym r C hu _)
      · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
          (HeatLaplaceResolvent.norm_value_le μ p hp hn hmass hsym r C hu _)
    _ = _ := (norm_sq_split μ f).symm

/-- The actual original heat resolvent extended to a genuine complex-linear bounded L² operator. -/
def operator : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ where
  toFun := extendedReal μ p hp hn hmass hsym r C hu hc
  map_add' := map_add (extendedReal μ p hp hn hmass hsym r C hu hc)
  map_smul' := extendedReal_smul μ p hp hn hmass hsym r C hu hc
  cont := (extendedReal μ p hp hn hmass hsym r C hu hc).continuous

/-- Exact construction formula for the genuine complex-linear operator. -/
theorem operator_apply (f : Lp ℂ 2 μ) :
    operator μ p hp hn hmass hsym r C hu hc f =
      ofReal μ (R (realPart μ f)) + Complex.I • ofReal μ (R (imagPart μ f)) := rfl

/-- The genuine complex extension contracts every original complex L² vector. -/
theorem norm_operator_apply_le (f : Lp ℂ 2 μ) :
    ‖operator μ p hp hn hmass hsym r C hu hc f‖ ≤ ‖f‖ :=
  norm_extendedReal_le μ p hp hn hmass hsym r C hu hc f

/-- Its complex operator norm is at most one. -/
theorem norm_operator_le : ‖operator μ p hp hn hmass hsym r C hu hc‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  simpa only [one_mul] using norm_operator_apply_le μ p hp hn hmass hsym r C hu hc f

/-- Exact complex pairing formula for the actual extended resolvent. -/
theorem inner_operator_left (f g : Lp ℂ 2 μ) :
    inner ℂ (operator μ p hp hn hmass hsym r C hu hc f) g =
      ((inner ℝ (R (realPart μ f)) (realPart μ g) +
        inner ℝ (R (imagPart μ f)) (imagPart μ g) : ℝ) : ℂ) +
      Complex.I * ((inner ℝ (R (realPart μ f)) (imagPart μ g) -
        inner ℝ (R (imagPart μ f)) (realPart μ g) : ℝ) : ℂ) := by
  have he := inner_pair μ (R (realPart μ f)) (R (imagPart μ f))
    (realPart μ g) (imagPart μ g)
  rw [← decomposition μ g] at he
  exact he

/-- Actual complex selfadjoint pairing follows from the original actual real resolvent symmetry. -/
theorem inner_operator (f g : Lp ℂ 2 μ) :
    inner ℂ (operator μ p hp hn hmass hsym r C hu hc f) g =
      inner ℂ f (operator μ p hp hn hmass hsym r C hu hc g) := by
  rw [inner_operator_left]
  have he := inner_pair μ (realPart μ f) (imagPart μ f)
    (R (realPart μ g)) (R (imagPart μ g))
  rw [← decomposition μ f] at he
  rw [operator_apply, he]
  simp only [HeatLaplaceResolvent.inner_operator μ p hp hn hmass hsym r C hu hc]

/-- Selfadjointness holds for the actual bounded complex resolvent. -/
theorem isSelfAdjoint_operator :
    IsSelfAdjoint (operator μ p hp hn hmass hsym r C hu hc) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (inner_operator μ p hp hn hmass hsym r C hu hc)

/-- The real part of the actual resolvent quadratic pairing is the sum of the original two forms. -/
theorem re_inner_operator (f : Lp ℂ 2 μ) :
    (inner ℂ (operator μ p hp hn hmass hsym r C hu hc f) f).re =
      inner ℝ (R (realPart μ f)) (realPart μ f) +
        inner ℝ (R (imagPart μ f)) (imagPart μ f) := by
  rw [inner_operator_left]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]

/-- Compatibility with the original actual real resolvent on its genuine L² inclusion. -/
theorem operator_ofReal (f : Lp ℝ 2 μ) :
    operator μ p hp hn hmass hsym r C hu hc (ofReal μ f) = ofReal μ (R f) := by
  rw [operator_apply, realPart_ofReal, imagPart_ofReal, map_zero, map_zero,
    smul_zero, add_zero]

/-- Recovering the real component of the complex resolvent yields the original real resolvent. -/
theorem realPart_operator (f : Lp ℂ 2 μ) :
    realPart μ (operator μ p hp hn hmass hsym r C hu hc f) = R (realPart μ f) := by
  rw [operator_apply, realPart_pair]

/-- Recovering the imaginary component yields the original real resolvent on that component. -/
theorem imagPart_operator (f : Lp ℂ 2 μ) :
    imagPart μ (operator μ p hp hn hmass hsym r C hu hc f) = R (imagPart μ f) := by
  rw [operator_apply, imagPart_pair]

variable (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
  Integrable (fun z ↦ p s x z * p t z y) μ ∧
    (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
include hCK

/-- Positivity is inherited from the two proved actual real quadratic forms. -/
theorem isPositive_operator :
    (operator μ p hp hn hmass hsym r C hu hc).IsPositive := by
  constructor
  · exact inner_operator μ p hp hn hmass hsym r C hu hc
  · intro f
    change 0 ≤ (inner ℂ (operator μ p hp hn hmass hsym r C hu hc f) f).re
    rw [re_inner_operator]
    apply add_nonneg
    · rw [real_inner_comm]
      exact HeatLaplaceResolvent.inner_operator_nonneg μ p hp hn hmass hsym r C hu hCK hc _
    · rw [real_inner_comm]
      exact HeatLaplaceResolvent.inner_operator_nonneg μ p hp hn hmass hsym r C hu hCK hc _

/-- Injectivity of the actual original real resolvent is retained by its complex extension. -/
theorem injective_operator :
    Function.Injective (operator μ p hp hn hmass hsym r C hu hc) := by
  intro f g hfg
  have hr := congrArg (realPart μ) hfg
  have hi := congrArg (imagPart μ) hfg
  rw [realPart_operator, realPart_operator] at hr
  rw [imagPart_operator, imagPart_operator] at hi
  have hre := HeatLaplaceResolvent.injective_operator μ p hp hn hmass hsym r C hu hCK hc hr
  have him := HeatLaplaceResolvent.injective_operator μ p hp hn hmass hsym r C hu hCK hc hi
  rw [decomposition μ f, decomposition μ g, hre, him]

/-- Actual finite scalar spectral measure of the proved bounded complex resolvent. -/
def spectralMeasure (f : Lp ℂ 2 μ) : Measure ℝ :=
  PAM.SelfAdjointSpectralMeasure.measure (operator μ p hp hn hmass hsym r C hu hc)
    (isSelfAdjoint_operator μ p hp hn hmass hsym r C hu hc) f

omit hCK in
/-- The actual resolvent scalar spectral measure has precisely the original complex L² mass. -/
theorem spectralMeasure_univ (f : Lp ℂ 2 μ) :
    spectralMeasure μ p hp hn hmass hsym r C hu hc f Set.univ = ENNReal.ofReal (‖f‖ ^ 2) :=
  PAM.SelfAdjointSpectralMeasure.measure_univ (operator μ p hp hn hmass hsym r C hu hc)
    (isSelfAdjoint_operator μ p hp hn hmass hsym r C hu hc) f

end BCCK.HeatResolventComplexification

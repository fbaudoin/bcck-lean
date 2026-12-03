module

public import BCCK.HeatL2Operator
public import BCCK.L2TestDensity
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Actual heat-kernel symmetry and composition on original L²

Mixed kernel integrability is derived from genuine original L² norms, row mass
and symmetry. Literal CK identities then supply composition; equality extends
from the proved dense integrable class to all original L² inputs.
-/

@[expose] public section
open MeasureTheory
open scoped ENNReal
noncomputable section

namespace BCCK.HeatL2Semigroup

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (K : X → X → ℝ) (hK : Measurable (Function.uncurry K))
  (hn : ∀ x y, 0 ≤ K x y) (hmass : ∀ x, (∫ y, K x y ∂μ) = 1)
  (hsym : ∀ x y, K x y = K y x)

include hK hn hmass hsym
/-- Original L² functions have genuinely integrable mixed kernel pairings on μ×μ. -/
theorem integrable_pair (f g : Lp ℝ 2 μ) :
    Integrable (fun q : X × X ↦ f q.1 * K q.1 q.2 * g q.2) (μ.prod μ) := by
  have hl₀ := (HeatL2Operator.integrable_square_kernel μ K hK hn hmass hsym f).swap
  have hl : Integrable (fun q : X × X ↦ K q.1 q.2 * f q.1 ^ 2) (μ.prod μ) := by
    apply hl₀.congr
    filter_upwards with q
    change K q.2 q.1 * f q.1 ^ 2 = K q.1 q.2 * f q.1 ^ 2
    rw [hsym q.2 q.1]
  have hr := HeatL2Operator.integrable_square_kernel μ K hK hn hmass hsym g
  have hm : Measurable (fun q : X × X ↦ f q.1 * K q.1 q.2 * g q.2) :=
    (((Lp.stronglyMeasurable f).measurable.comp measurable_fst).mul hK).mul
      ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)
  apply (hl.add hr).mono' hm.aestronglyMeasurable
  filter_upwards with q
  have hab : |f q.1| * |g q.2| ≤ f q.1 ^ 2 + g q.2 ^ 2 := by
    nlinarith [sq_nonneg (|f q.1| - |g q.2|), sq_abs (f q.1), sq_abs (g q.2),
      mul_nonneg (abs_nonneg (f q.1)) (abs_nonneg (g q.2))]
  calc
    ‖f q.1 * K q.1 q.2 * g q.2‖ = K q.1 q.2 * (|f q.1| * |g q.2|) := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hn q.1 q.2)]
      ring
    _ ≤ K q.1 q.2 * (f q.1 ^ 2 + g q.2 ^ 2) :=
      mul_le_mul_of_nonneg_left hab (hn q.1 q.2)
    _ = _ := mul_add _ _ _

/-- Actual mixed-integrability and Fubini prove symmetry of the literal heat action. -/
theorem integral_action_pair (f g : Lp ℝ 2 μ) :
    (∫ x, f x * HeatL2Operator.action μ K g x ∂μ) =
      ∫ y, HeatL2Operator.action μ K f y * g y ∂μ := by
  calc
    _ = ∫ x, ∫ y, f x * K x y * g y ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [HeatL2Operator.action, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      ring
    _ = ∫ y, ∫ x, f x * K x y * g y ∂μ ∂μ :=
      integral_integral_swap (f := fun x y ↦ f x * K x y * g y)
        (integrable_pair μ K hK hn hmass hsym f g)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [HeatL2Operator.action, ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with x
      rw [hsym x y]
      ring

variable (B : ℝ) (hupper : ∀ x y, K x y ≤ B)
include B hupper

/-- The actual constructed original L² operator has the literal symmetric Hilbert pairing. -/
theorem inner_operator (f g : Lp ℝ 2 μ) :
    inner ℝ (HeatL2Operator.operator μ K hK hn hmass B hupper hsym f) g =
      inner ℝ f (HeatL2Operator.operator μ K hK hn hmass B hupper hsym g) := by
  rw [PAM.L2Pairing.inner_eq_integral_mul, PAM.L2Pairing.inner_eq_integral_mul]
  calc
    _ = ∫ y, HeatL2Operator.action μ K f y * g y ∂μ := by
      apply integral_congr_ae
      filter_upwards [HeatL2Operator.operator_ae μ K hK hn hmass B hupper hsym f] with y hy
      rw [hy]
    _ = ∫ x, f x * HeatL2Operator.action μ K g x ∂μ :=
      (integral_action_pair μ K hK hn hmass hsym f g).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [HeatL2Operator.operator_ae μ K hK hn hmass B hupper hsym g] with x hx
      rw [hx]

/-- Selfadjointness is proved for the actual bounded heat operator, not imposed on a generator. -/
theorem isSelfAdjoint_operator :
    IsSelfAdjoint (HeatL2Operator.operator μ K hK hn hmass B hupper hsym) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (inner_operator μ K hK hn hmass hsym B hupper)

end BCCK.HeatL2Semigroup

namespace BCCK.HeatL2Semigroup

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)
  (hsym : ∀ t x y, p t x y = p t y x)

/-- The actual real composition integrand, with no stochastic or formal kernel substitution. -/
def compositionTriple (s t : ℝ) (f : Lp ℝ 2 μ) (q : X × (X × X)) : ℝ :=
  p s q.1 q.2.1 * p t q.2.1 q.2.2 * f q.2.2

include hp hn hmass hsym
/-- Dense integrable L² tests give genuine global triple-integrability for heat composition. -/
theorem integrable_compositionTriple (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (f : Lp ℝ 2 μ) (hf : Integrable (f : X → ℝ) μ) :
    Integrable (compositionTriple μ p s t f) (μ.prod (μ.prod μ)) := by
  let A : X × (X × X) → ℝ := fun q ↦ p s q.1 q.2.1 * p t q.2.1 q.2.2 * |f q.2.2|
  have hm : Measurable A :=
    ((hp.comp (measurable_const.prodMk
      (measurable_fst.prodMk measurable_snd.fst))).mul
      (hp.comp (measurable_const.prodMk
        (measurable_snd.fst.prodMk measurable_snd.snd)))).mul
      ((measurable_norm.comp (Lp.stronglyMeasurable f).measurable).comp measurable_snd.snd)
  have hG : Measurable (fun q : X × X ↦ p t q.1 q.2 * |f q.2|) :=
    (hp.comp (measurable_const.prodMk measurable_id)).mul
      ((measurable_norm.comp (Lp.stronglyMeasurable f).measurable).comp measurable_snd)
  have he : (∫⁻ q, ENNReal.ofReal (A q) ∂μ.prod (μ.prod μ)) =
      ∫⁻ z, ENNReal.ofReal |f z| ∂μ := by
    calc
      _ = ∫⁻ q : X × X, ∫⁻ x, ENNReal.ofReal (A (x, q)) ∂μ ∂μ.prod μ :=
        lintegral_prod_symm _ hm.ennreal_ofReal.aemeasurable
      _ = ∫⁻ q : X × X, ENNReal.ofReal (p t q.1 q.2 * |f q.2|) ∂μ.prod μ := by
        apply lintegral_congr
        intro q
        simp_rw [A, mul_assoc, ENNReal.ofReal_mul (hn s hs _ _)]
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          HeatL2Operator.lintegral_kernel_column μ (p s) (hn s hs) (hmass s hs) (hsym s),
          one_mul]
      _ = ∫⁻ z, ∫⁻ y, ENNReal.ofReal (p t y z * |f z|) ∂μ ∂μ :=
        lintegral_prod_symm _ hG.ennreal_ofReal.aemeasurable
      _ = _ := by
        apply lintegral_congr
        intro z
        simp_rw [ENNReal.ofReal_mul (hn t ht _ z)]
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          HeatL2Operator.lintegral_kernel_column μ (p t) (hn t ht) (hmass t ht) (hsym t),
          one_mul]
  have hAi : Integrable A (μ.prod (μ.prod μ)) := by
    apply (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun q ↦ mul_nonneg
        (mul_nonneg (hn s hs q.1 q.2.1) (hn t ht q.2.1 q.2.2)) (abs_nonneg _)))).mp
    rw [he, ← ofReal_integral_eq_lintegral_ofReal hf.abs
      (Filter.Eventually.of_forall (fun z ↦ abs_nonneg (f z)))]
    exact ENNReal.ofReal_ne_top
  have hR : Measurable (compositionTriple μ p s t f) :=
    ((hp.comp (measurable_const.prodMk
      (measurable_fst.prodMk measurable_snd.fst))).mul
      (hp.comp (measurable_const.prodMk
        (measurable_snd.fst.prodMk measurable_snd.snd)))).mul
      ((Lp.stronglyMeasurable f).measurable.comp measurable_snd.snd)
  apply hAi.mono' hR.aestronglyMeasurable
  filter_upwards with q
  rw [compositionTriple, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (hn s hs q.1 q.2.1), abs_of_nonneg (hn t ht q.2.1 q.2.2)]

variable (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
  Integrable (fun z ↦ p s x z * p t z y) μ ∧
    (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
include hCK

/-- Literal CK and justified Fubini compose the actual raw heat integrals on the dense class. -/
theorem action_composition_ae (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (f : Lp ℝ 2 μ) (hf : Integrable (f : X → ℝ) μ) :
    (fun x ↦ ∫ y, p s x y * (∫ z, p t y z * f z ∂μ) ∂μ) =ᵐ[μ]
      (fun x ↦ ∫ z, p (s + t) x z * f z ∂μ) := by
  have hR := integrable_compositionTriple μ p hp hn hmass hsym s t hs ht f hf
  filter_upwards [hR.prod_right_ae] with x hx
  calc
    _ = ∫ y, ∫ z, p s x y * p t y z * f z ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards with y
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      ring
    _ = ∫ z, ∫ y, p s x y * p t y z * f z ∂μ ∂μ :=
      integral_integral_swap (f := fun y z ↦ p s x y * p t y z * f z) hx
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with z
      rw [integral_mul_const, (hCK s hs t ht x z).2]

variable (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
include r C hu

/-- The constructed L² operators compose correctly on the actual dense integrable class. -/
theorem atTime_comp_integrable (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (f : Lp ℝ 2 μ) (hf : Integrable (f : X → ℝ) μ) :
    HeatL2Operator.atTime μ p hp hn hmass hsym r C hu s hs
        (HeatL2Operator.atTime μ p hp hn hmass hsym r C hu t ht f) =
      HeatL2Operator.atTime μ p hp hn hmass hsym r C hu (s + t) (add_pos hs ht) f := by
  apply Lp.ext
  have hg := HeatL2Operator.atTime_ae μ p hp hn hmass hsym r C hu t ht f
  filter_upwards [HeatL2Operator.atTime_ae μ p hp hn hmass hsym r C hu s hs
      (HeatL2Operator.atTime μ p hp hn hmass hsym r C hu t ht f),
    HeatL2Operator.atTime_ae μ p hp hn hmass hsym r C hu (s + t) (add_pos hs ht) f,
    action_composition_ae μ p hp hn hmass hsym hCK s t hs ht f hf] with x hx hsum hcomp
  rw [hx, hsum, ← hcomp]
  apply integral_congr_ae
  filter_upwards [hg] with y hy
  rw [hy]

/-- Density and actual boundedness extend literal heat composition to every original L² input. -/
theorem atTime_comp (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    (HeatL2Operator.atTime μ p hp hn hmass hsym r C hu s hs).comp
        (HeatL2Operator.atTime μ p hp hn hmass hsym r C hu t ht) =
      HeatL2Operator.atTime μ p hp hn hmass hsym r C hu (s + t) (add_pos hs ht) := by
  let S := HeatL2Operator.atTime μ p hp hn hmass hsym r C hu s hs
  let T := HeatL2Operator.atTime μ p hp hn hmass hsym r C hu t ht
  let U := HeatL2Operator.atTime μ p hp hn hmass hsym r C hu (s + t) (add_pos hs ht)
  have hc : IsClosed {f : Lp ℝ 2 μ | S (T f) = U f} :=
    isClosed_eq (S.continuous.comp T.continuous) U.continuous
  have hsub : {f : Lp ℝ 2 μ | Integrable (f : X → ℝ) μ} ⊆
      {f : Lp ℝ 2 μ | S (T f) = U f} := by
    intro f hf
    exact atTime_comp_integrable μ p hp hn hmass hsym hCK r C hu s t hs ht f hf
  have hall := closure_minimal hsub hc
  rw [(L2TestDensity.dense_integrable μ).closure_eq] at hall
  apply ContinuousLinearMap.ext
  intro f
  exact hall (Set.mem_univ f)

end BCCK.HeatL2Semigroup

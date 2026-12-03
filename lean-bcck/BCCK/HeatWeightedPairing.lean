module

public import BCCK.HeatL1Gamma

/-! # Genuine spatial L² pairings of original weighted heat integrals

Joint kernel representatives and the actual L¹-time/L²-space norm bound give
absolute scalar product integrability against each L² test. Fubini is applied
to those pairings; point evaluation on L² is never used as a continuous map.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace BCCK.HeatWeightedPairing
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (hc : HeatLaplaceResolvent.OrbitContinuous μ p hp hn hmass hsym r C hu)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)



/-- The literal signed original weighted heat-integral representative. -/
def density (γ : ℝ) (f : Lp ℝ 2 μ) (t : ℝ) (x : X) : ℝ :=
  t ^ (γ - 1) * ∫ y, p t x y * f y ∂μ

include hp in
/-- The original signed weighted heat field has a jointly measurable representative. -/
theorem measurable_density (γ : ℝ) (f : Lp ℝ 2 μ) :
    Measurable (fun q : ℝ × X ↦ density μ p γ f q.1 q.2) := by
  have hm : Measurable (fun q : (ℝ × X) × X ↦ p q.1.1 q.1.2 q.2 * f q.2) :=
    (hp.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).mul
        ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)
  exact (measurable_fst.pow_const _).mul hm.stronglyMeasurable.integral_prod_right'.measurable

/-- Each positive-time density is the actual original weighted L² vector almost everywhere. -/
theorem coeFn_weightedHeat (γ : ℝ) (f : Lp ℝ 2 μ) (t : ℝ) (ht : 0 < t) :
    (OriginalInverseReal.weightedHeat μ p hp hn hmass hsym r C hu γ f t : X → ℝ) =ᵐ[μ]
      density μ p γ f t := by
  have hrow : (HeatL2Decay.evolution μ p hp hn hmass hsym r C hu t f : X → ℝ) =ᵐ[μ]
      (fun x ↦ ∫ y, p t x y * f y ∂μ) := by
    rw [HeatL2Decay.evolution_of_pos μ p hp hn hmass hsym r C hu ht]
    exact HeatL2Operator.atTime_ae μ p hp hn hmass hsym r C hu t ht f
  filter_upwards [Lp.coeFn_smul (t ^ (γ - 1))
    (HeatL2Decay.evolution μ p hp hn hmass hsym r C hu t f), hrow] with x hsmul hrow
  change (t ^ (γ - 1) • HeatL2Decay.evolution μ p hp hn hmass hsym r C hu t f) x = _
  rw [hsmul, Pi.smul_apply, smul_eq_mul, hrow]
  rfl

/-- Genuine norm integrability proves absolute time/spatial integrability of every L² pairing. -/
theorem integrable_density_pair (γ : ℝ) (f g : Lp ℝ 2 μ)
    (hf : IntegrableOn (OriginalInverseReal.weightedHeat μ p hp hn hmass hsym r C hu γ f)
      (Ioi 0)) :
    Integrable (fun q : ℝ × X ↦ density μ p γ f q.1 q.2 * g q.2)
      ((volume.restrict (Ioi 0)).prod μ) := by
  have hF := (measurable_density μ p hp γ f).mul
    ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)
  have he : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      (fun x ↦ density μ p γ f t x * g x) =ᵐ[μ]
        (fun x ↦ OriginalInverseReal.weightedHeat μ p hp hn hmass hsym r C hu γ f t x * g x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (coeFn_weightedHeat μ p hp hn hmass hsym r C hu γ f t ht).symm.mul ae_eq_rfl
  apply (integrable_prod_iff hF.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [he] with t ht
    exact (PAM.L2Pairing.integrable_mul _ g).congr ht.symm
  · apply (hf.norm.mul_const ‖g‖).mono' hF.aestronglyMeasurable.norm.integral_prod_right'
    filter_upwards [he] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ ↦ norm_nonneg _))]
    calc
      _ = ∫ x, ‖OriginalInverseReal.weightedHeat
          μ p hp hn hmass hsym r C hu γ f t x * g x‖ ∂μ :=
        integral_congr_ae (ht.fun_comp fun a : ℝ ↦ ‖a‖)
      _ ≤ _ := SpectralInverseMultiplication.integral_norm_mul_le μ _ _

/-- Genuine scalar Fubini identifies every original Bochner heat integral through L² pairings. -/
theorem inner_integral (γ : ℝ) (f g : Lp ℝ 2 μ)
    (hf : IntegrableOn (OriginalInverseReal.weightedHeat μ p hp hn hmass hsym r C hu γ f)
      (Ioi 0)) :
    inner ℝ g (∫ t in Ioi (0 : ℝ),
      OriginalInverseReal.weightedHeat μ p hp hn hmass hsym r C hu γ f t) =
        ∫ x, g x * (∫ t in Ioi (0 : ℝ), density μ p γ f t x) ∂μ := by
  have hi := (innerSL ℝ g).integral_comp_comm hf
  simp only [innerSL_apply_apply] at hi
  rw [← hi]
  calc
    _ = ∫ t in Ioi (0 : ℝ), ∫ x, density μ p γ f t x * g x ∂μ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      dsimp only
      rw [PAM.L2Pairing.inner_eq_integral_mul]
      apply integral_congr_ae
      filter_upwards [coeFn_weightedHeat μ p hp hn hmass hsym r C hu γ f t ht] with x hx
      rw [hx, mul_comm]
    _ = ∫ x, (∫ t in Ioi (0 : ℝ), density μ p γ f t x * g x) ∂μ :=
      integral_integral_swap (integrable_density_pair μ p hp hn hmass hsym r C hu γ f g hf)
    _ = _ := by simp only [integral_mul_const, mul_comm]

end BCCK.HeatWeightedPairing

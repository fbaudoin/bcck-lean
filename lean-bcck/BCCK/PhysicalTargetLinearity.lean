module
public import BCCK.FiniteAdaptedTarget

/-! # Actual physical target identities transfer to the original stochastic integrals -/
@[expose] public section
open MeasureTheory Filter
open scoped NNReal
noncomputable section
namespace BCCK.PhysicalTargetLinearity

variable {Y H Ω : Type*} [MeasurableSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
  (ν : Measure Y)
  (J : Lp H 2 (PAM.HilbertStepEnergy.timeMeasure.prod P) →ₗᵢ[ℝ] Lp ℝ 2 ν)
  (v w a b c : GivenChronologicalCreation.Target D)

local notation "I" => GivenChronologicalCreation.integral D basis

/-- Checking an exact decomposition in the actual physical product yields the same original Itô decomposition. -/
theorem integral_sub_eq_add_three
    (he : ∀ᵐ q ∂ν, (J v.val) q - (J w.val) q =
        (J a.val) q + (J b.val) q + (J c.val) q) :
    (fun ω ↦ I v ω - I w ω) =ᵐ[P] (fun ω ↦ I a ω + I b ω + I c ω) := by
  apply FiniteAdaptedTarget.integral_sub_eq_add_three D basis v w a b c
  apply J.injective
  rw [map_sub,map_add,map_add]
  apply Lp.ext
  filter_upwards [he,Lp.coeFn_sub (J v.val) (J w.val),Lp.coeFn_add (J a.val) (J b.val),
    Lp.coeFn_add (J a.val + J b.val) (J c.val)] with z hz h₀ h₁ h₂
  exact h₀.trans (hz.trans ((congrArg (fun x : ℝ ↦ x + (J c.val) z) h₁).symm.trans h₂.symm))

/-- The same original terminal integral follows from equality of its actual product target. -/
theorem integral_ae_of_eq
    (he : J v.val =ᵐ[ν] J w.val) : I v =ᵐ[P] I w := by
  have h : v = w := Subtype.ext (J.injective (Lp.ext he))
  rw [h]

end BCCK.PhysicalTargetLinearity

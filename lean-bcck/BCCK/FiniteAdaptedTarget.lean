module
public import BCCK.AdaptedSkorohod

/-! # Genuine finite-window target coordinates and linearity on the original noise -/
@[expose] public section
open MeasureTheory Filter Set
open scoped NNReal
noncomputable section
set_option quotPrecheck false
namespace BCCK.FiniteAdaptedTarget
variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H)) (T : ℝ≥0)
  (u : ℝ≥0 → Ω → H)
  (hu : StronglyMeasurable (fun q : ℝ × Ω ↦ u q.1.toNNReal q.2))
  (ha : ∀ᵐ r ∂volume.restrict (Ioc (0 : ℝ) (T : ℝ)),
    AEStronglyMeasurable[D.filtration r.toNNReal] (u r.toNNReal) P)
  (hL : MemLp (fun q : ℝ × Ω ↦ u q.1.toNNReal q.2) 2
      ((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod P))

local notation "W" => GivenFiniteAdaptedIntegral.cutoff u T
local notation "WM" => GivenFiniteAdaptedIntegral.stronglyMeasurable_cutoff u T hu
local notation "WA" => GivenFiniteAdaptedIntegral.adapted_cutoff D u T ha
local notation "WL" => GivenFiniteAdaptedIntegral.memLp_cutoff D u T hL
local notation "ν" => PAM.HilbertStepEnergy.timeMeasure.prod P

/-- The actual original predictable target of a finite adapted integrand. -/
def target : GivenChronologicalCreation.Target D :=
  AdaptedSkorohod.target D basis W WM WA WL T

/-- The actual target has the literal original cutoff representative. -/
theorem target_ae :
    (target D basis T u hu ha hL).val =ᵐ[ν]
      ((Ioc (0 : ℝ≥0) T ×ˢ (univ : Set Ω)).indicator (Function.uncurry u)) :=
  (AdaptedSkorohod.target_eq_product D basis W WM WA WL T) ▸
    AdaptedSkorohod.finite_product_ae D u T hL

/-- The actual finite process at its horizon equals the original target integral a.e. -/
theorem process_ae :
    GivenFiniteAdaptedIntegral.process D basis u T hu ha hL T =ᵐ[P]
      GivenChronologicalCreation.integral D basis (target D basis T u hu ha hL) :=
  AdaptedSkorohod.process_ae D basis W WM WA WL T

/-- Literal equality of original target representatives gives linearity of their stochastic integrals. -/
theorem integral_sub_eq_add_three
    (v w a b c : GivenChronologicalCreation.Target D)
    (h : v.val - w.val = a.val+b.val+c.val) :
    (fun ω ↦ GivenChronologicalCreation.integral D basis v ω -
      GivenChronologicalCreation.integral D basis w ω) =ᵐ[P]
    (fun ω ↦ GivenChronologicalCreation.integral D basis a ω +
      GivenChronologicalCreation.integral D basis b ω +
      GivenChronologicalCreation.integral D basis c ω) := by
  have he : v-w = a+b+c := Subtype.ext h
  let I := GivenChronologicalCreation.integral D basis
  have hp := congrArg I he
  rw [map_sub,map_add,map_add] at hp
  filter_upwards [Lp.coeFn_sub (I v) (I w), Lp.coeFn_add (I a) (I b),
    Lp.coeFn_add (I a + I b) (I c)] with ω h1 h2 h3
  change (I v) ω - (I w) ω = (I a) ω + (I b) ω + (I c) ω
  exact h1.symm.trans ((congrArg (fun x : Lp ℝ 2 P ↦ x ω) hp).trans
    (h3.trans (congrArg (fun t : ℝ ↦ t + (I c) ω) h2)))

end BCCK.FiniteAdaptedTarget

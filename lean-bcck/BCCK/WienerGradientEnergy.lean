module
public import BCCK.WienerTailSymmetry
public import BCCK.FiniteWienerClosability

/-! # Exact original chaos-gradient energy on genuine symmetric source kernels

The full-space retained-slot energy contains the literal tail average.
The actual symmetric source kernels are fixed by that proved tail average;
only on this genuine domain is the raw n! tensor energy asserted.
-/

@[expose] public section
open MeasureTheory UniformSpace
open scoped TensorProduct Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.WienerGradientEnergy
open PAM.OrderedWienerTensor
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "T" => TemporalNoise.Space H
local notation "F" => WienerChaosGradient.firstSlot D basis
local notation "Q" => WienerTailSymmetry.rightAverage T

/-- The actual all-tensor integral pairs the literal symmetric tail projections. -/
theorem inner_integral (n : ℕ) (f g : HilbertPower T n) :
    inner ℝ (MultipleWienerIntegral.integral D basis n f)
      (MultipleWienerIntegral.integral D basis n g) =
      (n.factorial : ℝ) * inner ℝ (average T n f) (average T n g) := by
  change inner ℝ (HilbertWienerTransport.integral D basis n
    (HilbertSymmetrization.projection T n f))
    (HilbertWienerTransport.integral D basis n (HilbertSymmetrization.projection T n g)) = _
  rw [HilbertWienerTransport.inner_integral]
  rfl

/-- The genuine retained-slot pairing on all completed tensors keeps the ACTUAL tail average. -/
theorem inner_firstSlot (n : ℕ) (f g : HilbertPower T (n + 1)) :
    inner ℝ (F n f) (F n g) = (n.factorial : ℝ) * inner ℝ (Q n f) (Q n g) := by
  have hpure (h : Fin (n + 1) → T) (y : HilbertPower T (n + 1)) :
      inner ℝ (F n (pureHilbert T h)) (F n y) =
        (n.factorial : ℝ) * inner ℝ (Q n (pureHilbert T h)) (Q n y) := by
    have he := continuousLinearMap_ext_pure T
      ((innerSL ℝ (F n (pureHilbert T h))).comp (F n))
      (((n.factorial : ℝ) • innerSL ℝ (Q n (pureHilbert T h))).comp (Q n)) (fun k ↦ by
        change inner ℝ (F n (pureHilbert T h)) (F n (pureHilbert T k)) =
          (n.factorial : ℝ) * inner ℝ (Q n (pureHilbert T h)) (Q n (pureHilbert T k))
        rw [WienerChaosGradient.inner_firstSlot_pure, inner_integral,
          WienerTailSymmetry.rightAverage_pure, WienerTailSymmetry.rightAverage_pure,
          Completion.inner_coe, TensorProduct.inner_tmul]
        ring)
    exact congrArg (fun L ↦ L y) he
  have he := continuousLinearMap_ext_pure T
    ((innerSL ℝ (F n g)).comp (F n))
    (((n.factorial : ℝ) • innerSL ℝ (Q n g)).comp (Q n)) (fun h ↦ by
      change inner ℝ (F n g) (F n (pureHilbert T h)) =
        (n.factorial : ℝ) * inner ℝ (Q n g) (Q n (pureHilbert T h))
      calc
        _ = inner ℝ (F n (pureHilbert T h)) (F n g) := real_inner_comm _ _
        _ = _ := hpure h g
        _ = _ := congrArg (fun z : ℝ ↦ (n.factorial : ℝ) * z) (real_inner_comm _ _))
  calc
    _ = inner ℝ (F n g) (F n f) := real_inner_comm _ _
    _ = (n.factorial : ℝ) * inner ℝ (Q n g) (Q n f) := congrArg (fun L ↦ L f) he
    _ = _ := congrArg (fun z : ℝ ↦ (n.factorial : ℝ) * z) (real_inner_comm _ _)

/-- Full completed tensors have the exact averaged-tail energy, with no false injectivity claim. -/
theorem norm_firstSlot_sq (n : ℕ) (f : HilbertPower T (n + 1)) :
    ‖F n f‖ ^ 2 = (n.factorial : ℝ) * ‖Q n f‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using inner_firstSlot D basis n f f

/-- Genuine full symmetric source kernels have exact retained-slot factorial energy. -/
theorem norm_firstSlot_symmetric_sq (n : ℕ) (f : SymmetricPower T (n + 1)) :
    ‖F n f‖ ^ 2 = (n.factorial : ℝ) * ‖f‖ ^ 2 := by
  rw [norm_firstSlot_sq, WienerTailSymmetry.rightAverage_symmetric,
    (WienerTailSymmetry.split T n).norm_map]
  rfl

/-- The actual gradient component has EXACT source degree times factorial energy. -/
theorem norm_component_sq (n : ℕ) (f : SymmetricPower T (n + 1)) :
    ‖WienerChaosGradient.component D basis n f‖ ^ 2 =
      ((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) * ‖f‖ ^ 2 := by
  change ‖(n + 1 : ℝ) • F n f‖ ^ 2 = _
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_firstSlot_symmetric_sq]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

/-- Polarization gives the actual completed-kernel component pairing with exact normalization. -/
theorem inner_component (n : ℕ) (f g : SymmetricPower T (n + 1)) :
    inner ℝ (WienerChaosGradient.component D basis n f)
      (WienerChaosGradient.component D basis n g) =
      ((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) * inner ℝ f g :=
  PAM.OrderedWienerMultiple.inner_of_norm_sq (WienerChaosGradient.component D basis n)
    (((n + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ)) (norm_component_sq D basis n) f g

/-- The actual degree-one component is isometric on ALL completed symmetric kernels. -/
theorem inner_component_zero (f g : SymmetricPower T 1) :
    inner ℝ (WienerChaosGradient.component D basis 0 f)
      (WienerChaosGradient.component D basis 0 g) = inner ℝ f g := by
  simpa only [zero_add, Nat.cast_one, Nat.factorial_one, one_mul] using
    inner_component D basis 0 f g

end BCCK.WienerGradientEnergy

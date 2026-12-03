module

public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import PAM.L2Pairing

/-! # Actual bounded continuous multipliers on the original real L²

The genuine L∞ class acts through the proved Holder module action. Norm control,
actual product representatives and symmetric pairings require no finite measure.
These are collar multipliers, not an identification of a Dirichlet part domain.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical BoundedContinuousFunction
noncomputable section
namespace BCCK.L2BoundedMultiplier
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) (g : X →ᵇ ℝ)

theorem memLp : MemLp (g : X → ℝ) ∞ μ :=
  memLp_top_of_bound g.continuous.aestronglyMeasurable ‖g‖
    (Eventually.of_forall g.norm_coe_le_norm)

def coefficient : Lp ℝ ∞ μ := (memLp μ g).toLp g

theorem coefficient_ae : (coefficient μ g : X → ℝ) =ᵐ[μ] g := (memLp μ g).coeFn_toLp

theorem norm_coefficient_le : ‖coefficient μ g‖ ≤ ‖g‖ := by
  rw [coefficient, Lp.norm_toLp]
  have hh : eLpNorm (g : X → ℝ) ∞ μ ≤ ENNReal.ofReal ‖g‖ := by
    rw [eLpNorm_exponent_top g.continuous.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall g.norm_coe_le_norm)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq
    (ENNReal.toReal_ofReal (norm_nonneg _))

def linearMap : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ where
  toFun u := coefficient μ g • u
  map_add' u v := Lp.add_smul (coefficient μ g) u v
  map_smul' a u := by
    simp only [RingHom.id_apply]
    exact (Lp.smul_comm a (coefficient μ g) u).symm

theorem linearMap_ae (u : Lp ℝ 2 μ) :
    (linearMap μ g u : X → ℝ) =ᵐ[μ] fun x ↦ g x * u x := by
  filter_upwards [Lp.coeFn_lpSMul (r := 2) (coefficient μ g) u, coefficient_ae μ g] with x hx hg
  change (coefficient μ g • u : Lp ℝ 2 μ) x = _
  rw [hx, Pi.smul_apply', hg, smul_eq_mul]

theorem norm_linearMap_le (u : Lp ℝ 2 μ) : ‖linearMap μ g u‖ ≤ ‖g‖ * ‖u‖ :=
  (Lp.norm_smul_le (r := 2) (coefficient μ g) u).trans
    (mul_le_mul_of_nonneg_right (norm_coefficient_le μ g) (norm_nonneg _))

def operator : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (linearMap μ g).mkContinuous ‖g‖ (norm_linearMap_le μ g)

theorem operator_ae (u : Lp ℝ 2 μ) :
    (operator μ g u : X → ℝ) =ᵐ[μ] fun x ↦ g x * u x := linearMap_ae μ g u

theorem norm_operator_le : ‖operator μ g‖ ≤ ‖g‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) (norm_linearMap_le μ g)

theorem inner_comm (u v : Lp ℝ 2 μ) :
    inner ℝ (operator μ g u) v = inner ℝ u (operator μ g v) := by
  rw [PAM.L2Pairing.inner_eq_integral_mul, PAM.L2Pairing.inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [operator_ae μ g u, operator_ae μ g v] with x hx hy
  rw [hx, hy]
  ring

end BCCK.L2BoundedMultiplier

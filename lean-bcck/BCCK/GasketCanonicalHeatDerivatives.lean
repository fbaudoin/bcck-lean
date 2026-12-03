module

public import BCCK.GasketCanonicalHeat
public import BCCK.HeatKernelSecondDerivative

/-! # First and second time derivatives of the canonical gasket heat kernel -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketCanonicalHeatDerivatives
open GasketDilationSpace GasketDimensions GasketNormalizedMeasure GasketCanonicalHeat

local instance : SigmaFinite normalized := sigmaFinite

local notation "μ" => normalized
local notation "r" => (hausdorff/walk)
local notation "p" => GasketCanonicalHeat.kernel
local notation "H" => Lp ℝ 2 μ
local notation "S" => GasketCanonicalSemigroup.semigroup
local notation "T" => GasketHeatKernel.Semigroup.operator GasketCanonicalSemigroup.semigroup
local notation "hp" => GasketCanonicalHeat.measurable_kernel
local notation "hn" => GasketCanonicalHeat.nonnegative_kernel
local notation "hm" => GasketCanonicalHeat.integral_one
local notation "hSym" => GasketCanonicalHeat.symmetric_kernel
local notation "hCK" => (fun s hs t ht x y ↦ GasketCanonicalHeat.chapman_kolmogorov s t hs ht x y)

variable (C : ℝ) (hu : ∀ t > 0, ∀ x y : Space, p t x y ≤ C * t^(-r))

/-- Reconstructing the operator from the literal kernel gives the canonical operator. -/
theorem evolution_eq_canonical (t : ℝ) :
    HeatL2Decay.evolution μ p hp hn hm hSym r C hu t = T t.toNNReal := by
  by_cases ht : 0 < t
  · rw [HeatL2Decay.evolution_of_pos μ p hp hn hm hSym r C hu ht]
    apply ContinuousLinearMap.ext
    intro f
    refine Lp.ext ?_
    exact (HeatL2Operator.atTime_ae μ p hp hn hm hSym r C hu t ht f).trans
      (GasketHeatKernel.operator_ae S t ht f).symm
  · rw [HeatL2Decay.evolution, dite_eq_right ht, Real.toNNReal_of_nonpos (le_of_not_gt ht)]
    exact (S).zero.symm

theorem orbitContinuous : HeatLaplaceResolvent.OrbitContinuous μ p hp hn hm hSym r C hu := by
  intro f
  have he (t : ℝ≥0) : HeatL2Decay.evolution μ p hp hn hm hSym r C hu (t:ℝ) f = T t f := by
    rw [evolution_eq_canonical C hu, Real.toNNReal_coe]
  simpa only [he] using (S).continuous_orbit f

local notation "hc" => orbitContinuous C hu
local notation "row" => HeatRows.row μ p hp hSym hCK
local notation "D" => HeatRowGenerator.rowDerivative μ p hp hn hm hSym r C hu hc hCK
local notation "g" => ClosedFormResolvent.generator GasketEnergyHilbert.inclusion
  GasketRegularDirichletForm.dense_inclusion

/-- The literal positive-time kernel rows and their strong derivatives
are in the graph of the original closed-form generator. -/
theorem generator_row (t : ℝ) (ht : 0 < t) (x : Space) :
    (row t ht x, D t ht x) ∈ (g).graph := by
  have hd := HeatRowGenerator.hasRightDerivative_row μ p hp hn hm hSym r C hu hc hCK t ht x
  change HasDerivWithinAt (fun a : ℝ ↦ HeatL2Decay.evolution μ p hp hn hm hSym r C hu a
    (row t ht x)) (D t ht x) (Ici 0) 0 at hd
  simp only [evolution_eq_canonical C hu] at hd
  exact (ClosedFormResolvent.weak_graph GasketEnergyHilbert.inclusion
    GasketRegularDirichletForm.dense_inclusion _ _).mpr (((S).associated _ _).mp hd)

include hu in
/-- The original row generator has the literal pointwise kernel derivative as its a.e. value. -/
theorem generator_row_ae (t : ℝ) (ht : 0 < t) (x : Space) :
    ∃ u : (g).domain, (u : H) = row t ht x ∧
      (g u : Space → ℝ) =ᵐ[μ] (fun y ↦ deriv (fun a : ℝ ↦ p a x y) t) := by
  obtain ⟨u, hu', hval⟩ := (LinearPMap.mem_graph_iff _).mp (generator_row C hu t ht x)
  refine ⟨u,hu',?_⟩
  rw [hval]
  exact HeatRowGenerator.rowDerivative_ae μ p hp hn hm hSym r C hu hc hCK t ht x

/-- At every pair of gasket points, the positive-time heat curve has both
ordinary derivatives, with uniform bounds in the two spatial variables. -/
theorem uniform_derivatives :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ t > 0, ∀ x y : Space,
      DifferentiableAt ℝ (fun s : ℝ ↦ p s x y) t ∧
      DifferentiableAt ℝ (fun a : ℝ ↦ deriv (fun s : ℝ ↦ p s x y) a) t ∧
      |deriv (fun s : ℝ ↦ p s x y) t| ≤ A*t^(-r-1) ∧
      |deriv (fun a : ℝ ↦ deriv (fun s : ℝ ↦ p s x y) a) t| ≤ B*t^(-r-2) := by
  obtain ⟨C,hC,hu⟩ := uniform_upper_bound
  simp only [neg_div] at hu
  let A := HeatKernelDerivativeBounds.coefficient r C
  let B := 16 * (max C 0 + 1) * 2^r
  refine ⟨A,B,HeatKernelDerivativeBounds.coefficient_pos _ _,by dsimp [B]; positivity,?_⟩
  intro t ht x y
  have h1 := HeatKernelTimeDerivative.hasDerivAt_kernel μ p hp hn hm hSym r C hu (orbitContinuous C hu) hCK
    (t/4) (by linarith) x y t (by linarith)
  have h2 := HeatKernelSecondDerivative.hasDerivAt_deriv_kernel μ p hp hn hm hSym r C hu (orbitContinuous C hu) hCK
    (t/2) (t/2) (half_pos ht) (half_pos ht) x y
  rw [add_halves] at h2
  refine ⟨h1.differentiableAt,h2.differentiableAt,?_,?_⟩
  · rw [show -r-1 = -1-r by ring]
    exact HeatKernelDerivativeBounds.derivative_power_bound μ p hp hn hm hSym r C hu (orbitContinuous C hu) hCK t ht x y
  · rw [show -r-2 = -2-r by ring]
    exact HeatKernelSecondDerivative.second_derivative_power_bound μ p hp hn hm hSym r C hu (orbitContinuous C hu) hCK t ht x y

end BCCK.GasketCanonicalHeatDerivatives

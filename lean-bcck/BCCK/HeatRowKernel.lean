module
public import BCCK.DominatedKernelNormalContraction
public import BCCK.DominatedTransitionEnergy
public import Mathlib.Probability.Kernel.WithDensity
/-! # Original heat-row transition measures and genuine signed operator comparison

The original measurable nonnegative mass-one symmetric heat rows define an
actual measurable kernel on the unchanged spatial measure. Its joint transition
marginals and exact L² pairings are derived. Domination of any actual finite
kernel then controls full heat energy by twice the smaller kernel energy for
ALL signed L² data, without finite spatial volume or point evaluation.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal InnerProductSpace
noncomputable section
namespace BCCK.HeatRowKernel
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (K : X → X → ℝ) (hK : Measurable (Function.uncurry K))
  (hn : ∀ x y, 0 ≤ K x y) (hmass : ∀ x, (∫ y, K x y ∂μ) = 1)

/-- The literal original heat rows as an actual measurable kernel. -/
def kernel : Kernel X X := (Kernel.const X μ).withDensity (fun x y ↦ ENNReal.ofReal (K x y))

include hK in
/-- The actual kernel retains the original row measure, not an arbitrary extension. -/
theorem kernel_apply (x : X) : kernel μ K x = HeatL2Operator.rowMeasure μ K x := by
  rw [kernel,Kernel.withDensity_apply _ hK.ennreal_ofReal]
  rfl

include hK hn hmass in
/-- The original row mass gives a genuine probability transition kernel. -/
theorem isMarkovKernel : IsMarkovKernel (kernel μ K) where
  isProbabilityMeasure x := by
    rw [kernel_apply μ K hK]
    exact HeatL2Operator.row_probability μ K hn hmass x


instance : IsSFiniteKernel (kernel μ K) :=
  Kernel.IsSFiniteKernel.withDensity (Kernel.const X μ) (fun _ _ ↦ ENNReal.ofReal_ne_top)

include hK hn hmass in
/-- The original transition rows have mass at most one. -/
theorem mass_le (x : X) : kernel μ K x univ ≤ 1 := by
  let _ := isMarkovKernel μ K hK hn hmass
  exact (measure_univ : kernel μ K x univ = 1).le

variable (hsym : ∀ x y, K x y = K y x) (bound : ℝ) (hupper : ∀ x y, K x y ≤ bound)
local notation "η" => kernel μ K
local notation "selfdom" => fun x ↦ le_of_eq (kernel_apply μ K hK x)
local notation "mass" => mass_le μ K hK hn hmass
local notation "PT" => HeatL2Operator.operator μ K hK hn hmass bound hupper hsym

/-- True original L² quadratic pairing equals the integrable joint-measure cross integral. -/
theorem inner_eq_cross (f : Lp ℝ 2 μ) :
    inner ℝ f (PT f) = ∫ q, f q.1 * f q.2 ∂(μ ⊗ₘ η) := by
  rw [PAM.L2Pairing.inner_eq_integral_mul,
    Measure.integral_compProd (NormalContractionEnergy.integrable_cross μ (μ ⊗ₘ η)
      (DominatedKernelMarginals.fst_le μ η mass)
      (DominatedKernelMarginals.snd_le μ η K hK hn hmass hsym selfdom) (Lp.memLp f))]
  simp only [integral_const_mul]
  apply integral_congr_ae
  filter_upwards [HeatL2Operator.operator_ae μ K hK hn hmass bound hupper hsym f] with x hx
  rw [kernel_apply μ K hK x,HeatL2Operator.integral_rowMeasure μ K hK hn,hx]
  rfl

/-- The actual original heat energy is exactly its joint-transition energy. -/
theorem energy_eq (f : Lp ℝ 2 μ) :
    inner ℝ f f - inner ℝ f (PT f) = NormalContractionEnergy.energy μ (μ ⊗ₘ η) f := by
  rw [inner_eq_cross μ K hK hn hmass hsym bound hupper]
  unfold NormalContractionEnergy.energy
  congr 1
  rw [PAM.L2Pairing.inner_eq_integral_mul]
  exact integral_congr_ae (Eventually.of_forall (fun x ↦ by ring))

variable (κ : Kernel X X) [IsFiniteKernel κ]
  (hdom : ∀ x, κ x ≤ HeatL2Operator.rowMeasure μ K x) (hκmass : ∀ x, κ x univ ≤ 1)

include hK hdom in
/-- Literal row domination derives domination of the actual joint transition measures. -/
theorem joint_le : μ ⊗ₘ κ ≤ μ ⊗ₘ η := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.compProd_apply hA,Measure.compProd_apply hA]
  apply lintegral_mono
  intro x
  dsimp only
  rw [kernel_apply μ K hK x]
  exact hdom x _

/-- Full original heat energy is at most twice dominated-kernel energy for signed L² data. -/
theorem signed_operator_energy_le (f : Lp ℝ 2 μ) :
    inner ℝ f f - inner ℝ f (PT f) ≤ 2 * (inner ℝ f f - inner ℝ f
      (DominatedKernelL2.operator μ K κ bound hupper hdom hκmass hK hn hmass hsym f)) := by
  rw [energy_eq μ K hK hn hmass hsym bound hupper,
    DominatedKernelNormalContraction.energy_eq μ K κ bound hupper hdom hκmass hK hn hmass hsym]
  exact DominatedTransitionEnergy.signed_energy_le μ (μ ⊗ₘ η) (μ ⊗ₘ κ)
    (DominatedKernelMarginals.fst_le μ η mass)
    (DominatedKernelMarginals.snd_le μ η K hK hn hmass hsym selfdom)
    (joint_le μ K hK κ hdom) (Lp.memLp f)
end BCCK.HeatRowKernel

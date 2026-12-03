module
public import BCCK.GasketFormDilation
public import BCCK.GasketHeatKernel

/-! # Exact operator and pointwise heat dilation on the original normalized gasket -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal InnerProductSpace BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketHeatDilation
open GasketDilationSpace GasketNormalizedMeasure GasketFormDilation

local notation "μ" => normalized
local notation "H" => Lp ℝ (2:ℝ≥0∞) normalized
local notation "j" => GasketEnergyHilbert.inclusion
local instance : Measure.IsOpenPosMeasure μ := GasketInfiniteEnergyDomain.openPos

variable (S : GasketHeatKernel.Semigroup)

abbrev realOperator := SourceSemigroupKernelSymmetry.extend S.operator

abbrev resolvent := SymmetricSemigroupResolvent.operator S.operator S.continuous_orbit S.contraction

theorem resolvent_injective : Function.Injective (resolvent S) :=
  SymmetricSemigroupResolvent.injective_operator S.operator S.continuous_orbit S.contraction
    S.symmetric S.add S.zero

/-- The actual partial generator built from the original semigroup's Laplace resolvent. -/
abbrev generator : H →ₗ.[ℝ] H :=
  SymmetricResolventOperator.operator (resolvent S) (resolvent_injective S)

theorem derivative_iff_graph (f a : H) :
    HasDerivWithinAt (fun t : ℝ ↦ realOperator S t f) a (Ici 0) 0 ↔
      (f,a) ∈ (generator S).graph :=
  (SemigroupGeneratorGraph.rightDerivative_iff_resolvent S.operator S.continuous_orbit
    S.contraction S.add S.zero f a).trans
      (SymmetricResolventOperator.mem_graph_iff (resolvent S) (resolvent_injective S) (f,a)).symm

theorem generator_associated (f a : H) :
    (f,a) ∈ (generator S).graph ↔ ClosedFormAssociation.WeakGraph j f a :=
  (derivative_iff_graph S f a).symm.trans (S.associated f a)

theorem dense_generator : Dense ((generator S).domain : Set H) :=
  SymmetricResolventOperator.dense_domain (resolvent S) (resolvent_injective S)
    (SymmetricSemigroupResolvent.inner_operator S.operator S.continuous_orbit S.contraction S.symmetric)

private theorem realOperator_zero : realOperator S 0 = ContinuousLinearMap.id ℝ H := by
  simpa only [SourceSemigroupKernelSymmetry.extend, Real.toNNReal_zero] using S.zero

/-- The original (L^2) operators intertwine with the exact time factor (5^{-n}). -/
theorem operator_dilation (n : ℤ) (t : ℝ) (ht : 0 ≤ t) :
    (realOperator S t).comp (isometry n).toContinuousLinearMap =
      (isometry n).toContinuousLinearMap.comp (realOperator S ((5:ℝ)^(-n)*t)) := by
  have hc : 0 < (5:ℝ)^(-n) := zpow_pos (by norm_num) _
  exact FormHeatDilation.intertwining j (isometryEquiv n) (formEquiv n) ((5:ℝ)^(-n))
    (ambient_formEquiv n) (energy_formEquiv n) hc (realOperator S)
    (SourceSemigroupKernelSymmetry.extend_comp S.operator S.add)
    (generator S) (derivative_iff_graph S)
    (SourceSemigroupKernelSymmetry.continuous_extend S.operator S.continuous_orbit)
    (realOperator_zero S) (dense_generator S) (generator_associated S) t ht

/-- Integer space dilation of the literal kernel at its original fixed left time. -/
theorem kernel_dilation_at (n : ℤ) (t : ℝ) (ht : 0 < t) (x y : Space) :
    GasketHeatKernel.kernel S t (dilation n x) (dilation n y) =
      (3:ℝ)^(-n) * GasketHeatKernel.kernel S ((5:ℝ)^(-n)*t) x y := by
  have hS : Continuous ((dilation n).symm : Space → Space) := by
    have he : ((dilation n).symm : Space → Space) = dilation (-n) :=
      funext (symm_dilation n)
    rw [he]
    exact (GasketInfinitePaths.lipschitz_dilation (-n)).continuous
  have hc : 0 < (5:ℝ)^(-n) := zpow_pos (by norm_num) _
  have h := PointwiseHeatScaling.kernel_scaling μ (dilation n) ((3:ℝ)^n) (mass_pos n)
    (dilation_measure n) hS (GasketHeatKernel.kernel S) (GasketHeatKernel.measurable_kernel S)
    (GasketHeatKernel.symmetric_kernel S)
    (fun s hs t ht ↦ GasketHeatKernel.chapman_kolmogorov S s t hs ht)
    (GasketHeatKernel.continuous_slice S) (realOperator S) (GasketHeatKernel.operator_ae S)
    ((5:ℝ)^(-n)) hc (fun a ha ↦ operator_dilation S n a ha.le) t ht x y
  simpa only [zpow_neg] using h

/-- Exact source identity at every positive time, every ordered pair, and every integer. -/
theorem kernel_dilation (n : ℤ) (t : ℝ) (ht : 0 < t) (x y : Space) :
    GasketHeatKernel.kernel S ((5:ℝ)^n*t) (dilation n x) (dilation n y) =
      (3:ℝ)^(-n) * GasketHeatKernel.kernel S t x y := by
  have h := kernel_dilation_at S n ((5:ℝ)^n*t)
    (mul_pos (zpow_pos (by norm_num) _) ht) x y
  rw [← mul_assoc, ← zpow_add₀ (by norm_num : (5:ℝ) ≠ 0), neg_add_cancel, zpow_zero, one_mul] at h
  exact h

end BCCK.GasketHeatDilation

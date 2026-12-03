module

public import BCCK.GasketDriverItoAtoms
public import BCCK.GasketUniformizedDrift
public import BCCK.GivenPredictableDirection
public import BCCK.GivenItoVolterraLinear
public import BCCK.GivenTimeVolterraLinear
public import BCCK.FiniteVolterraAffine

/-! # The actual finite gasket equation in the original predictable classes -/

@[expose] public section
open MeasureTheory Set ProbabilityTheory Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace BCCK.GasketSdePredictableFixedPoint

attribute [local irreducible] PAM.GasketFiniteCells.vertices PAM.GasketFiniteCells.cells

open GasketIsonormalDrivers
open GasketUniformizedDrift (meshMass weight fullDegree activeSum)

local notation "ν" => PAM.HilbertStepEnergy.timeMeasure.prod law
abbrev Scalar := lpMeas ℝ ℝ noise.filtration.predictable 2 ν

def coefficient (i j : Vertex) : ℝ :=
  ((5/3:ℝ)^4 / meshMass i) * (weight i j - if i = j then fullDegree i else 0)

def sigma (β : ℝ) (i : Vertex) : ℝ := β / Real.sqrt (meshMass i)

/-- Signed row keeps the original diagonal contribution from the killed corners. -/
def driftRow (i : Vertex) (u : Vertex → ℝ) : ℝ :=
  ((5/3:ℝ)^4 / meshMass i) *
    ((∑ j, weight i j * u j) - fullDegree i * u i)

theorem coefficient_apply (u : Vertex → ℝ) (i : Vertex) :
    driftRow i u = ∑ j, coefficient i j * u j := by
  classical
  unfold driftRow
  simp only [coefficient, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp only [sub_mul, Finset.sum_sub_distrib]
  congr 1
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hij
    exact ite_eq_right (Ne.symm hij)
  · simp

theorem driftRow_eq (u : PAM.GasketFiniteCells.Point → ℝ) (i : Vertex) :
    driftRow i (fun j ↦ u j.val) = GasketSimulationCoefficients.drift u i.val := by
  rw [driftRow, activeSum, GasketSimulationCoefficients.drift,
    GasketSimulationCoefficients.laplacian_diag]
  simp only [fullDegree, meshMass]
  ring

def drift (T : ℝ≥0) : Scalar →L[ℝ] Scalar :=
  GivenTimeVolterraLinear.operator noise T

def directed (i : Vertex) (u : Scalar) : GivenChronologicalCreation.Target noise :=
  GivenPredictableDirection.embed noise (direction i) (orthonormal_direction.norm_eq_one i) u

def stochastic (T : ℝ≥0) (β : ℝ) (i : Vertex) : Scalar →L[ℝ] Scalar :=
  (GivenItoVolterraLinear.operator noise temporalBasis T).comp
    ((sigma β i) • (GivenPredictableDirection.embed noise (direction i)
      (orthonormal_direction.norm_eq_one i)).toContinuousLinearMap)

theorem stochastic_apply (T : ℝ≥0) (β : ℝ) (i : Vertex) (u : Scalar) :
    stochastic T β i u =
      GivenItoVolterra.field noise temporalBasis T (sigma β i • directed i u) := rfl

theorem norm_stochastic_le (T : ℝ≥0) (β : ℝ) (i : Vertex) :
    ‖stochastic T β i‖ ≤ Real.sqrt T * ∑ j, |sigma β j| := by
  classical
  have hb : |sigma β i| ≤ ∑ j, |sigma β j| :=
    Finset.single_le_sum (fun j _ ↦ abs_nonneg (sigma β j)) (Finset.mem_univ i)
  apply (stochastic T β i).opNorm_le_bound (mul_nonneg (Real.sqrt_nonneg _)
    (Finset.sum_nonneg (fun j _ ↦ abs_nonneg (sigma β j))))
  intro u
  rw [stochastic_apply]
  calc
    _ ≤ Real.sqrt T * ‖sigma β i • directed i u‖ :=
      GivenItoVolterra.norm_field noise temporalBasis T _
    _ = Real.sqrt T * |sigma β i| * ‖u‖ := by
      rw [norm_smul, Real.norm_eq_abs, show ‖directed i u‖ = ‖u‖ from
        (GivenPredictableDirection.embed noise (direction i)
          (orthonormal_direction.norm_eq_one i)).norm_map u, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _))
      (norm_nonneg _)

theorem memLp_one (T : ℝ≥0) :
    MemLp (FiniteHorizonScalarProcessL2.clip T (fun _ (_ : Sample) ↦ 1)) 2 ν := by
  apply FiniteHorizonScalarProcessL2.memLp_clip law T _ measurable_const (fun _ ↦ memLp_const _) 1
  intro t ht
  simp

def initial (T : ℝ≥0) : Scalar := by
  refine ⟨(memLp_one T).toLp _, mem_lpMeas_iff_aestronglyMeasurable.mpr ?_⟩
  apply AEStronglyMeasurable.congr _ (memLp_one T).coeFn_toLp.symm
  apply StronglyMeasurable.aestronglyMeasurable
  apply stronglyMeasurable_const.indicator
  rw [show Ioc 0 T ×ˢ (univ : Set Sample) = Prod.fst ⁻¹' Ioc 0 T by ext q; simp]
  exact (PAM.OrderedWienerFirst.measurable_fst_predictable noise.filtration) measurableSet_Ioc

theorem initial_ae (T : ℝ≥0) :
    (initial T).val =ᵐ[ν] FiniteHorizonScalarProcessL2.clip T (fun _ (_ : Sample) ↦ 1) :=
  (memLp_one T).coeFn_toLp

theorem exists_fixed_point (T : ℝ≥0) (β : ℝ)
    (hSmall : (T:ℝ)*(∑ i, ∑ j, |coefficient i j|) +
      Real.sqrt T * (∑ i, |sigma β i|) < 1) :
    ∃ u : Vertex → Scalar, ∀ i, u i = initial T +
      drift T (FiniteVolterraAffine.row coefficient i u) +
      stochastic T β i (u i) := by
  obtain ⟨u, hu⟩ := FiniteVolterraAffine.exists_fixed_point coefficient (drift T) (stochastic T β)
    (fun _ ↦ initial T) T (Real.sqrt T * (∑ i, |sigma β i|)) T.coe_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg (fun j _ ↦ abs_nonneg (sigma β j))))
    (GivenTimeVolterraLinear.norm_operator_le noise T) (norm_stochastic_le T β) hSmall
  exact ⟨u, fun i ↦ by simpa only [FiniteVolterraAffine.row_apply] using hu i⟩

end BCCK.GasketSdePredictableFixedPoint

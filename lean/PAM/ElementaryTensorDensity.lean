module

public import PAM.ElementaryPredictableLp
public import PAM.PredictableTensorRow

/-!
# Arbitrary spatial vectors in elementary predictable rows

The physical coefficient is inserted with its full original graph mass, which
cancels the inverse mass in the existing elementary spatial realization.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal Topology BigOperators

noncomputable section

namespace PAM.ElementaryTensorDensity

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)
variable (a b : ℝ≥0) (hab : a ≤ b) (X : Ω → ℝ)
  (hX : Measurable[SpatialNoiseFiltration.completedNatural N.W N.measurable μ a] X)
  (hXL : MemLp X 2 μ)

/-- A physical coefficient acquires exactly one full graph mass in the intrinsic atom. -/
def rowAtom (x : V) : IntrinsicSimpleIntegral.Atom N where
  left := a
  right := b
  ordered := hab
  site := x
  coefficient := fun ω ↦ G.mass x * X ω
  measurable := hX.const_mul _
  memLp := hXL.const_mul _

/-- A concrete finite presentation for a scalar random row times a finite physical vector. -/
def finiteRowRaw : (V →₀ ℝ) →ₗ[ℝ] IntrinsicSimpleIntegral.Raw N :=
  Finsupp.linearCombination ℝ (fun x ↦ Finsupp.single (rowAtom G N a b hab X hX hXL x) 1)

/-- Exact spatial-field agreement, before any a.e. or covariance-null quotient. -/
theorem field_finiteRowRaw (f : V →₀ ℝ) (t : ℝ≥0) (ω : Ω) :
    ElementarySpatialField.fieldMap G N (finiteRowRaw G N a b hab X hX hXL f) t ω =
      PredictableStep.step a b X t ω • SpatialCovarianceHilbert.embed
        (SpatialCovarianceHilbert.ofGraphNoise G N) f := by
  classical
  induction f using Finsupp.induction_linear with
  | zero =>
    change (0 : SpatialCovarianceHilbert.Hilbert _) = _ •
      SpatialCovarianceHilbert.embed _ (0 : SpatialCovarianceHilbert.Finite _)
    simp
  | add f g hf hg =>
    simp only [map_add, Pi.add_apply, hf, hg]
    exact ((congrArg (fun v ↦ PredictableStep.step a b X t ω • v)
      ((SpatialCovarianceHilbert.embed _).map_add
        (f : SpatialCovarianceHilbert.Finite _) g)).trans (smul_add _ _ _)).symm
  | single x c =>
    simp only [finiteRowRaw, Finsupp.linearCombination_single, map_smul,
      ElementarySpatialField.fieldMap, Finsupp.linearCombination_single,
      one_smul, Pi.smul_apply, ElementarySpatialField.atomField,
      ElementarySpatialField.atomVector, rowAtom]
    conv_rhs =>
      arg 2
      change SpatialCovarianceHilbert.embed _ (SpatialCovarianceHilbert.single _ x c)
    rw [SpatialCovarianceHilbert.embed_single_smul
      (SpatialCovarianceHilbert.ofGraphNoise G N) x c]
    by_cases ht : t ∈ Set.Ioc a b
    · simp only [PredictableStep.step, Set.indicator_of_mem ht, smul_smul]
      congr 1
      calc
        _ = (c * X ω) * (G.mass x * (G.mass x)⁻¹) := by ring
        _ = _ := by
          rw [mul_inv_cancel₀ (show G.mass x ≠ 0 from ne_of_gt (G.mass_pos x)),
            mul_one, mul_comm]
    · simp [PredictableStep.step, ht]

/-- Finite physical rows are actual elementary classes with the original weights. -/
theorem rawMap_finiteRowRaw (f : V →₀ ℝ) :
    letI : IsProbabilityMeasure μ := N.gaussian.isProbabilityMeasure
    ElementaryPredictableLp.rawMap G N (finiteRowRaw G N a b hab X hX hXL f) =
      PredictableTensorRow.row
        (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) a b X hX hXL
        (SpatialCovarianceHilbert.embed (SpatialCovarianceHilbert.ofGraphNoise G N) f) := by
  have := N.gaussian.isProbabilityMeasure
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [ElementaryPredictableLp.rawLp_ae_eq G N
    (finiteRowRaw G N a b hab X hX hXL f),
    PredictableTensorRow.row_ae_eq
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) a b X hX hXL
      (SpatialCovarianceHilbert.embed (SpatialCovarianceHilbert.ofGraphNoise G N) f)]
    with p hp hq
  exact hp.trans ((field_finiteRowRaw G N a b hab X hX hXL f p.1 p.2).trans hq.symm)

include hab in
/-- Every spatial Hilbert vector, with an arbitrary past-measurable L² scalar
coefficient on a finite time interval, belongs to the existing completed image.
Spatial approximations are constructed from density, not assumed as input. -/
theorem row_mem_range (v : SpatialCovarianceHilbert.Hilbert
    (SpatialCovarianceHilbert.ofGraphNoise G N)) :
    letI : IsProbabilityMeasure μ := N.gaussian.isProbabilityMeasure
    PredictableTensorRow.row
      (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) a b X hX hXL v ∈
      Set.range (ElementaryPredictableLp.completed G N) := by
  have := N.gaussian.isProbabilityMeasure
  obtain ⟨f, hf⟩ := SpatialCovarianceHilbert.exists_finite_approximation
    (SpatialCovarianceHilbert.ofGraphNoise G N) v
  apply (ElementaryPredictableLp.isClosed_range G N).mem_of_tendsto
    ((PredictableTensorRow.row _ a b X hX hXL).continuous.tendsto v |>.comp hf)
  apply Filter.Eventually.of_forall
  intro n
  refine ⟨(IntrinsicSimpleIntegral.nullClass N
    (finiteRowRaw G N a b hab X hX hXL (f n)) : IntrinsicSimpleIntegral.Completed N), ?_⟩
  rw [ElementaryPredictableLp.completed_nullClass]
  exact rawMap_finiteRowRaw G N a b hab X hX hXL (f n)

include hab in
/-- Finite elementary presentations approximate the arbitrary spatial tensor
row in product L². No convergence premise on the stochastic outputs is supplied. -/
theorem exists_row_approximation (v : SpatialCovarianceHilbert.Hilbert
    (SpatialCovarianceHilbert.ofGraphNoise G N)) :
    letI : IsProbabilityMeasure μ := N.gaussian.isProbabilityMeasure
    ∃ r : ℕ → IntrinsicSimpleIntegral.Raw N,
      Filter.Tendsto (fun n ↦ ElementaryPredictableLp.rawMap G N (r n)) Filter.atTop
        (𝓝 (PredictableTensorRow.row
          (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) a b X hX hXL v)) := by
  have := N.gaussian.isProbabilityMeasure
  obtain ⟨f, hf⟩ := SpatialCovarianceHilbert.exists_finite_approximation
    (SpatialCovarianceHilbert.ofGraphNoise G N) v
  refine ⟨fun n ↦ finiteRowRaw G N a b hab X hX hXL (f n), ?_⟩
  apply ((PredictableTensorRow.row _ a b X hX hXL).continuous.tendsto v |>.comp hf).congr'
  exact Filter.Eventually.of_forall (fun n ↦
    (rawMap_finiteRowRaw G N a b hab X hX hXL (f n)).symm)

/-- A bounded predictable rectangle times an arbitrary spatial Hilbert vector
has a preimage in the existing covariance-null completion. Equality is product
a.e.; no physical vertexwise representative is asserted. -/
theorem exists_completed_rectangle (a b : ℝ≥0) (hab : a ≤ b) (A : Set Ω)
    (hA : MeasurableSet[
      SpatialNoiseFiltration.completedNatural N.W N.measurable μ a] A)
    (v : SpatialCovarianceHilbert.Hilbert (SpatialCovarianceHilbert.ofGraphNoise G N)) :
    ∃ h : IntrinsicSimpleIntegral.Completed N,
      (ElementaryPredictableLp.completed G N h).val =ᵐ[HilbertStepEnergy.timeMeasure.prod μ]
        (Set.Ioc a b ×ˢ A).indicator (fun _ ↦ v) := by
  have := N.gaussian.isProbabilityMeasure
  let X : Ω → ℝ := A.indicator (fun _ ↦ 1)
  have hXm : Measurable[
      SpatialNoiseFiltration.completedNatural N.W N.measurable μ a] X :=
    measurable_const.indicator hA
  have hXL : MemLp X 2 μ := (memLp_const (1 : ℝ)).indicator
    (((SpatialNoiseFiltration.completedNatural N.W N.measurable μ).le a _ hA).nullMeasurableSet)
  obtain ⟨h, hh⟩ := row_mem_range G N a b hab X hXm hXL v
  refine ⟨h, ?_⟩
  have hr := PredictableTensorRow.row_ae_eq
    (SpatialNoiseFiltration.completedNatural N.W N.measurable μ) a b X hXm hXL v
  rw [← hh] at hr
  filter_upwards [hr] with p hp
  rw [hp]
  by_cases ht : p.1 ∈ Set.Ioc a b <;> by_cases hω : p.2 ∈ A <;>
    simp [X, PredictableStep.step, ht, hω]

end PAM.ElementaryTensorDensity

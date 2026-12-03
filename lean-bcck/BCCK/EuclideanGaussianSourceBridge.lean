module

public import BCCK.EuclideanGaussianStrongLocality
public import BCCK.EuclideanGaussianHunt

/-! # Concrete Euclidean instances of the source kernel and form clauses -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.EuclideanGaussianSourceBridge

open EuclideanGaussianHeat EuclideanGaussianSource EuclideanGaussianClosedForm
open EuclideanGaussianSemigroup EuclideanGaussianPath EuclideanGaussianStrongMarkov

variable (n : ℕ)
local notation "X" => Space n
local notation "μ" => (volume : Measure (Space n))
local notation "H" => Lp ℝ 2 (volume : Measure (Space n))
local notation "p" => sourceKernel n
local notation "S" => semigroup n
local notation "T" => (semigroup n).operator
local notation "Q" => EuclideanGaussianPath.transition n
local notation "L" => EuclideanGaussianPath.law n
local notation "B" => state n
local notation "j" => inclusion n
local notation "E" => energy n
local notation "con" => OriginalHeatContraction.norm_apply_le μ p (continuousOn_sourceKernel n)
  (properties n).nonneg (properties n).mass (fun t _ x y ↦ (properties n).symmetric t x y)
  ((n:ℝ)/2) (upperConstant n) (uniform_upper n) S

/-- The constant one is preserved by the actual transition operator at every lag. -/
theorem conservative (t : ℝ≥0) (x : X) : (∫ _ : X, (1:ℝ) ∂Q t x) = 1 := by
  rw [integral_const, Measure.real, measure_univ]
  simp

/-- At time zero the same Hunt law starts at its specified point. -/
theorem zero_marginal (x : X) : (L x).map (B 0) = Measure.dirac x := by
  rw [row_marginal n, transition_zero n, Kernel.id_apply]

/-- The very same all-start Hunt transition averages preserve the constant one. -/
theorem path_conservative (t : ℝ≥0) (x : X) :
    (∫ a, (fun _ : X ↦ (1:ℝ)) (B t a) ∂L x) = 1 :=
  (EuclideanGaussianHunt.integral_state n t x _ measurable_const).trans (conservative n t x)

/-- The time-zero pointwise transition average agrees with the original spatial identity. -/
theorem zero_association (f : H) :
    (T 0 f : X → ℝ) =ᵐ[μ] (fun y ↦ ∫ a, f (B 0 a) ∂L y) := by
  rw [(semigroup n).zero, ContinuousLinearMap.id_apply]
  exact Filter.Eventually.of_forall (fun y ↦
    (EuclideanGaussianHunt.zero_average n f (Lp.stronglyMeasurable f).measurable y).symm)

/-- At every positive time the original Hunt marginal has the source density
and its state average gives the same associated spatial semigroup. -/
theorem positive_marginal_and_association (t : ℝ≥0) (ht : 0 < t)
    (x : X) (A : Set X) (hA : MeasurableSet A) (f : H) :
    (L x).real (B t ⁻¹' A) = (∫ y in A, p t x y ∂μ) ∧
      Continuous (fun y ↦ ∫ a, f (B t a) ∂L y) ∧
      (T t f : X → ℝ) =ᵐ[μ] (fun y ↦ ∫ a, f (B t a) ∂L y) :=
  ⟨density n t ht x A hA, EuclideanGaussianHunt.proper_association n t ht f⟩

/-- The original semigroup generator is nonpositive on its full graph. -/
theorem generator_nonpos {f a : H} (hf : (f,a) ∈ (semigroup n).generator.graph) :
    inner ℝ f a ≤ 0 :=
  SemigroupGeneratorGraph.inner_nonpos_of_rightDerivative T con (semigroup n).zero (((semigroup n).graph f a).mpr hf)

/-- The source kernel has the literal two-sided exponents (d_h=n), (d_w=2). -/
theorem subgaussian_source :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t > 0, ∀ x y : X,
      c * t ^ (-(n:ℝ)/2) *
        Real.exp (-(C*((dist x y)^(2:ℝ)/t)^(1/((2:ℝ)-1)))) ≤ p t x y ∧
      p t x y ≤ C * t ^ (-(n:ℝ)/2) *
        Real.exp (-(c*((dist x y)^(2:ℝ)/t)^(1/((2:ℝ)-1)))) := by
  obtain ⟨c,C,hc,hC,h⟩ := subgaussian n
  refine ⟨c,C,hc,hC,fun t ht x y ↦ ?_⟩
  simpa only [sourceKernel, PositiveTimeHeat.zeroExtend_of_pos _ ht] using h t ht x y

/-- The completed energy space is a genuine densely embedded positive form. -/
theorem closed_form_properties :
    Function.Injective (j : SpaceOfForm n → H) ∧
      DenseRange (j : SpaceOfForm n → H) ∧
      (∀ u : SpaceOfForm n, 0 ≤ E u u ∧ ‖u‖^2 = ‖j u‖^2 + E u u) := by
  refine ⟨OriginalHeatEnergy.injective_inclusion _ _ _ _ _ _ _ _ _ _,
    ResolventEnergySpace.denseRange_completedInclusion _ _ _ _, fun u ↦ ?_⟩
  exact ⟨ResolventEnergySpace.completedEnergy_nonneg _ _ _ _ u,
    OriginalHeatEnergy.norm_sq _ _ _ _ _ _ _ _ _ _ u⟩

/-- Local compactness, completeness and unboundedness in the actual source metric. -/
theorem source_geometry (hn : 0 < n) :
    LocallyCompactSpace X ∧ CompleteSpace X ∧ ¬ Bornology.IsBounded (univ : Set X) :=
  ⟨inferInstance, (EuclideanSourceGeometry.complete_proper n).1, EuclideanSourceGeometry.unbounded n hn⟩

end BCCK.EuclideanGaussianSourceBridge

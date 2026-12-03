module
public import BCCK.SourceClosedFormAssociation
/-! # Actual shifted-form variational capacity and honest original-form transport

Open-set tests are genuine form vectors whose actual spatial L² representatives
are at least one a.e. on the open set. The outer variational capacity is defined
by open supersets. Monotonicity, its exact open-set value and continuous positive
superlevel bounds are proved directly. An onto same-vector linear isometry
preserves it exactly. Applying the honest original form/heat identification
therefore gives the same actual original variational capacity and the exact
original shifted-energy level bound.

No Choquet property, countable subadditivity, quasi-continuous version, polar
set/hitting correspondence, boundary condition or canonical part theorem is
assumed or asserted here.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace BCCK.FormCapacity
variable {X V : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [NormedAddCommGroup V] [NormedSpace ℝ V]
  (j : V →L[ℝ] Lp ℝ 2 μ)

/-- Open-set variational tests in the genuine shifted-form Hilbert norm. -/
def testCapacity (A : Set X) : ℝ≥0∞ :=
  ⨅ (u : V) (_ : ∀ᵐ x ∂μ.restrict A, 1 ≤ (j u : X → ℝ) x), ENNReal.ofReal (‖u‖^2)

/-- The outer variational quantity defined through actual open supersets. -/
def capacity (A : Set X) : ℝ≥0∞ :=
  ⨅ (U : Set X) (_ : IsOpen U) (_ : A ⊆ U), testCapacity μ j U

omit [TopologicalSpace X] [BorelSpace X] in
/-- Every genuine test bounds the variational quantity by its actual squared form norm. -/
theorem testCapacity_le (A : Set X) (u : V)
    (hu : ∀ᵐ x ∂μ.restrict A, 1 ≤ (j u : X → ℝ) x) :
    testCapacity μ j A ≤ ENNReal.ofReal (‖u‖^2) :=
  iInf_le_of_le u (iInf_le_of_le hu le_rfl)

omit [TopologicalSpace X] [BorelSpace X] in
/-- Enlarging the test set can only increase its variational cost. -/
theorem testCapacity_mono {A B : Set X} (hAB : A ⊆ B) :
    testCapacity μ j A ≤ testCapacity μ j B := by
  apply le_iInf
  intro u
  apply le_iInf
  intro hu
  exact testCapacity_le μ j A u (ae_restrict_of_ae_restrict_of_subset hAB hu)

omit [BorelSpace X] in
/-- An actual test on an open set bounds its outer variational capacity. -/
theorem capacity_le (U : Set X) (hU : IsOpen U) (u : V)
    (hu : ∀ᵐ x ∂μ.restrict U, 1 ≤ (j u : X → ℝ) x) :
    capacity μ j U ≤ ENNReal.ofReal (‖u‖^2) :=
  iInf_le_of_le U (iInf_le_of_le hU (iInf_le_of_le (Subset.rfl) (testCapacity_le μ j U u hu)))

omit [BorelSpace X] in
/-- The open-superset outer variational capacity is monotone. -/
theorem capacity_mono {A B : Set X} (hAB : A ⊆ B) :
    capacity μ j A ≤ capacity μ j B := by
  apply le_iInf
  intro U
  apply le_iInf
  intro hU
  apply le_iInf
  intro hB
  exact iInf_le_of_le U (iInf_le_of_le hU (iInf_le_of_le (hAB.trans hB) le_rfl))

omit [BorelSpace X] in
/-- The empty set has zero variational capacity. -/
theorem capacity_empty : capacity μ j ∅ = 0 := by
  apply le_antisymm _ zero_le
  have hz := capacity_le μ j ∅ isOpen_empty (0 : V) (by simp)
  simpa only [norm_zero,zero_pow (by decide : 2 ≠ 0),ENNReal.ofReal_zero] using hz

/-- A continuous genuine form representative gives the exact inverse-square positive-level bound. -/
theorem positive_level_bound (u : V) (f : X → ℝ) (hf : Continuous f)
    (he : (j u : X → ℝ) =ᵐ[μ] f) (ε : ℝ) (hε : 0 < ε) :
    capacity μ j {x | ε < f x} ≤ ENNReal.ofReal (‖u‖^2 / ε^2) := by
  have hU : IsOpen {x | ε < f x} := isOpen_lt continuous_const hf
  have ht : ∀ᵐ x ∂μ.restrict {x | ε < f x},
      1 ≤ (j (ε⁻¹ • u) : X → ℝ) x := by
    filter_upwards [ae_restrict_of_ae he,ae_restrict_mem hU.measurableSet,
      ae_restrict_of_ae (Lp.coeFn_smul ε⁻¹ (j u))] with x hx hmem hsm
    rw [map_smul]
    rw [hsm]
    change 1 ≤ ε⁻¹ * (j u : X → ℝ) x
    rw [hx]
    exact (one_le_inv_mul₀ hε).mpr hmem.le
  have hb := capacity_le μ j _ hU (ε⁻¹ • u) ht
  convert hb using 1
  rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hε]
  congr 1
  field_simp
omit [BorelSpace X] in
/-- On an open set, the outer construction equals the original open-set test infimum. -/
theorem capacity_open (A : Set X) (hA : IsOpen A) :
    capacity μ j A = testCapacity μ j A := by
  apply le_antisymm
  · exact iInf_le_of_le A (iInf_le_of_le hA (iInf_le_of_le Subset.rfl le_rfl))
  · apply le_iInf
    intro U
    apply le_iInf
    intro _hU
    apply le_iInf
    intro hAU
    exact testCapacity_mono μ j hAU

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  (k : W →L[ℝ] Lp ℝ 2 μ) (L : V →ₗᵢ[ℝ] W)
  (hs : Function.Surjective L) (he : ∀ u, k (L u) = j u)

include hs he in
omit [TopologicalSpace X] [BorelSpace X] in
/-- An onto isometry with the same genuine L² values preserves every test infimum. -/
theorem testCapacity_identification (A : Set X) :
    testCapacity μ j A = testCapacity μ k A := by
  apply le_antisymm
  · apply le_iInf
    intro w
    apply le_iInf
    intro hw
    obtain ⟨u,rfl⟩ := hs w
    have ht : ∀ᵐ x ∂μ.restrict A, 1 ≤ (j u : X → ℝ) x := by simpa only [he] using hw
    exact (testCapacity_le μ j A u ht).trans_eq (by rw [L.norm_map])
  · apply le_iInf
    intro u
    apply le_iInf
    intro hu
    have ht : ∀ᵐ x ∂μ.restrict A, 1 ≤ (k (L u) : X → ℝ) x := by rwa [he]
    exact (testCapacity_le μ k A (L u) ht).trans_eq (by rw [L.norm_map])

include hs he in
omit [BorelSpace X] in
/-- The same-vector, same-form-norm identification preserves the outer capacity exactly. -/
theorem capacity_identification (A : Set X) : capacity μ j A = capacity μ k A := by
  unfold capacity
  congr 3
  funext U
  rw [testCapacity_identification μ j k L hs he]
end BCCK.FormCapacity

namespace BCCK.OriginalFormCapacity
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t > 0, ∀ x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  (s : SourceHeatKernelProperties.SemigroupData μ p)
local notation "F" => OriginalHeatEnergy.Space μ p hp hn hmass hsym r C hu s
local notation "j" => OriginalHeatEnergy.inclusion μ p hp hn hmass hsym r C hu s
local notation "E" => OriginalHeatEnergy.energy μ p hp hn hmass hsym r C hu s

/-- The variational capacity of the actual original completed heat energy. -/
def capacity (A : Set X) : ℝ≥0∞ := FormCapacity.capacity μ j A

/-- A continuous genuine form representative gives the exact inverse-square positive-level bound. -/
theorem positive_level_bound (u : F) (f : X → ℝ) (hf : Continuous f)
    (he : (j u : X → ℝ) =ᵐ[μ] f) (ε : ℝ) (hε : 0 < ε) :
    capacity μ p hp hn hmass hsym r C hu s {x | ε < f x} ≤
      ENNReal.ofReal ((‖j u‖^2 + E u u) / ε^2) := by
  have h := FormCapacity.positive_level_bound μ j u f hf he ε hε
  rw [OriginalHeatEnergy.norm_sq] at h
  exact h

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (ι : V →L[ℝ] Lp ℝ 2 μ) (hι : Function.Injective ι)
  (hassoc : ∀ f a : Lp ℝ 2 μ, (f,a) ∈ s.generator.graph ↔
    ClosedFormAssociation.WeakGraph ι f a)
include hι hassoc in
/-- Honest weak association identifies the actual heat and original named-form capacities. -/
theorem capacity_eq_given (A : Set X) :
    capacity μ p hp hn hmass hsym r C hu s A = FormCapacity.capacity μ ι A :=
  FormCapacity.capacity_identification μ j ι
    (SourceClosedFormAssociation.identification μ p hp hn hmass hsym r C hu s ι hassoc)
    (SourceClosedFormAssociation.surjective_identification μ p hp hn hmass hsym r C hu s ι hι hassoc)
    (SourceClosedFormAssociation.identification_ambient μ p hp hn hmass hsym r C hu s ι hassoc) A
end BCCK.OriginalFormCapacity

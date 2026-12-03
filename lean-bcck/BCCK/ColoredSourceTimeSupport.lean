module
public import BCCK.ColoredSourceTimeSections
/-! # Genuine global support of original colored lift potential sections

The actual deterministic row support implies zero randomized sections outside
the chronological interval. Canonical product Fubini joins this with the proved
interior identity, retaining the original source coupling at every chaos order.
-/
@[expose] public section
open MeasureTheory UniformSpace
open scoped ENNReal TensorProduct
noncomputable section
namespace BCCK.GivenSpatialLiftSupport
variable {X H Ω : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (J : H →ₗᵢ[ℝ] Lp ℝ 2 μ) [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P) {ι : Type*}
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "ν" => PAM.HilbertStepEnergy.timeMeasure

/-- Original randomized lift sections vanish wherever their actual deterministic row is zero. -/
theorem lift_zero_of_row (n : ℕ) (K : GivenChronologicalCreation.Kernel D basis (n+1))
    (S : NNReal → Prop)
    (hr : ∀ᵐ t ∂ν, S t → GivenChronologicalRows.row D basis n K t = 0) :
    ∀ᵐ t ∂ν, S t → ∀ᵐ z ∂μ,
      (GivenSpatialTimeSections.lift μ J D basis n K (t,z) : Ω → ℝ) =ᵐ[P]
      (fun _ ↦ 0) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have h := GivenSpatialTimeSections.lift_sections μ J D basis n K
  have hz := Measure.ae_ae_of_ae_prod (Lp.coeFn_zero ℝ 2 (μ.prod P))
  filter_upwards [h,hr] with t ht hr
  intro hs
  have he := congrArg (IsometricRandomization.Original.product μ J D basis n) (hr hs)
  rw [map_zero] at he
  filter_upwards [ht,hz] with z ht hz
  filter_upwards [ht,hz] with ω ht hz
  exact ht.trans ((congrArg (fun f : Lp ℝ 2 (μ.prod P) ↦ f (z,ω)) he).trans hz)
end BCCK.GivenSpatialLiftSupport

namespace BCCK.ColoredSourceTimeSections
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2 * γ < r) (hC : 0 ≤ C)
  (hD : 0 < 1 + 2 * γ - r)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (β : ℝ)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p k.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ
    (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p k.measurable)))

local notation "J" => RieszSobolev.realization μ γ p k.measurable

local notation "ν" => PAM.HilbertStepEnergy.timeMeasure

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
set_option maxHeartbeats 800000 in
/-- Actual source lift sample sections vanish outside the strict chronological interval. -/
theorem source_zero_outside (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    ∀ᵐ (t : NNReal) ∂ν, ¬(0 < t ∧ (t : ℝ) < T) → ∀ᵐ z ∂μ,
      (source_field μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n T hT x (t,z)
        : Ω → ℝ) =ᵐ[P] (fun _ ↦ 0) := by
  let K := ColoredHeatSignedRows.actualKernel μ p k.measurable k.nonneg k.mass
    k.symmetric k.chapman r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n T hT x
  let helper := GivenSpatialLiftSupport.lift_zero_of_row μ J D basis n
  simp (config := {instances := true}) only [ColoredRandomizedPrior.realInner_eq] at K helper ⊢
  have h := helper K (fun t ↦ ¬(0 < t ∧ (t : ℝ) < T))
  have hz := ColoredHeatSignedRows.row_zero_outside_nn μ p k.measurable k.nonneg k.mass
    k.symmetric k.chapman r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n T hT x
  simp (config := {instances := true}) only
    [source_field,K,ColoredRandomizedPrior.realInner_eq] at h hz ⊢
  set_option backward.isDefEq.respectTransparency true in
    set_option backward.isDefEq.respectTransparency.types true in
      with_reducible exact h hz

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
set_option maxHeartbeats 800000 in
/-- The original zero sample-class statement holds for product-a.e. time and position. -/
theorem source_zero_product_outside (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    ∀ᵐ q ∂(ν).prod μ, ¬(0 < q.1 ∧ (q.1 : ℝ) < T) →
      (source_field μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n T hT x q
        : Ω → ℝ) =ᵐ[P] (fun _ ↦ 0) := by
  let : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let S : Set (NNReal × X) := {q | ¬(0 < q.1 ∧ (q.1 : ℝ) < T)}
  have hS : MeasurableSet S := ((measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt (NNReal.continuous_coe.measurable.comp measurable_fst)
      measurable_const)).compl
  have h := source_zero_outside μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis n T hT x
  apply NestedSectionsOnProduct.of_iterated ν μ P
    (source_field μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n T hT x)
    S hS (fun _ ↦ 0) measurable_const
  filter_upwards [h] with t ht
  by_cases hs : ¬(0 < t ∧ (t : ℝ) < T)
  · filter_upwards [ht hs] with z hz
    exact fun _ ↦ hz
  · exact Filter.Eventually.of_forall (fun _ hz ↦ (hs hz).elim)

set_option maxHeartbeats 800000 in
/-- Every original source lift has its literal globally cut off signed-potential
sample representative, including chaos order zero and arbitrary coupling. -/
theorem source_cutoff_sections (n : ℕ) (T : ℝ) (hT : 0 < T) (x : X) :
    ∀ᵐ q ∂(ν).prod μ,
      (source_field μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n T hT x q
        : Ω → ℝ) =ᵐ[P]
      (fun ω ↦ if 0 < q.1 ∧ (q.1 : ℝ) < T then
        potential μ p k r C hu γ hγ hγr hC hD u₀ h₀ hb β D basis n T x
          (((q.1:ℝ),ω),q.2) else 0) := by
  have hi := physical_sections_product_inside μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis n T hT x
  have ho := source_zero_product_outside μ p k r C hu γ hγ hγr hC hD
    u₀ h₀ hb β D basis n T hT x
  filter_upwards [hi,ho] with q hi ho
  by_cases hs : 0 < q.1 ∧ (q.1 : ℝ) < T
  · have ht : (0 : ℝ) < (q.1 : ℝ) := by exact_mod_cast hs.1
    simpa only [ite_eq_left hs] using hi ht hs.2
  · simpa only [ite_eq_right hs] using ho hs
end BCCK.ColoredSourceTimeSections

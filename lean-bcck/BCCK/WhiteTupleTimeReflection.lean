module
public import BCCK.WhiteSeparatedTensor
public import BCCK.TemporalReflection

/-! # The actual white physical tuple transports temporal reflection in every slot -/

@[expose] public section
open MeasureTheory Filter UniformSpace
open scoped ENNReal TensorProduct
noncomputable section
namespace BCCK.WhiteTupleTimeReflection
open PAM.OrderedWienerTensor

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
local notation "H₀" => Lp ℝ 2 μ
local notation "V" => WhiteNoiseSpace.Space μ
local notation "ν" => TemporalNoise.timeMeasure
local notation "M" => WhiteHeatChainMeasure.tuple μ
local notation "B" => WhiteProductNoise.equivalence μ
local notation "W" => WhiteHeatTensor.equivalence μ

variable (s t : ℝ) (hs : 0 ≤ s)
local notation "R" => TemporalReflection.reflect s t
local notation "E" => TemporalReflection.isometry (H := H₀) s t hs

omit [SigmaFinite μ] in
def one (q : ℝ × X) : ℝ × X := (R q.1,q.2)

include hs in
theorem one_preserving : MeasurePreserving (one s t) ((ν).prod μ) ((ν).prod μ) :=
  (TemporalReflection.preserving s t hs).prod (MeasurePreserving.id μ)

omit [SigmaFinite μ] in
def tuple (n : ℕ) (w : Fin n → ℝ × X) : Fin n → ℝ × X :=
  fun i ↦ one s t (w i)

include hs in
theorem tuple_preserving (n : ℕ) : MeasurePreserving (tuple s t n) (M n) (M n) :=
  measurePreserving_pi (fun _ : Fin n ↦ (ν).prod μ) (fun _ : Fin n ↦ (ν).prod μ)
    (fun _ ↦ one_preserving μ s t hs)

include hs in
/-- The physical one-slot class has the literal reflected time coordinate. -/
theorem one_ae (f : V) : (B (E f) : ℝ × X → ℝ) =ᵐ[(ν).prod μ] (B f : ℝ × X → ℝ) ∘ one s t := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (Lp.stronglyMeasurable _).measurable
    ((Lp.stronglyMeasurable (B f)).measurable.comp (one_preserving μ s t hs).measurable))).mpr
  have hL := NestedL2Sections.embedding_sections ν μ (E f)
  have hR := (TemporalReflection.preserving s t hs).quasiMeasurePreserving.ae
    (NestedL2Sections.embedding_sections ν μ f)
  filter_upwards [hL,hR,TemporalReflection.isometry_ae s t hs f] with a hl hr he
  have he' : E f a = f (R a) := he
  filter_upwards [hl,hr] with x hm hn
  exact (hm.trans (congrArg (fun u : H₀ ↦ u x) he')).trans hn.symm

/-- Reflection of all actual temporal factors is pullback on the original white tuple measure. -/
theorem tensor (n : ℕ) (f : HilbertPower V n) :
    W n (HilbertTensorTransport.completedMap E n f) =
      Lp.compMeasurePreserving (tuple s t n) (tuple_preserving μ s t hs n) (W n f) := by
  let L := (W n).toLinearIsometry.toContinuousLinearMap.comp
    (HilbertTensorTransport.completedMap E n).toContinuousLinearMap
  let R' := (Lp.compMeasurePreservingₗᵢ ℝ (tuple s t n)
    (tuple_preserving μ s t hs n)).toContinuousLinearMap.comp (W n).toLinearIsometry.toContinuousLinearMap
  have he : L = R' := continuousLinearMap_ext_pure V L R' (fun g ↦ by
    change W n (HilbertTensorTransport.completedMap E n (pureHilbert V g)) =
      Lp.compMeasurePreserving (tuple s t n) (tuple_preserving μ s t hs n) (W n (pureHilbert V g))
    rw [HilbertTensorTransport.completedMap_pure]
    have h₁ := WhiteSeparatedTensor.white_pure_ae μ n (fun i ↦ E (g i))
    have h₂ := (tuple_preserving μ s t hs n).quasiMeasurePreserving.ae_eq_comp
      (WhiteSeparatedTensor.white_pure_ae μ n g)
    have h₃ := Lp.coeFn_compMeasurePreserving (W n (pureHilbert V g)) (tuple_preserving μ s t hs n)
    have h₄ (i : Fin n) := (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin n ↦ (ν).prod μ) i).ae (one_ae μ s t hs (g i))
    apply Lp.ext
    filter_upwards [h₁,h₂,h₃,ae_all_iff.mpr h₄] with w h₁ h₂ h₃ h₄
    exact h₁.trans ((Finset.prod_congr rfl (fun i _ ↦ h₄ i)).trans (h₃.trans h₂).symm))
  exact congrArg (fun l ↦ l f) he

end BCCK.WhiteTupleTimeReflection

module
public import BCCK.DyadicPathConditional
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Probability.Process.Filtration

/-! # The full deterministic past of the coherent continuous path law -/

@[expose] public section
open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
noncomputable section

namespace BCCK.DyadicPathPast
open DyadicGridLaw DyadicPathConditional

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- The path coordinate process with its actual natural filtration. -/
def natural : Filtration ℝ≥0 (inferInstance : MeasurableSpace C(ℝ≥0,X)) :=
  Filtration.natural (fun t (a : C(ℝ≥0,X)) ↦ a t)
    (fun t ↦ (ContinuousMap.measurable_eval t).stronglyMeasurable)

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem density_finite (P : Measure C(ℝ≥0,X)) [IsFiniteMeasure P]
    (F : C(ℝ≥0,X) → ℝ≥0∞) {B : ℝ≥0∞} (hB : B ≠ ⊤) (hFB : ∀ a, F a ≤ B) :
    IsFiniteMeasure (P.withDensity F) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc
    _ ≤ ∫⁻ _ : C(ℝ≥0,X), B ∂P := lintegral_mono hFB
    _ < ⊤ := by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top hB.lt_top (measure_lt_top _ _)

/-- The original transition integral against a bounded continuous nonnegative
test satisfies the Markov identity on every event in the actual past. -/
theorem setLIntegral (P : Measure C(ℝ≥0,X)) [IsProbabilityMeasure P]
    (T : ℝ≥0 → Kernel X X) [∀ t, IsMarkovKernel (T t)]
    (hzero : T 0 = Kernel.id) (hcomp : ∀ s t, T t ∘ₖ T s = T (s+t)) (x : X)
    (hgrid : ∀ n, P.map (fun a : C(ℝ≥0,X) ↦ fun k ↦ a (clock n k)) = gridLaw T x n)
    {s u : ℝ≥0} (hu : 0 < u)
    {g : X → ℝ≥0∞} (hg : Continuous g) {B : ℝ≥0∞} (hB : B ≠ ⊤) (hgb : ∀ y, g y ≤ B)
    (htrans : ContinuousOn (fun v : ℝ≥0 × X ↦ ∫⁻ y, g y ∂T v.1 v.2) {v | 0 < v.1})
    {A : Set C(ℝ≥0,X)} (hA : MeasurableSet[(natural : Filtration ℝ≥0 _) s] A) :
    (∫⁻ a in A, g (a (s+u)) ∂P) =
      ∫⁻ a in A, (∫⁻ y, g y ∂T u (a s)) ∂P := by
  let Y (a : C(ℝ≥0,X)) := fun j : Iic s ↦ a j.val
  have hY : Measurable Y := Measurable.of_eval (fun j ↦ ContinuousMap.measurable_eval j.val)
  let F (a : C(ℝ≥0,X)) := g (a (s+u))
  let G (a : C(ℝ≥0,X)) := ∫⁻ y, g y ∂T u (a s)
  have hF : Measurable F := hg.measurable.comp (ContinuousMap.measurable_eval _)
  have hG : Measurable G := hg.measurable.lintegral_kernel.comp (ContinuousMap.measurable_eval _)
  have hGP (a : C(ℝ≥0,X)) : G a ≤ B := (lintegral_mono hgb).trans_eq (by simp)
  let μ := P.withDensity F
  let ν := P.withDensity G
  let : IsFiniteMeasure μ := density_finite P F hB (fun a ↦ hgb _)
  let : IsFiniteMeasure ν := density_finite P G hB hGP
  have hfinite (I : Finset (Iic s)) :
      μ.map (I.restrict ∘ Y) = ν.map (I.restrict ∘ Y) := by
    have hm : Measurable (I.restrict ∘ Y) := Measurable.of_eval (fun i ↦ ContinuousMap.measurable_eval i.val.val)
    apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
    intro W
    let WW (a : (i : I) → X) : ℝ≥0∞ := (W a : ℝ≥0∞)
    have hWW : Continuous WW := ENNReal.continuous_coe.comp W.continuous
    have hwB (a : (i : I) → X) : WW a ≤ (nndist W 0 : ℝ≥0∞) :=
      ENNReal.coe_le_coe.mpr (BoundedContinuousFunction.NNReal.upper_bound W a)
    change (∫⁻ a, WW a ∂μ.map (I.restrict ∘ Y)) = ∫⁻ a, WW a ∂ν.map (I.restrict ∘ Y)
    rw [lintegral_map hWW.measurable hm, lintegral_map hWW.measurable hm]
    change (∫⁻ a, (WW ∘ I.restrict ∘ Y) a ∂P.withDensity F) =
      ∫⁻ a, (WW ∘ I.restrict ∘ Y) a ∂P.withDensity G
    rw [lintegral_withDensity_eq_lintegral_mul P hF (hWW.measurable.comp hm),
      lintegral_withDensity_eq_lintegral_mul P hG (hWW.measurable.comp hm)]
    simp only [Pi.mul_apply, mul_comm (F _), mul_comm (G _)]
    exact lintegral_finite_past P T hzero hcomp x hgrid hu (fun i : I ↦ i.val.val)
      (fun i ↦ i.val.property) hWW ENNReal.coe_ne_top hwB hg hB hgb htrans
  have he : μ.map Y = ν.map Y := by
    refine ext_of_generate_finite (measurableCylinders (fun _ : Iic s ↦ X))
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ ?_
    · intro C hC
      obtain ⟨I,U,hU,rfl⟩ := (mem_measurableCylinders C).mp hC
      have hm : Measurable (I.restrict ∘ Y) := Measurable.of_eval (fun i ↦ ContinuousMap.measurable_eval i.val.val)
      rw [Measure.map_apply hY hU.cylinder, Measure.map_apply hY hU.cylinder]
      change μ ((I.restrict ∘ Y) ⁻¹' U) = ν ((I.restrict ∘ Y) ⁻¹' U)
      exact (Measure.map_apply hm hU).symm.trans ((congrArg (fun m : Measure ((i : I) → X) ↦ m U)
        (hfinite I)).trans (Measure.map_apply hm hU))
    · let I : Finset (Iic s) := ∅
      have hm : Measurable (I.restrict ∘ Y) :=
        Measurable.of_eval (fun i ↦ ContinuousMap.measurable_eval i.val.val)
      have hh := congrArg (fun m : Measure ((i : I) → X) ↦ m univ) (hfinite I)
      simp only [Measure.map_apply hm MeasurableSet.univ, preimage_univ] at hh
      simpa only [Measure.map_apply hY MeasurableSet.univ, preimage_univ] using hh
  have hNat : natural s = MeasurableSpace.comap Y inferInstance :=
    Filtration.natural_eq_comap _ _ _
  rw [hNat] at hA
  obtain ⟨C,hC,rfl⟩ := hA
  have hh := congrArg (fun m : Measure ((j : Iic s) → X) ↦ m C) he
  rw [Measure.map_apply hY hC,Measure.map_apply hY hC] at hh
  exact (withDensity_apply F (hY hC)).symm.trans (hh.trans (withDensity_apply G (hY hC)))

end BCCK.DyadicPathPast

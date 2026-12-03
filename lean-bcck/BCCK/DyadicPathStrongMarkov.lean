module
public import BCCK.DyadicPathStopping
public import BCCK.StrongMarkovStateProperty
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! # Original transition rows as conditional laws at finite stopping times -/

@[expose] public section
open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
noncomputable section

namespace BCCK.DyadicPathStrongMarkov
open DyadicPathPast DyadicPathStopping DyadicGridLaw

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]


/-- Joint continuity on the exact positive-time domain, tested only against
bounded nonnegative continuous state functions. -/
def JointRegular (T : ℝ≥0 → Kernel X X) : Prop :=
  ∀ g : BoundedContinuousFunction X ℝ≥0,
    ContinuousOn (fun v : ℝ≥0 × X ↦ ∫⁻ y, (g y : ℝ≥0∞) ∂T v.1 v.2) {v | 0 < v.1}

variable (P : X → Measure C(ℝ≥0,X)) [∀ x, IsProbabilityMeasure (P x)]
  (T : ℝ≥0 → Kernel X X) [∀ t, IsMarkovKernel (T t)]
  (hzero : T 0 = Kernel.id) (hcomp : ∀ s t, T t ∘ₖ T s = T (s+t))
  (hgrid : ∀ x n, (P x).map (fun a : C(ℝ≥0,X) ↦ fun k ↦ a (clock n k)) = gridLaw T x n)
  (hreg : JointRegular T)

include hzero hcomp hgrid hreg in
/-- The actual restricted future distribution is the mixture of the original
transition rows over the actual stopped state. -/
theorem stopped_law (x : X) (τ : C(ℝ≥0,X) → ℝ≥0)
    (hτ : IsStoppingTime (natural (X := X)) (fun a ↦ (τ a : WithTop ℝ≥0)))
    {u : ℝ≥0} (hu : 0 < u) {A : Set C(ℝ≥0,X)} (hA : MeasurableSet[hτ.measurableSpace] A)
    (hpre : Measurable (fun a : C(ℝ≥0,X) ↦ a (τ a))) :
    ((P x).restrict A).map (fun a ↦ a (τ a+u)) =
      ((T u).comap (fun a ↦ a (τ a)) hpre) ∘ₘ (P x).restrict A := by
  have hpost := measurable_at (fun a ↦ τ a+u) ((measurable_time τ hτ).add measurable_const)
  let K := (T u).comap (fun a : C(ℝ≥0,X) ↦ a (τ a)) hpre
  let Q := (P x).restrict A
  change Q.map _ = K ∘ₘ Q
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro g
  let G (z : X) : ℝ≥0∞ := g z
  have hG : Continuous G := ENNReal.continuous_coe.comp g.continuous
  change (∫⁻ z, G z ∂Q.map _) = ∫⁻ z, G z ∂K ∘ₘ Q
  rw [lintegral_map hG.measurable hpost, Measure.lintegral_bind K.aemeasurable hG.measurable.aemeasurable]
  simp only [K, Kernel.comap_apply]
  exact setLIntegral_stopping (P x) T hzero hcomp x (hgrid x) τ hτ hu hG ENNReal.coe_ne_top
    (fun z ↦ ENNReal.coe_le_coe.mpr (BoundedContinuousFunction.NNReal.upper_bound g z))
    (hreg g) hA

include hzero hcomp hgrid hreg in
/-- The exact state-observable strong Markov property on the original natural
filtration and the paper's actual finite stopping-law interface. -/
theorem finiteStoppingState
    (hmarg : ∀ (x : X) (t : ℝ≥0), (P x).map (fun a : C(ℝ≥0,X) ↦ a t) = T t x) :
    StrongMarkovStateProperty.FiniteStoppingState P (natural (X := X)) (fun t a ↦ a t) := by
  intro x τ hτ u hu f hf hbound
  obtain ⟨C,_,hC⟩ := hbound
  let pre (a : C(ℝ≥0,X)) : X := a (τ a)
  let post (a : C(ℝ≥0,X)) : X := a (τ a+u)
  have hpreS : Measurable[hτ.measurableSpace] pre := measurable_stopped τ hτ
  have hpre : Measurable pre := hpreS.mono hτ.measurableSpace_le le_rfl
  have hpost : Measurable post :=
    measurable_at _ ((measurable_time τ hτ).add measurable_const)
  let H (z : X) := ∫ y, f y ∂T u z
  have hHm : Measurable H := (hf.stronglyMeasurable.integral_kernel (κ := T u)).measurable
  have hHb (z : X) : ‖H z‖ ≤ C := by
    have h := norm_integral_le_of_norm_le_const
      (μ := T u z) (Eventually.of_forall hC)
    simpa only [H, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using h
  have hFi : Integrable (fun a ↦ f (post a)) (P x) :=
    Integrable.of_bound (hf.comp hpost).aestronglyMeasurable C (Filter.Eventually.of_forall fun a ↦ hC _)
  have hGi : Integrable (fun a ↦ H (pre a)) (P x) :=
    Integrable.of_bound (hHm.comp hpre).aestronglyMeasurable C (Filter.Eventually.of_forall fun a ↦ hHb _)
  refine ⟨hFi,?_⟩
  have hcond :
      (fun a ↦ H (pre a)) =ᵐ[P x] (P x)[(fun a ↦ f (post a)) | hτ.measurableSpace] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hτ.measurableSpace_le hFi
      (fun _ _ _ ↦ hGi.integrableOn) (fun A hA _ ↦ ?_) (hHm.comp hpreS).stronglyMeasurable.aestronglyMeasurable
    let Q := (P x).restrict A
    let K := (T u).comap pre hpre
    have ht := stopped_law P T hzero hcomp hgrid hreg x τ hτ hu hA hpre
    change Q.map post = K ∘ₘ Q at ht
    have hI : Integrable f ((K ∘ₖ Kernel.const Unit Q) ()) :=
      Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
    have he := Kernel.integral_comp hI
    rw [← Measure.comp_eq_comp_const_apply, ← ht, integral_map hpost.aemeasurable hf.aestronglyMeasurable] at he
    simpa only [Kernel.const_apply, K, Kernel.comap_apply, H] using he.symm
  refine hcond.symm.trans (Filter.Eventually.of_forall (fun a ↦ ?_))
  change (∫ y, f y ∂T u (pre a)) = ∫ η : C(ℝ≥0,X), f (η u) ∂P (pre a)
  rw [← hmarg (pre a) u, integral_map (ContinuousMap.measurable_eval u).aemeasurable
    hf.aestronglyMeasurable]

end BCCK.DyadicPathStrongMarkov

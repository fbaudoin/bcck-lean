module
public import BCCK.UsualStrongMarkovLimit
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! # The genuine usual-filtration strong Markov property -/

@[expose] public section
open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal ENNReal
noncomputable section

namespace BCCK.UsualStrongMarkovConditional
open UsualStrongMarkovLimit

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [mΩ : MeasurableSpace Ω]
    (P : X → Measure Ω) [hprob : ∀ x, IsProbabilityMeasure (P x)] (hP : Measurable P)
    (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X) (hadapt : Adapted ℱ B)
    (hc : ∀ a, Continuous (fun t : ℝ≥0 ↦ B t a))
    (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B) (x : X)

local notation "Ωc" => NullMeasurableSpace Ω (P x)
local notation "forget" => PAM.ProbabilityCompletion.forget (P x)
local notation "Fc" => CompletedBallExitTime.filtration (P x) ℱ

variable (τ : Ω → ℝ≥0)
  (hτ : IsStoppingTime (usual (P x) ℱ)
      (fun a : NullMeasurableSpace Ω (P x) ↦
        (τ (PAM.ProbabilityCompletion.forget (P x) a) : WithTop ℝ≥0)))

omit hprob in
include hadapt hc in
/-- The actual stopped state is measurable in the genuine usual stopped past. -/
theorem measurable_state :
    Measurable[hτ.measurableSpace] (fun a : Ωc ↦ B (τ (forget a)) (forget a)) := by
  let Bc (t : ℝ≥0) (a : Ωc) := B t (forget a)
  have ha : StronglyAdapted (usual (P x) ℱ) Bc := by
    intro t
    have ht := CompletedBallExitTime.adapted_original (P x) B ℱ hadapt t
    exact (ht.mono ((Fc).le_rightCont t) le_rfl).stronglyMeasurable
  have hp := ha.isStronglyProgressive_of_continuous (fun a ↦ hc (forget a))
  have hm := measurable_stoppedValue hp hτ
  have he : stoppedValue Bc (fun a : Ωc ↦ (τ (forget a) : WithTop ℝ≥0)) =
      (fun a : Ωc ↦ B (τ (forget a)) (forget a)) := by
    funext a
    change B ((τ (forget a) : WithTop ℝ≥0).untopA) (forget a) = _
    rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  rwa [he] at hm

omit [SecondCountableTopology X] hprob in
include hadapt hc hτ in
theorem measurable_future (u : ℝ≥0) :
    Measurable (fun a : Ωc ↦ B (τ (forget a)+u) (forget a)) := by
  let Bc (t : ℝ≥0) (a : Ωc) := B t (forget a)
  have hm : Measurable[ hτ.measurableSpace ] (fun a : Ωc ↦ τ (forget a)) := by
    have hh := hτ.measurable.untopD (0 : ℝ≥0)
    change Measurable[hτ.measurableSpace] (fun a : Ωc ↦ (τ (forget a) : WithTop ℝ≥0).untopD 0) at hh
    simpa only [WithTop.untopD_coe] using hh
  have hB : Measurable (Function.uncurry Bc) :=
    measurable_uncurry_of_continuous_of_measurable (fun a ↦ hc (forget a))
      (fun t ↦ ((hadapt t).mono (ℱ.le t) le_rfl).comp (PAM.ProbabilityCompletion.measurable_forget _))
  exact hB.comp ((hm.mono hτ.measurableSpace_le le_rfl).add measurable_const |>.prodMk measurable_id)

include hP hadapt hc hsmp in
/-- On the completed right-continuous filtration of each starting law, the
genuine conditional expectation identity holds at every everywhere-finite
stop for all bounded Borel state observables. -/
theorem conditional (u : ℝ≥0) (hu : 0 < u)
    (htrans : ∀ g : BoundedContinuousFunction X ℝ,
      Continuous (fun y ↦ ∫ a, g (B u a) ∂P y))
    (f : X → ℝ) (hf : Measurable f) (C : ℝ) (hb : ∀ y, ‖f y‖ ≤ C) :
    Integrable (fun a : Ωc ↦ f (B (τ (forget a)+u) (forget a))) (P x).completion ∧
    ((P x).completion)[(fun a : Ωc ↦ f (B (τ (forget a)+u) (forget a))) |
      hτ.measurableSpace] =ᵐ[(P x).completion]
      (fun a : Ωc ↦ ∫ b, f (B u b) ∂P (B (τ (forget a)) (forget a))) := by
  let pre (a : Ωc) := B (τ (forget a)) (forget a)
  let post (a : Ωc) := B (τ (forget a)+u) (forget a)
  have hpreS : Measurable[hτ.measurableSpace] pre := measurable_state P ℱ B hadapt hc x τ hτ
  have hpre : Measurable pre := hpreS.mono hτ.measurableSpace_le le_rfl
  have hpost : Measurable post := measurable_future P ℱ B hadapt hc x τ hτ u
  have hBu : Measurable (B u) := (hadapt u).mono (ℱ.le u) le_rfl
  let κ : Kernel X X :=
    ⟨fun y ↦ (P y).map (B u), (Measure.measurable_map _ hBu).comp hP⟩
  have hκ (y : X) : κ y = (P y).map (B u) := rfl
  have : IsMarkovKernel κ := ⟨fun y ↦ by rw [hκ]; exact (Measure.isProbabilityMeasure_map_iff hBu.aemeasurable).mpr inferInstance⟩
  let K := κ.comap pre hpre
  let H (z : X) := ∫ b, f (B u b) ∂P z
  have hmap (g : X → ℝ) (hg : Measurable g) (z : X) :
      (∫ b, g b ∂κ z) = ∫ b, g (B u b) ∂P z := by
    rw [hκ, integral_map hBu.aemeasurable hg.aestronglyMeasurable]
  have hHm : Measurable H := by
    have h := (hf.stronglyMeasurable.integral_kernel (κ := κ)).measurable
    simpa only [H, hmap f hf] using h
  have hFi : Integrable (fun a ↦ f (post a)) (P x).completion :=
    Integrable.of_bound (hf.comp hpost).aestronglyMeasurable C (Eventually.of_forall (fun _ ↦ hb _))
  have hGi : Integrable (fun a ↦ H (pre a)) (P x).completion :=
    Integrable.of_bound (hHm.comp hpre).aestronglyMeasurable C
      (Eventually.of_forall (fun a ↦ CompletedStrongMarkovLimit.norm_average_le P B u f C hb (pre a)))
  refine ⟨hFi,?_⟩
  apply EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hτ.measurableSpace_le hFi
    (fun _ _ _ ↦ hGi.integrableOn) ?_ (hHm.comp hpreS).stronglyMeasurable.aestronglyMeasurable
  intro A hA _
  let Q := (P x).completion.restrict A
  have hQ (g : X → ℝ) (hg : Measurable g) (D : ℝ) (hD : ∀ y, ‖g y‖ ≤ D) :
      (∫ z, g z ∂K ∘ₘ Q) = ∫ a, (∫ b, g (B u b) ∂P (pre a)) ∂Q := by
    have hI : Integrable g ((K ∘ₖ Kernel.const Unit Q) ()) :=
      Integrable.of_bound hg.aestronglyMeasurable D (Eventually.of_forall hD)
    have hi := Kernel.integral_comp hI
    rw [← Measure.comp_eq_comp_const_apply] at hi
    simpa only [Kernel.const_apply, K, Kernel.comap_apply, hmap g hg] using hi
  have hlaw : Q.map post = K ∘ₘ Q := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro g
    rw [integral_map hpost.aemeasurable g.continuous.measurable.aestronglyMeasurable,
      hQ g g.continuous.measurable ‖g‖ g.norm_coe_le_norm]
    exact UsualStrongMarkovLimit.setIntegral P ℱ B hsmp x (Eventually.of_forall hc) τ hτ
      u hu g g.continuous ‖g‖ (norm_nonneg _) g.norm_coe_le_norm (htrans g) A hA
  have h := hQ f hf C hb
  rw [← hlaw, integral_map hpost.aemeasurable hf.aestronglyMeasurable] at h
  exact h.symm

end BCCK.UsualStrongMarkovConditional

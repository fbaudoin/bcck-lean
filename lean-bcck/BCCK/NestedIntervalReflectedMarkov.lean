module

public import BCCK.NestedIntervalReflectedLaw

/-! # Strong Markov for the actual folded Gaussian path laws -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.NestedIntervalReflectedMarkov

open NestedIntervalReflectedLaw
local notation "lineLaw" => EuclideanGaussianPath.law 1
local notation "lineState" => EuclideanGaussianStrongMarkov.state 1
local notation "lineFiltration" => EuclideanGaussianStrongMarkov.filtration 1

def filtration : Filtration ℝ≥0 (inferInstance : MeasurableSpace HalfPath) :=
  DyadicPathPast.natural

def state (t : ℝ≥0) (a : HalfPath) : HalfLine := a t

theorem measurable_state (t : ℝ≥0) : Measurable (state t) :=
  ContinuousMap.measurable_eval t

theorem adapted_state : Adapted filtration state := by
  intro t A hA
  change MeasurableSet[DyadicPathPast.natural (X := HalfLine) t] (state t ⁻¹' A)
  rw [DyadicPathPast.natural, Filtration.natural_eq_comap]
  exact ⟨(fun b : Iic t → HalfLine ↦ b ⟨t, le_rfl⟩) ⁻¹' A,
    measurable_pi_apply _ hA, rfl⟩

theorem state_continuous (a : HalfPath) : Continuous (fun t ↦ state t a) :=
  a.continuous

theorem measurable_pathFold_at (t : ℝ≥0) :
    Measurable[lineFiltration t, filtration t] pathFold := by
  intro A hA
  change MeasurableSet[DyadicPathPast.natural (X := HalfLine) t] A at hA
  change MeasurableSet[DyadicPathPast.natural (X := Line) t] (pathFold ⁻¹' A)
  rw [DyadicPathPast.natural, Filtration.natural_eq_comap] at hA ⊢
  obtain ⟨B, hB, rfl⟩ := hA
  let F (a : Iic t → Line) : Iic t → HalfLine := fun j ↦ fold (a j)
  have hF : Measurable F :=
    Measurable.of_eval fun j ↦ continuous_fold.measurable.comp (measurable_pi_apply j)
  exact ⟨F ⁻¹' B, hF hB, rfl⟩

theorem stopping_pullback (τ : HalfPath → ℝ≥0)
    (hτ : IsStoppingTime filtration (fun a ↦ (τ a : WithTop ℝ≥0))) :
    IsStoppingTime lineFiltration (fun a ↦ (τ (pathFold a) : WithTop ℝ≥0)) :=
  fun t ↦ measurable_pathFold_at t (hτ t)

theorem measurable_pathFold_stopped (τ : HalfPath → ℝ≥0)
    (hτ : IsStoppingTime filtration (fun a ↦ (τ a : WithTop ℝ≥0))) :
    Measurable[(stopping_pullback τ hτ).measurableSpace, hτ.measurableSpace] pathFold := by
  intro A hA
  refine ⟨?_, fun t ↦ measurable_pathFold_at t (hA.2 t)⟩
  have hF : Measurable[⨆ t, lineFiltration t, ⨆ t, filtration t] pathFold := by
    rw [measurable_iff_comap_le, MeasurableSpace.comap_iSup]
    exact iSup_mono fun t ↦ (measurable_pathFold_at t).comap_le
  exact hF hA.1

theorem integral_state (t : ℝ≥0) (x : HalfLine) (f : HalfLine → ℝ) (hf : Measurable f) :
    (∫ a, f (state t a) ∂law x) = ∫ y, f y ∂transition t x := by
  rw [← marginal x t]
  exact (integral_map (measurable_state t).aemeasurable hf.aestronglyMeasurable).symm

theorem integral_state_fold (t : ℝ≥0) (x : Line) (f : HalfLine → ℝ) (hf : Measurable f) :
    (∫ a, f (fold (lineState t a)) ∂lineLaw x) = ∫ b, f (state t b) ∂law (fold x) := by
  change (∫ a, (f ∘ fold) (lineState t a) ∂lineLaw x) = _
  rw [EuclideanGaussianHunt.integral_state 1 t x (f ∘ fold)
    (hf.comp continuous_fold.measurable), integral_state t (fold x) f hf, ← row_of_fold]
  exact (integral_map continuous_fold.measurable.aemeasurable hf.aestronglyMeasurable).symm

/-- The raw natural filtration of the folded coordinate process satisfies the
conditional state identity at every everywhere-finite stopping time. -/
theorem strongMarkov : StrongMarkovStateProperty.FiniteStoppingState law filtration state := by
  intro x τ hτ t ht f hf hb
  let μ := lineLaw (axis x)
  let σ (a : LinePath) := τ (pathFold a)
  have hσ := stopping_pullback τ hτ
  let L (a : HalfPath) := f (state (τ a + t) a)
  let H (y : HalfLine) := ∫ b, f (state t b) ∂law y
  let R (a : HalfPath) := H (state (τ a) a)
  have hτm := (StrongMarkovStateProperty.measurable_finite_stopping filtration τ hτ).mono
    hτ.measurableSpace_le le_rfl
  have hB := StrongMarkovStateProperty.measurable_process_of_continuous_paths
    state measurable_state state_continuous
  have hL : Measurable L :=
    hf.comp (hB.comp ((hτm.add measurable_const).prodMk measurable_id))
  have hH : Measurable H := ((hf.comp (measurable_state t)).stronglyMeasurable.integral_kernel
    (κ := law)).measurable
  have ha : StronglyAdapted filtration state := fun j ↦ (adapted_state j).stronglyMeasurable
  have hpre : Measurable[hτ.measurableSpace] (fun a ↦ state (τ a) a) := by
    have he : stoppedValue state (fun a ↦ (τ a : WithTop ℝ≥0)) = fun a ↦ state (τ a) a := by
      funext a
      change state ((τ a : WithTop ℝ≥0).untopA) a = state (τ a) a
      rw [WithTop.untopA_eq_untop WithTop.coe_ne_top]
      rfl
    rw [← he]
    exact measurable_stoppedValue (ha.isStronglyProgressive_of_continuous state_continuous) hτ
  have hR : Measurable[hτ.measurableSpace] R := hH.comp hpre
  obtain ⟨C, hC, hbound⟩ := hb
  have hLi : Integrable L (law x) :=
    Integrable.of_bound hL.aestronglyMeasurable C (Eventually.of_forall fun a ↦ hbound _)
  have hRi : Integrable R (law x) :=
    Integrable.of_bound (hR.mono hτ.measurableSpace_le le_rfl).aestronglyMeasurable C
      (Eventually.of_forall fun a ↦ CompletedStrongMarkovLimit.norm_average_le
        law state t f C hbound (state (τ a) a))
  have hRraw : Measurable R := hR.mono hτ.measurableSpace_le le_rfl
  have hsmp := EuclideanGaussianStrongMarkov.strongMarkov 1 (axis x) σ hσ t ht (f ∘ fold)
    (hf.comp continuous_fold.measurable) ⟨C, hC, fun y ↦ hbound (fold y)⟩
  have hCE : μ[L ∘ pathFold | hσ.measurableSpace] =ᵐ[μ] R ∘ pathFold := by
    refine hsmp.2.trans (Eventually.of_forall fun a ↦ ?_)
    exact integral_state_fold t (lineState (σ a) a) f hf
  refine ⟨hLi, (ae_eq_condExp_of_forall_setIntegral_eq hτ.measurableSpace_le hLi
    (fun _ _ _ ↦ hRi.integrableOn) ?_ hR.stronglyMeasurable.aestronglyMeasurable).symm⟩
  intro A hA _
  have hAraw := hτ.measurableSpace_le A hA
  have hApre := measurable_pathFold_stopped τ hτ hA
  have hm : (μ.restrict (pathFold ⁻¹' A)).map pathFold = (law x).restrict A := by
    rw [law_apply, Measure.restrict_map continuous_pathFold.measurable hAraw]
  change (∫ a, R a ∂(law x).restrict A) = ∫ a, L a ∂(law x).restrict A
  rw [← hm, integral_map continuous_pathFold.measurable.aemeasurable
    hRraw.stronglyMeasurable.aestronglyMeasurable, integral_map
    continuous_pathFold.measurable.aemeasurable hL.stronglyMeasurable.aestronglyMeasurable]
  calc
    _ = ∫ a in pathFold ⁻¹' A, (μ[L ∘ pathFold | hσ.measurableSpace]) a ∂μ :=
      integral_congr_ae (ae_restrict_of_ae hCE.symm)
    _ = _ := setIntegral_condExp hσ.measurableSpace_le hsmp.1 hApre

/-- Positive-time transition averages of bounded continuous tests are continuous
at each folded start, including the reflecting boundary. -/
theorem continuous_state_average (t : ℝ≥0) (ht : 0 < t)
    (f : BoundedContinuousFunction HalfLine ℝ) :
    Continuous (fun y ↦ ∫ a, f (state t a) ∂law y) := by
  let g := f.compContinuous (⟨fold, continuous_fold⟩ : C(Line, HalfLine))
  have ha : Continuous (fun y : HalfLine ↦ axis y) := continuous_axis.comp continuous_subtype_val
  have h := (EuclideanGaussianHunt.continuous_state_average 1 t ht g).comp ha
  convert h using 1
  funext y
  exact (congrArg (fun z ↦ ∫ b, f (state t b) ∂law z) (fold_axis y)).symm.trans
    (integral_state_fold t (axis y) f f.continuous.measurable).symm

end BCCK.NestedIntervalReflectedMarkov

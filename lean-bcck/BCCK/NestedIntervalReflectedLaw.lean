module

public import BCCK.EuclideanGaussianHunt
public import BCCK.NestedIntervalWalkDimension

/-! # Fold the original Gaussian path laws onto the closed half-line -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal EuclideanSpace Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.NestedIntervalReflectedLaw

abbrev Line := EuclideanGaussianHeat.Space 1
abbrev HalfLine := Set.Ici (0:ℝ)
abbrev LinePath := C(ℝ≥0, Line)
abbrev HalfPath := C(ℝ≥0, HalfLine)

def axis (x : ℝ) : Line := WithLp.toLp 2 (fun _ : Fin 1 ↦ x)

theorem axis_coord (x : ℝ) : axis x 0 = x := rfl

theorem axis_eta (x : Line) : axis (x 0) = x := by
  ext i
  exact congrArg (fun k : Fin 1 ↦ x k) (Subsingleton.elim 0 i)

theorem continuous_axis : Continuous axis := by
  exact (PiLp.continuous_toLp 2 (β := fun _ : Fin 1 ↦ ℝ)).comp
    (continuous_pi fun _ ↦ continuous_id)

def fold (x : Line) : HalfLine := ⟨|x 0|, abs_nonneg _⟩

theorem continuous_fold : Continuous fold :=
  (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 1 ↦ ℝ) 0).abs.subtype_mk _

theorem fold_neg (x : Line) : fold (-x) = fold x := by
  apply Subtype.ext
  exact abs_neg (x 0)

theorem fold_axis (x : HalfLine) : fold (axis x) = x := by
  apply Subtype.ext
  exact abs_of_nonneg x.property

theorem axis_fold_eq (x : Line) :
    axis (fold x) = x ∨ axis (fold x) = -x := by
  change axis |x 0| = x ∨ axis |x 0| = -x
  by_cases h : 0 ≤ x 0
  · exact Or.inl (by rw [abs_of_nonneg h, axis_eta])
  · exact Or.inr (by rw [abs_of_neg (lt_of_not_ge h)]; exact axis_eta (-x))

def pathFold (a : LinePath) : HalfPath :=
  (⟨fold,continuous_fold⟩ : C(Line,HalfLine)).comp a

theorem continuous_pathFold : Continuous pathFold :=
  ContinuousMap.continuous_postcomp ⟨fold,continuous_fold⟩

def law : Kernel HalfLine HalfPath :=
  ((EuclideanGaussianPath.law 1).map pathFold).comap
    (fun x : HalfLine ↦ axis x) (continuous_axis.comp continuous_subtype_val).measurable

def transition (t : ℝ≥0) : Kernel HalfLine HalfLine :=
  ((EuclideanGaussianPath.transition 1 t).map fold).comap
    (fun x : HalfLine ↦ axis x) (continuous_axis.comp continuous_subtype_val).measurable

theorem law_apply (x : HalfLine) :
    law x = (EuclideanGaussianPath.law 1 (axis x)).map pathFold :=
  Kernel.map_apply _ continuous_pathFold.measurable _

theorem transition_apply (t : ℝ≥0) (x : HalfLine) :
    transition t x = (EuclideanGaussianPath.transition 1 t (axis x)).map fold :=
  Kernel.map_apply _ continuous_fold.measurable _

instance : IsMarkovKernel law := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [law_apply, Measure.map_apply continuous_pathFold.measurable MeasurableSet.univ,
    preimage_univ, measure_univ]

instance (t : ℝ≥0) : IsMarkovKernel (transition t) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [transition_apply, Measure.map_apply continuous_fold.measurable MeasurableSet.univ,
    preimage_univ, measure_univ]

/-- The pushed-forward original law has the folded row at every time. -/
theorem marginal (x : HalfLine) (t : ℝ≥0) :
    (law x).map (fun a : HalfPath ↦ a t) = transition t x := by
  rw [law_apply, transition_apply,
    Measure.map_map (continuous_eval_const t).measurable continuous_pathFold.measurable,
    ← EuclideanGaussianStrongMarkov.row_marginal 1 (axis x) t,
    Measure.map_map continuous_fold.measurable (EuclideanGaussianStrongMarkov.measurable_state 1 t)]
  rfl

theorem transition_zero (x : HalfLine) : transition 0 x = Measure.dirac x := by
  rw [transition_apply, EuclideanGaussianPath.transition_zero, Kernel.id_apply,
    Measure.map_dirac' continuous_fold.measurable, fold_axis]

theorem starts_at (x : HalfLine) : ∀ᵐ a ∂law x, a 0 = x := by
  rw [law_apply]
  apply (ae_map_iff continuous_pathFold.measurable.aemeasurable
    ((measurableSet_singleton x).preimage (continuous_eval_const 0).measurable)).mpr
  have h : ∀ᵐ a ∂EuclideanGaussianPath.law 1 (axis x), (pathFold a) 0 = x := by
    filter_upwards [EuclideanGaussianStrongMarkov.starts_at 1 (axis x)] with a ha
    change fold (a 0) = x
    change a 0 = axis x at ha
    rw [ha, fold_axis]
  exact h

theorem kernel_neg (t : ℝ) (ht : 0 < t) (x y : Line) :
    EuclideanGaussianHeat.kernel t (-x) (-y) = EuclideanGaussianHeat.kernel t x y := by
  simp only [EuclideanGaussianHeat.kernel_formula t ht, dist_neg_neg]

theorem transition_neg (t : ℝ≥0) (x : Line) :
    (EuclideanGaussianPath.transition 1 t x).map (fun y : Line ↦ -y) =
      EuclideanGaussianPath.transition 1 t (-x) := by
  by_cases ht : t = 0
  · subst t
    rw [EuclideanGaussianPath.transition_zero, Kernel.id_apply, Kernel.id_apply,
      Measure.map_dirac' measurable_neg]
  have hpos : 0 < t := pos_iff_ne_zero.mpr ht
  simp_rw [EuclideanGaussianPath.transition_pos 1 t hpos]
  ext A hA
  rw [Measure.map_apply measurable_neg hA, EuclideanGaussianHeat.transition,
    EuclideanGaussianHeat.transition, withDensity_apply _ (measurable_neg hA), withDensity_apply _ hA]
  have hv : MeasurePreserving (fun y : Line ↦ -y)
      (volume : Measure Line) volume := (LinearIsometryEquiv.neg ℝ : Line ≃ₗᵢ[ℝ] Line).measurePreserving
  have hres : (volume.restrict ((fun y : Line ↦ -y) ⁻¹' A)).map (fun y : Line ↦ -y) =
      volume.restrict A := by
    rw [← Measure.restrict_map measurable_neg hA, hv.map_eq]
  have hm : Measurable (fun y : Line ↦ ENNReal.ofReal
      (EuclideanGaussianHeat.kernel (t:ℝ) (-x) y)) := by
    have hc := (PositiveTimeHeat.continuous_slice _ (EuclideanGaussianHeat.continuousOn_kernel 1)
      (t:ℝ) (NNReal.coe_pos.mpr hpos)).comp
        ((continuous_const : Continuous (fun _ : Line ↦ -x)).prodMk continuous_id)
    simpa only [Function.comp_def, id_eq, PositiveTimeHeat.zeroExtend_of_pos _ (NNReal.coe_pos.mpr hpos)]
      using hc.measurable.ennreal_ofReal
  rw [← hres, lintegral_map hm measurable_neg]
  apply lintegral_congr
  intro y
  rw [kernel_neg _ (NNReal.coe_pos.mpr hpos)]

/-- The folded transition depends only on the folded start. -/
theorem row_of_fold (t : ℝ≥0) (x : Line) :
    (EuclideanGaussianPath.transition 1 t x).map fold = transition t (fold x) := by
  rw [transition_apply]
  rcases axis_fold_eq x with h | h
  · rw [h]
  · rw [h, ← transition_neg t x, Measure.map_map continuous_fold.measurable measurable_neg]
    congr 1
    funext y
    exact (fold_neg y).symm

/-- Reflection symmetry makes the pushed-forward rows an honest heat semigroup. -/
theorem transition_comp (s t : ℝ≥0) :
    transition t ∘ₖ transition s = transition (s+t) := by
  ext x A hA
  rw [Kernel.comp_apply' _ _ _ hA, transition_apply s,
    lintegral_map (Kernel.measurable_coe _ hA) continuous_fold.measurable,
    transition_apply (s+t), ← EuclideanGaussianPath.compose 1 s t,
    Measure.map_apply continuous_fold.measurable hA,
    Kernel.comp_apply' _ _ _ (continuous_fold.measurable hA)]
  apply lintegral_congr
  intro y
  rw [← row_of_fold t y, Measure.map_apply continuous_fold.measurable hA]

/-- The positive-time Borel marginal under the folded path law is the
literal original Gaussian integral of the folded event. -/
theorem marginal_density (t : ℝ≥0) (ht : 0 < t) (x : HalfLine)
    (A : Set HalfLine) (hA : MeasurableSet A) :
    (law x).real ((fun a : HalfPath ↦ a t) ⁻¹' A) =
      ∫ y in fold ⁻¹' A, EuclideanGaussianSource.sourceKernel 1 t (axis x) y := by
  rw [law_apply, Measure.real, Measure.map_apply continuous_pathFold.measurable
    ((continuous_eval_const t).measurable hA)]
  exact EuclideanGaussianStrongMarkov.density 1 t ht (axis x) (fold ⁻¹' A)
    (continuous_fold.measurable hA)

end BCCK.NestedIntervalReflectedLaw

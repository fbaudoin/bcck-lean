module

public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! # Actual measurable indicator contractions on original L²

The operator is constructed from literal indicator functions and original
Lp classes. Its norm bound follows from the actual Lp seminorm inequality.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace BCCK.L2Indicator
variable {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {μ : Measure A}

/-- Actual measurable truncation as a linear map on original physical L². -/
def linear (S : Set A) (hS : MeasurableSet S) : Lp E 2 μ →ₗ[ℝ] Lp E 2 μ where
  toFun f := ((Lp.memLp f).indicator hS.nullMeasurableSet).toLp (S.indicator f)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [((Lp.memLp (f + g)).indicator hS.nullMeasurableSet).coeFn_toLp,
      ((Lp.memLp f).indicator hS.nullMeasurableSet).coeFn_toLp,
      ((Lp.memLp g).indicator hS.nullMeasurableSet).coeFn_toLp,
      Lp.coeFn_add f g,
      Lp.coeFn_add (((Lp.memLp f).indicator hS.nullMeasurableSet).toLp (S.indicator f))
        (((Lp.memLp g).indicator hS.nullMeasurableSet).toLp (S.indicator g))] with x hsum hf hg hfg hadd
    rw [hsum, hadd, Pi.add_apply, hf, hg]
    by_cases hx : x ∈ S <;> simp only [Set.indicator_of_mem, Set.indicator_of_notMem, hx,
      not_false_eq_true, add_zero, hfg, Pi.add_apply]
  map_smul' r f := by
    apply Lp.ext
    filter_upwards [((Lp.memLp (r • f)).indicator hS.nullMeasurableSet).coeFn_toLp,
      ((Lp.memLp f).indicator hS.nullMeasurableSet).coeFn_toLp,
      Lp.coeFn_smul r f,
      Lp.coeFn_smul r (((Lp.memLp f).indicator hS.nullMeasurableSet).toLp (S.indicator f))]
      with x hsmul hf hr hout
    simp only [RingHom.id_apply]
    rw [hsmul, hout, Pi.smul_apply, hf]
    by_cases hx : x ∈ S <;> simp [hx, hr]

/-- The operator has its literal indicator representative a.e. -/
theorem linear_ae (S : Set A) (hS : MeasurableSet S) (f : Lp E 2 μ) :
    (linear S hS f : A → E) =ᵐ[μ] S.indicator f :=
  ((Lp.memLp f).indicator hS.nullMeasurableSet).coeFn_toLp

/-- Actual truncation decreases the original L² norm. -/
theorem norm_linear_le (S : Set A) (hS : MeasurableSet S) (f : Lp E 2 μ) :
    ‖linear S hS f‖ ≤ ‖f‖ := by
  rw [linear, LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_indicator_le f hS.nullMeasurableSet)

/-- The constructed indicator map is a continuous linear contraction. -/
def contraction (S : Set A) (hS : MeasurableSet S) : Lp E 2 μ →L[ℝ] Lp E 2 μ :=
  (linear S hS).mkContinuous 1 (by intro f; simpa only [one_mul] using norm_linear_le S hS f)

/-- The continuous contraction retains the literal original indicator representative. -/
theorem contraction_ae (S : Set A) (hS : MeasurableSet S) (f : Lp E 2 μ) :
    (contraction S hS f : A → E) =ᵐ[μ] S.indicator f := linear_ae S hS f

/-- Truncating an actual finite constant indicator gives its actual intersection indicator. -/
theorem contraction_indicatorConst (S T : Set A) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hTfin : μ T ≠ ∞) (v : E) :
    contraction S hS (indicatorConstLp 2 hT hTfin v) =
      indicatorConstLp 2 (hS.inter hT)
        (ne_top_of_le_ne_top hTfin (measure_mono inter_subset_right)) v := by
  apply Lp.ext
  filter_upwards [contraction_ae S hS (indicatorConstLp 2 hT hTfin v),
    indicatorConstLp_coeFn (p := 2) (hs := hT) (hμs := hTfin) (c := v),
    indicatorConstLp_coeFn (p := 2) (hs := hS.inter hT)
      (hμs := ne_top_of_le_ne_top hTfin (measure_mono inter_subset_right)) (c := v)]
    with x hcut hTval hinter
  rw [hcut, hinter]
  by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;> simp [hxS, hxT, hTval]

/-- Composition of actual time/space truncations is actual intersection truncation. -/
theorem contraction_comp (S T : Set A) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (f : Lp E 2 μ) :
    contraction S hS (contraction T hT f) = contraction (S ∩ T) (hS.inter hT) f := by
  apply Lp.ext
  filter_upwards [contraction_ae S hS (contraction T hT f), contraction_ae T hT f,
    contraction_ae (S ∩ T) (hS.inter hT) f] with x houter hinner hinter
  rw [houter, hinter]
  by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;> simp [hxS, hxT, hinner]

/-- A field splits into its actual measurable restrictions and their complement. -/
theorem contraction_add_compl (S : Set A) (hS : MeasurableSet S) (f : Lp E 2 μ) :
    contraction S hS f + contraction Sᶜ hS.compl f = f := by
  apply Lp.ext
  filter_upwards [contraction_ae S hS f, contraction_ae Sᶜ hS.compl f,
    Lp.coeFn_add (contraction S hS f) (contraction Sᶜ hS.compl f)] with x hSval hcval hadd
  rw [hadd, Pi.add_apply, hSval, hcval]
  by_cases hx : x ∈ S <;> simp [hx]

end BCCK.L2Indicator

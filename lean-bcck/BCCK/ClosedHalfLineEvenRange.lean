module

public import BCCK.ClosedHalfLineEvenExtension

/-! # The range of the actual even-extension isometry -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.ClosedHalfLineEvenExtension

open NestedIntervalReflectedLaw NestedIntervalReflectedDensity
local notation "μ" => ClosedHalfLineLebesgue.measure
local notation "ν" => (volume : Measure Line)
local notation "axisHalf" => (fun y : HalfLine ↦ axis y)

theorem map_axis_le : (μ).map axisHalf ≤ ν := by
  change (μ).map (axisIso ∘ Subtype.val) ≤ ν
  rw [← Measure.map_map axisIso.continuous.measurable ClosedHalfLineLebesgue.embedding.measurable,
    ClosedHalfLineLebesgue.measurePreserving.map_eq, ← axisIso.measurePreserving.map_eq]
  exact Measure.map_mono Measure.restrict_le_self axisIso.continuous.measurable

theorem quasi_axis : QuasiMeasurePreserving axisHalf μ ν :=
  ⟨continuous_axis.measurable.comp ClosedHalfLineLebesgue.embedding.measurable,
    map_axis_le.absolutelyContinuous⟩

theorem memLp_axis {f : Line → ℝ} (hf : MemLp f 2 ν) : MemLp (f ∘ axisHalf) 2 μ :=
  (hf.mono_measure map_axis_le).comp_of_map quasi_axis.aemeasurable

/-- Restriction uses the actual positive scalar axis and the original half-line measure. -/
def restrict (g : LineL2) : HalfL2 :=
  (memLp_axis (Lp.memLp g)).toLp (g ∘ axisHalf)

theorem coe_restrict (g : LineL2) : (restrict g : HalfLine → ℝ) =ᵐ[μ] g ∘ axisHalf :=
  (memLp_axis (Lp.memLp g)).coeFn_toLp

theorem restrict_extend (f : HalfL2) : restrict (extend f) = f := by
  apply Lp.ext
  filter_upwards [coe_restrict (extend f), quasi_axis.ae_eq_comp (coe_extend f)] with y h₁ h₂
  exact h₁.trans (h₂.trans (congrArg f (fold_axis y)))

/-- The even condition refers to almost-everywhere values with respect to original line volume. -/
def IsEven (g : LineL2) : Prop :=
  ∀ᵐ x ∂ν, g (-x) = g x

theorem even_extend (f : HalfL2) : IsEven (extend f) := by
  have hneg : MeasurePreserving (fun x : Line ↦ -x) ν ν :=
    (LinearIsometryEquiv.neg ℝ : Line ≃ₗᵢ[ℝ] Line).measurePreserving
  filter_upwards [coe_extend f, hneg.quasiMeasurePreserving.ae_eq_comp (coe_extend f)] with x hx hnegx
  change extend f (-x) = extend f x
  exact hnegx.trans ((congrArg f (fold_neg x)).trans hx.symm)

theorem extend_restrict (g : LineL2) (hg : IsEven g) : extend (restrict g) = g := by
  apply Lp.ext
  filter_upwards [coe_extend (restrict g), quasi_fold.ae_eq_comp (coe_restrict g), hg]
    with x h₁ h₂ hx
  have he : g (axis (fold x)) = g x := by
    rcases axis_fold_eq x with h | h
    · rw [h]
    · rw [h]
      exact hx
  exact h₁.trans (h₂.trans he)

theorem mem_range_extend_iff (g : LineL2) :
    g ∈ Set.range extend ↔ IsEven g := by
  constructor
  · rintro ⟨f, rfl⟩
    exact even_extend f
  · intro h
    exact ⟨restrict g, extend_restrict g h⟩

theorem isometry_apply (f : HalfL2) : isometry f = (Real.sqrt 2)⁻¹ • extend f := rfl

theorem coe_isometry (f : HalfL2) :
    (isometry f : Line → ℝ) =ᵐ[ν] fun x ↦ (Real.sqrt 2)⁻¹ * f (fold x) := by
  rw [isometry_apply]
  filter_upwards [Lp.coeFn_smul (Real.sqrt 2)⁻¹ (extend f), coe_extend f] with x hs he
  exact hs.trans (congrArg ((Real.sqrt 2)⁻¹ * ·) he)

theorem inner_isometry (f g : HalfL2) :
    ⟪isometry f, isometry g⟫_ℝ = ⟪f, g⟫_ℝ :=
  isometry.inner_map_map f g


theorem isometry_inverse (g : LineL2) (hg : IsEven g) :
    isometry (Real.sqrt 2 • restrict g) = g := by
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  rw [isometry_apply, map_smul, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul, extend_restrict g hg]

theorem mem_range_isometry_iff (g : LineL2) :
    g ∈ Set.range isometry ↔ IsEven g := by
  constructor
  · rintro ⟨f, rfl⟩
    apply (mem_range_extend_iff _).1
    refine ⟨(Real.sqrt 2)⁻¹ • f, ?_⟩
    rw [map_smul, isometry_apply]
  · intro h
    exact ⟨Real.sqrt 2 • restrict g, isometry_inverse g h⟩

theorem inverse_isometry (f : HalfL2) : Real.sqrt 2 • restrict (isometry f) = f :=
  isometry.injective (isometry_inverse _ ((mem_range_isometry_iff _).1 ⟨f, rfl⟩))

end BCCK.ClosedHalfLineEvenExtension

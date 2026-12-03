module

public import BCCK.EuclideanGaussianSmoothCore
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! # Reflection on the original whole-line Gaussian form -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace Topology ContDiff
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.EuclideanGaussianEvenForm

open EuclideanGaussianHeat EuclideanGaussianSource EuclideanGaussianSemigroup
open EuclideanGaussianClosedForm

abbrev Line := Space 1
local notation "ν" => (volume : Measure Line)
abbrev LineL2 := Lp ℝ 2 ν
abbrev Form := SpaceOfForm 1
local notation "j" => inclusion 1
local notation "s" => semigroup 1
local notation "p" => sourceKernel 1
local notation "E" => energy 1
local notation "ρ" => (((1 : ℕ) : ℝ) / 2)
local notation "C" => upperConstant 1
local notation "hc" => continuousOn_sourceKernel 1
local notation "hn" => (properties 1).nonneg
local notation "hm" => (properties 1).mass
local notation "hs" => (fun t (_ : 0 < t) x y ↦ (properties 1).symmetric t x y)
local notation "hu" => uniform_upper 1
local notation "con" => OriginalHeatContraction.norm_apply_le ν p hc hn hm hs ρ C hu s
local notation "sym" => OriginalHeatContraction.inner_operator ν p hc hn hm hs ρ C hu s

theorem neg_measurePreserving : MeasurePreserving (fun x : Line ↦ -x) ν ν :=
  (LinearIsometryEquiv.neg ℝ : Line ≃ₗᵢ[ℝ] Line).measurePreserving

/-- The pullback under negation on genuine line \(L^2\). -/
def reflectL2 : LineL2 →ₗᵢ[ℝ] LineL2 :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x : Line ↦ -x) neg_measurePreserving

theorem coe_reflectL2 (f : LineL2) :
    (reflectL2 f : Line → ℝ) =ᵐ[ν] fun x ↦ f (-x) :=
  Lp.coeFn_compMeasurePreserving f neg_measurePreserving

theorem reflectL2_reflectL2 (f : LineL2) : reflectL2 (reflectL2 f) = f := by
  apply Lp.ext
  filter_upwards [coe_reflectL2 (reflectL2 f),
    neg_measurePreserving.quasiMeasurePreserving.ae_eq_comp (coe_reflectL2 f)] with x h₁ h₂
  exact h₁.trans (h₂.trans (congrArg f (neg_neg x)))

theorem reflectL2_fixed_iff (f : LineL2) :
    reflectL2 f = f ↔ ∀ᵐ x ∂ν, f (-x) = f x := by
  constructor
  · intro h
    have he := (coe_reflectL2 f).symm
    rw [h] at he
    exact he
  · intro h
    exact Lp.ext ((coe_reflectL2 f).trans h)

private theorem kernel_neg (t : ℝ) (ht : 0 < t) (x y : Line) :
    p t (-x) (-y) = p t x y := by
  simp only [sourceKernel, PositiveTimeHeat.zeroExtend_of_pos _ ht,
    EuclideanGaussianHeat.kernel_formula t ht, dist_neg_neg]

theorem operator_reflectL2 (t : ℝ≥0) (f : LineL2) :
    (s).operator t (reflectL2 f) = reflectL2 ((s).operator t f) := by
  by_cases ht : t = 0
  · subst t
    simp only [(s).zero, ContinuousLinearMap.id_apply]
  have hp : 0 < t := pos_iff_ne_zero.mpr ht
  have htp : 0 < (t:ℝ) := NNReal.coe_pos.mpr hp
  apply Lp.ext
  filter_upwards [(s).kernel t hp (reflectL2 f), coe_reflectL2 ((s).operator t f),
    neg_measurePreserving.quasiMeasurePreserving.ae_eq_comp ((s).kernel t hp f)] with x hL hR hK
  change (s).operator t f (-x) = _ at hK
  calc
    _ = ∫ y, p t x y * reflectL2 f y ∂ν := hL
    _ = ∫ y, p t x y * f (-y) ∂ν := by
      apply integral_congr_ae
      filter_upwards [coe_reflectL2 f] with y hy
      rw [hy]
    _ = ∫ y, p t (-x) y * f y ∂ν := by
      simpa only [Function.comp_apply, kernel_neg t htp] using
        neg_measurePreserving.integral_comp
          (LinearIsometryEquiv.neg ℝ : Line ≃ₗᵢ[ℝ] Line).toMeasurableEquiv.measurableEmbedding
          (fun y : Line ↦ p t (-x) y * f y)
    _ = _ := hK.symm.trans hR.symm

theorem finiteEnergy_reflectL2 (t : ℝ) (f : LineL2) :
    SemigroupEnergyEstimates.finiteEnergy (s).operator t (reflectL2 f) =
      SemigroupEnergyEstimates.finiteEnergy (s).operator t f := by
  simp only [SemigroupEnergyEstimates.finiteEnergy, SourceSemigroupKernelSymmetry.extend,
    operator_reflectL2, reflectL2.inner_map_map]

theorem exists_reflect_form (u : Form) :
    ∃ v : Form, j v = reflectL2 (j u) ∧ E v v ≤ E u u :=
  SemigroupClosedEnergy.transfer_contraction (s).operator (s).continuous con sym
    (s).comp (s).zero u (reflectL2 (j u)) (fun t _ ↦ (finiteEnergy_reflectL2 t (j u)).le)

/-- Reflection maps the complete form space to itself with its actual \(L^2\) inclusion. -/
def reflectForm (u : Form) : Form := (exists_reflect_form u).choose

theorem inclusion_reflectForm (u : Form) : j (reflectForm u) = reflectL2 (j u) :=
  (exists_reflect_form u).choose_spec.1

private theorem injective_inclusion : Function.Injective (inclusion 1) :=
  OriginalHeatEnergy.injective_inclusion ν p hc hn hm hs ρ C hu s

theorem reflectForm_reflectForm (u : Form) : reflectForm (reflectForm u) = u := by
  apply injective_inclusion
  rw [inclusion_reflectForm, inclusion_reflectForm, reflectL2_reflectL2]

theorem energy_diag_reflectForm (u : Form) :
    E (reflectForm u) (reflectForm u) = E u u := by
  apply le_antisymm (exists_reflect_form u).choose_spec.2
  have h := (exists_reflect_form (reflectForm u)).choose_spec.2
  change E (reflectForm (reflectForm u)) (reflectForm (reflectForm u)) ≤ _ at h
  rwa [reflectForm_reflectForm] at h

/-- Reflection is an isometry in the original shifted form norm. -/
def reflect : Form →ₗᵢ[ℝ] Form where
  toFun := reflectForm
  map_add' u v := by
    apply injective_inclusion
    simp only [inclusion_reflectForm, map_add]
  map_smul' c u := by
    apply injective_inclusion
    simp only [RingHom.id_apply, inclusion_reflectForm, map_smul]
  norm_map' u := by
    change ‖reflectForm u‖ = ‖u‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [OriginalHeatEnergy.norm_sq ν p hc hn hm hs ρ C hu s,
      OriginalHeatEnergy.norm_sq ν p hc hn hm hs ρ C hu s]
    change ‖j (reflectForm u)‖^2 + E (reflectForm u) (reflectForm u) = ‖j u‖^2 + E u u
    rw [inclusion_reflectForm, reflectL2.norm_map, energy_diag_reflectForm]

theorem inclusion_reflect (u : Form) : j (reflect u) = reflectL2 (j u) :=
  inclusion_reflectForm u

theorem reflect_reflect (u : Form) : reflect (reflect u) = u :=
  reflectForm_reflectForm u

/-- A form vector is fixed by reflection exactly when its inclusion is even almost everywhere. -/
theorem reflect_fixed_iff (u : Form) :
    reflect u = u ↔ ∀ᵐ x ∂ν, j u (-x) = j u x := by
  rw [← reflectL2_fixed_iff, ← inclusion_reflect]
  exact injective_inclusion.eq_iff.symm

end BCCK.EuclideanGaussianEvenForm

module

public import BCCK.GivenSpatialTimeSections
public import BCCK.JointLpVersion

/-! # Joint representatives of the actual regularized solution and its predictable input -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.RegularizedMildReader

/-- A parameterwise convergent original chaos expansion is strongly measurable. -/
theorem stronglyMeasurable_value {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E]
    (f : ℕ → A → E) (v : A → E) (hf : ∀ n, StronglyMeasurable (f n))
    (hv : ∀ a, HasSum (fun n ↦ f n a) (v a)) : StronglyMeasurable v := by
  apply stronglyMeasurable_of_tendsto
    (f := fun n (a : A) ↦ ∑ j ∈ Finset.range n, f j a) atTop
  · intro n
    exact Finset.stronglyMeasurable_fun_sum _ (fun j _ ↦ hf j)
  · exact tendsto_pi_nhds.mpr (fun a ↦ (hv a).tendsto_sum_nat)

section JointField

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] {P : Measure Ω}
  (v : {q : ℝ × X // 0 < q.1} → Lp ℝ 2 P) (hv : StronglyMeasurable v)
  (u₀ : X → ℝ)

/-- One jointly measurable original-noise version, with the literal supplied initial value. -/
def field (q : (ℝ × X) × Ω) : ℝ :=
  if ht : 0 < q.1.1 then JointLpVersion.version P v hv (⟨q.1,ht⟩,q.2)
  else u₀ q.1.2

theorem measurable_field (h₀ : Measurable u₀) : Measurable (field v hv u₀) := by
  let A : Set ((ℝ × X) × Ω) := {q | 0 < q.1.1}
  have hA : MeasurableSet A := measurableSet_lt measurable_const measurable_fst.fst
  have ha : Measurable (fun q : A ↦ (⟨q.val.1,q.property⟩,q.val.2) :
      A → {q : ℝ × X // 0 < q.1} × Ω) := by fun_prop
  have hb : Measurable (fun q : (Aᶜ : Set ((ℝ × X) × Ω)) ↦ u₀ q.val.1.2) :=
    h₀.comp (by fun_prop)
  exact ((JointLpVersion.measurable_version P v hv).comp ha).dite hb hA

theorem field_ae (t : ℝ) (ht : 0 < t) (x : X) :
    (fun ω ↦ field v hv u₀ ((t,x),ω)) =ᵐ[P] v ⟨(t,x),ht⟩ := by
  simpa only [field, dite_eq_left ht] using JointLpVersion.version_ae P v hv ⟨(t,x),ht⟩

end JointField

variable {X H Ω : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (J : H →ₗᵢ[ℝ] Lp ℝ 2 μ) [MeasurableSpace Ω] {P : Measure Ω}
  (D : IsonormalData.Data H Ω P)

local notation "Time" => PAM.HilbertStepEnergy.timeMeasure
local notation "ν" => Measure.prod Time P

/-- Original sample section identities recover the genuine joint real time/sample/space field. -/
theorem physical_of_sections (u : Lp H 2 ν) (g : (ℝ≥0 × Ω) × X → ℝ)
    (hg : Measurable g)
    (h : ∀ᵐ q ∂Measure.prod Time μ,
      (GivenSpatialTimeSections.read μ J D u q : Ω → ℝ) =ᵐ[P]
        fun ω ↦ g ((q.1,ω),q.2)) :
    letI : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
    HilbertFieldRealization.product ν μ J u =ᵐ[Measure.prod ν μ] g := by
  let _ : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  let F := HilbertFieldRealization.product ν μ J u
  let E := SampleL2Sections.shuffle (A := ℝ≥0) (Ω := Ω) (X := X)
  have hE := SampleL2Sections.measurePreserving_shuffle Time P μ
  have hcomp : F ∘ E =ᵐ[Measure.prod (Measure.prod Time μ) P] g ∘ E := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      ((Lp.stronglyMeasurable F).measurable.comp E.measurable) (hg.comp E.measurable))).2
    filter_upwards [GivenSpatialTimeSections.read_sections μ J D u, h] with q hq hx
    exact hq.symm.trans hx
  have he := (hE.symm E).quasiMeasurePreserving.ae_eq_comp hcomp
  filter_upwards [he] with q hq
  change F (E (E.symm q)) = g (E (E.symm q)) at hq
  exact (E.apply_symm_apply q) ▸ hq

end BCCK.RegularizedMildReader

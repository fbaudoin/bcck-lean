module
public import BCCK.FormCapacity
public import Mathlib.Topology.Order.Lattice
/-! # Quasi-continuous zero classes vanish outside capacity zero

Open-set variational tests are unchanged by null modifications of the open set.
Relative continuity outside an open exceptional set extends the nonzero set to
an open set differing from that exception only by a null set. Arbitrarily small
capacity covers then imply that a quasi-continuous zero class vanishes q.e.
No regularity, process hitting theorem, completeness or full support is assumed.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace BCCK.FormCapacityQuasiZero
variable {X V : Type*} [TopologicalSpace X] [MeasurableSpace X]
  (μ : Measure X) [NormedAddCommGroup V] [NormedSpace ℝ V]
  (j : V →L[ℝ] Lp ℝ 2 μ)

omit [TopologicalSpace X] in
theorem testCapacity_congr {A B : Set X} (h : A =ᵐ[μ] B) :
    FormCapacity.testCapacity μ j A = FormCapacity.testCapacity μ j B := by
  unfold FormCapacity.testCapacity
  rw [Measure.restrict_congr_set h]

theorem capacity_open_congr {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (h : A =ᵐ[μ] B) : FormCapacity.capacity μ j A = FormCapacity.capacity μ j B := by
  rw [FormCapacity.capacity_open μ j A hA,FormCapacity.capacity_open μ j B hB]
  exact testCapacity_congr μ j h

theorem capacity_nonzero_le (g : X → ℝ) (hg : g =ᵐ[μ] 0)
    (U : Set X) (hU : IsOpen U) (hc : ContinuousOn g Uᶜ) :
    FormCapacity.capacity μ j {x | g x ≠ 0} ≤ FormCapacity.capacity μ j U := by
  have ho : IsOpen {x : {x // x ∈ Uᶜ} | g x ≠ 0} :=
    (isClosed_singleton.isOpen_compl.preimage
      (continuousOn_iff_continuous_domRestrict.mp hc))
  obtain ⟨O,hO,he⟩ := isOpen_induced_iff.mp ho
  have he' (x : X) (hx : x ∈ Uᶜ) : x ∈ O ↔ g x ≠ 0 := by
    have hh := congrArg (fun A : Set {x // x ∈ Uᶜ} ↦ (⟨x,hx⟩ : {x // x ∈ Uᶜ}) ∈ A) he
    exact iff_of_eq hh
  have hsub : {x | g x ≠ 0} ⊆ U ∪ O := by
    intro x hx
    by_cases hu : x ∈ U
    · exact Or.inl hu
    · exact Or.inr ((he' x hu).mpr hx)
  have hae : U ∪ O =ᵐ[μ] U := by
    filter_upwards [hg] with x hx
    apply propext
    constructor
    · rintro (hu | ho)
      · exact hu
      · by_contra hu
        exact ((he' x hu).mp ho) hx
    · exact Or.inl
  exact (FormCapacity.capacity_mono μ j hsub).trans_eq
    (capacity_open_congr μ j (hU.union hO) hU hae)

theorem capacity_nonzero_zero (g : X → ℝ) (hg : g =ᵐ[μ] 0)
    (hqc : ∀ ε : ℝ, 0 < ε → ∃ U : Set X, IsOpen U ∧
      FormCapacity.capacity μ j U ≤ ENNReal.ofReal (ε^2) ∧ ContinuousOn g Uᶜ) :
    FormCapacity.capacity μ j {x | g x ≠ 0} = 0 := by
  have ht : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (((1/2 : ℝ)^n)^2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.ofReal_zero,zero_pow (by decide : 2 ≠ 0)] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
          (by norm_num : (1/2 : ℝ) < 1)).pow 2)
  apply le_antisymm _ zero_le
  apply ge_of_tendsto ht
  apply Eventually.of_forall
  intro n
  obtain ⟨U,hU,hcap,hcont⟩ := hqc ((1/2)^n) (by positivity)
  exact (capacity_nonzero_le μ j g hg U hU hcont).trans hcap

/-- A nonnegative spatial class has a nonnegative quasi-continuous version outside capacity zero. -/
theorem capacity_negative_zero (g : X → ℝ) (hg : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hqc : ∀ ε : ℝ, 0 < ε → ∃ U : Set X, IsOpen U ∧
      FormCapacity.capacity μ j U ≤ ENNReal.ofReal (ε^2) ∧ ContinuousOn g Uᶜ) :
    FormCapacity.capacity μ j {x | g x < 0} = 0 := by
  have hz : (fun x ↦ min (g x) 0) =ᵐ[μ] 0 := by
    filter_upwards [hg] with x hx
    exact min_eq_right hx
  have hq : ∀ ε : ℝ, 0 < ε → ∃ U : Set X, IsOpen U ∧
      FormCapacity.capacity μ j U ≤ ENNReal.ofReal (ε^2) ∧
        ContinuousOn (fun x ↦ min (g x) 0) Uᶜ := by
    intro ε hε
    obtain ⟨U,hU,hcap,hcont⟩ := hqc ε hε
    exact ⟨U,hU,hcap,hcont.inf continuousOn_const⟩
  have he : {x | min (g x) 0 ≠ 0} = {x | g x < 0} := by
    ext x
    constructor
    · intro hx
      exact lt_of_not_ge (fun h ↦ hx (min_eq_right h))
    · intro hx he
      rw [min_eq_left hx.le] at he
      exact hx.ne he
  rw [← he]
  exact capacity_nonzero_zero μ j _ hz hq
end BCCK.FormCapacityQuasiZero

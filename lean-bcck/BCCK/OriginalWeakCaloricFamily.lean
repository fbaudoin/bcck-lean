module
public import BCCK.ParabolicHarnackCylinders
public import BCCK.RegularFormCutoff
public import BCCK.LocalCaloricL2
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Weak caloric functions on the original strongly local form -/

@[expose] public section
open Filter MeasureTheory Set
open scoped Topology ENNReal InnerProductSpace
noncomputable section

namespace BCCK.OriginalWeakCaloricFamily
open SourceDirichletFormContract LocalCaloricL2

variable {X V : Type*} [MetricSpace X] [MeasurableSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (μ : Measure X) (j : V →L[ℝ] Lp ℝ 2 μ)

local notation "loc[" U "]" => restrictLE (Measure.restrict_le_self (μ := μ) (s := U))

/-- The source part-form tests are the shifted-form norm closure of the
original form vectors with compact support inside the indicated open set. -/
def tests (U : Set X) : Set V :=
  closure {v | IsCompact (support μ (j v)) ∧ support μ (j v) ⊆ U}

/-- The function is represented on each time section by an original form
vector. Its time derivative is weak in the original restricted spatial L², and
solves the original part-form equation. -/
def IsCaloric (I : Set ℝ) (U : Set X) (u : ℝ × X → ℝ) : Prop :=
  ∃ v : ℝ → V,
    (∀ t ∈ I, (j (v t) : X → ℝ) =ᵐ[μ.restrict U] fun x ↦ u (t,x)) ∧
    ∀ t ∈ I, ∃ w : Lp ℝ 2 (μ.restrict U),
      (∀ g : Lp ℝ 2 (μ.restrict U), HasDerivWithinAt (fun a ↦ inner ℝ (loc[U] (j (v a))) g)
        (inner ℝ w g) I t) ∧
      ∀ h ∈ tests μ j U, inner ℝ w (loc[U] (j h))+ClosedFormAssociation.energy j (v t) h = 0

variable [BorelSpace X] [HereditarilyLindelofSpace X]

/-- Original compact-support tests and their form-norm limits are unchanged
by restricting a measure to any set containing their support. -/
theorem inner_restrict_tests {U : Set X} {ρ : Measure X} (hρ : ρ ≤ μ)
    (w : Lp ℝ 2 ρ) {g : V} (hg : g ∈ tests μ j U)
    {ν : Measure X} (hν : ν ≤ ρ) (hEq : ρ.restrict U = ν) :
    inner ℝ (restrictLE hν w) (restrictLE (hν.trans hρ) (j g)) =
      inner ℝ w (restrictLE hρ (j g)) := by
  subst ν
  let T : Set V := {h | inner ℝ (restrictLE hν w) (restrictLE (hν.trans hρ) (j h)) =
    inner ℝ w (restrictLE hρ (j h))}
  change g ∈ T
  apply closure_minimal _ _ hg
  · intro h hh
    have hzero : ∀ᵐ x ∂ρ, x ∉ U → restrictLE hρ (j h) x = 0 := by
      filter_upwards [restrictLE_ae hρ (j h),
        (ae_zero_off_support μ (j h)).filter_mono (ae_mono hρ)]
        with x hx hz hnot
      exact hx.trans (hz fun hs ↦ hnot (hh.2 hs))
    simpa only [T, Set.mem_ofPred_eq, restrictLE_comp] using
      inner_restrict_of_ae_zero U w (restrictLE hρ (j h)) hzero
  · change IsClosed {h : V | inner ℝ (restrictLE hν w) (restrictLE (hν.trans hρ) (j h)) =
          inner ℝ w (restrictLE hρ (j h))}
    apply isClosed_eq <;> fun_prop

theorem inner_local_global_tests {U : Set X} (w : Lp ℝ 2 μ) {g : V}
    (hg : g ∈ tests μ j U) : inner ℝ (loc[U] w) (loc[U] (j g)) = inner ℝ w (j g) := by
  have he := inner_restrict_tests μ j (ρ := μ) le_rfl w hg Measure.restrict_le_self rfl
  have hid : restrictLE (le_rfl : μ ≤ μ) (j g) = j g :=
    Lp.ext (restrictLE_ae le_rfl (j g))
  rwa [hid] at he

theorem restrict {I J : Set ℝ} {U W : Set X} {u : ℝ × X → ℝ}
    (hIJ : I ⊆ J) (hUW : U ⊆ W) (hu : IsCaloric μ j J W u) : IsCaloric μ j I U u := by
  obtain ⟨v,hv,hd⟩ := hu
  let hμ : μ.restrict U ≤ μ.restrict W := Measure.restrict_mono hUW le_rfl
  refine ⟨v,fun t ht ↦ (hv t (hIJ ht)).filter_mono (ae_mono hμ),?_⟩
  intro t ht
  obtain ⟨w,hwd,hwe⟩ := hd t (hIJ ht)
  refine ⟨restrictLE hμ w,?_,?_⟩
  · intro g
    simpa only [restrictLE_comp] using
      weakDerivative_restrict hμ (fun q ↦ loc[W] (j (v q))) w I t
        (fun h ↦ (hwd h).mono hIJ) g
  · intro g hg
    rw [inner_restrict_tests μ j Measure.restrict_le_self w hg hμ
      (Measure.restrict_restrict_of_subset hUW)]
    apply hwe g
    have htests : tests μ j U ⊆ tests μ j W := by
      unfold tests
      apply closure_mono
      intro z hz
      exact ⟨hz.1,hz.2.trans hUW⟩
    exact htests hg

variable [ProperSpace X] [μ.IsOpenPosMeasure] (hreg : Regular μ j)
  (hmark : Markovian μ j) (hlocal : StronglyLocal μ j)

include hreg hmark hlocal in
private theorem constant_on_ball (x : X) (R : ℝ) :
    ∃ v : V, (j v : X → ℝ) =ᵐ[μ.restrict (Metric.ball x R)] (fun _ ↦ (1:ℝ)) ∧
      ∀ h ∈ tests μ j (Metric.ball x R), ClosedFormAssociation.energy j v h = 0 := by
  obtain ⟨v,f,hvf,_,hEq,_,hCompact,_⟩ := RegularFormCutoff.exists_cutoff μ j hreg hmark
    (isCompact_closedBall x R) isOpen_univ (subset_univ _)
  have hv : ∀ᵐ y ∂μ, y ∈ Metric.ball x R → j v y = (1:ℝ) := by
    filter_upwards [hvf] with y hy hyB
    exact hy.trans (hEq (Metric.ball_subset_closedBall hyB))
  refine ⟨v,(ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr hv,?_⟩
  intro w hw
  have hclosed : IsClosed {w : V | ClosedFormAssociation.energy j v w = 0} := by
    apply isClosed_eq _ continuous_const
    unfold ClosedFormAssociation.energy
    fun_prop
  apply closure_minimal _ hclosed hw
  intro g hg
  exact hlocal v g hCompact hg.1 (Metric.ball x R) Metric.isOpen_ball hg.2 1 hv

include hreg hmark hlocal in
/-- Linear combinations with constants use the same original form.
Locality makes a genuine compact cutoff invisible to every interior test. -/
theorem affine {I : Set ℝ} {x : X} {R : ℝ} {u : ℝ × X → ℝ}
    (hu : IsCaloric μ j I (Metric.ball x R) u) (a b : ℝ) :
    IsCaloric μ j I (Metric.ball x R) (fun p ↦ a*u p+b) := by
  obtain ⟨k,hk,hke⟩ := constant_on_ball μ j hreg hmark hlocal x R
  obtain ⟨v,hv,hd⟩ := hu
  refine ⟨fun t ↦ a • v t+b • k,?_,?_⟩
  · intro t ht
    rw [map_add,map_smul,map_smul]
    have hμ := ae_mono (Measure.restrict_le_self (μ := μ) (s := Metric.ball x R))
    filter_upwards [hv t ht,hk,(Lp.coeFn_add (a • j (v t)) (b • j k)).filter_mono hμ,
      (Lp.coeFn_smul a (j (v t))).filter_mono hμ,(Lp.coeFn_smul b (j k)).filter_mono hμ]
      with y hy hky hsum ha hby
    change ((a • j (v t) + b • j k : Lp ℝ 2 μ) : X → ℝ) y = a*u (t,y)+b
    rw [hsum,Pi.add_apply,ha,hby,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,hy,hky,mul_one]
  · intro t ht
    obtain ⟨w,hwd,hwe⟩ := hd t ht
    refine ⟨a • w,?_,?_⟩
    · intro g
      simpa only [map_add,map_smul,inner_add_left,real_inner_smul_left] using
        ((hwd g).const_mul a).add_const (b*inner ℝ (loc[Metric.ball x R] (j k)) g)
    · intro g hg
      rw [real_inner_smul_left,energy_add_left,energy_smul_left,energy_smul_left,hke g hg,mul_zero,add_zero]
      rw [← mul_add,hwe g hg,mul_zero]

include hreg hmark hlocal in
/-- The weak caloric family is built directly from the actual shifted form. -/
def family : ParabolicHarnackCylinders.CaloricFamily X where
  caloric := IsCaloric μ j
  restrict := restrict μ j
  affine _ hu a b := affine μ j hreg hmark hlocal hu a b

end BCCK.OriginalWeakCaloricFamily

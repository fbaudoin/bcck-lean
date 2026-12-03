module
public import BCCK.SourceFormQuasiContinuity
public import BCCK.SourceFormCompactCore
public import BCCK.FastDenseApproximation
public import BCCK.OriginalFormQuasiAlgebra
/-! # Original compact-part representatives vanish quasi-everywhere outside

Fast approximants in the actual original form norm preserve their literal exterior
zero values. Their genuine capacity-tail construction yields a quasi-continuous
representative zero at every exterior point, including the sphere. Uniqueness
then gives capacity-zero exterior discrepancy for any other quasi-continuous
representative. No process polar-hitting correspondence is assumed or concluded.
-/
@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace BCCK.FastClosureApproximation
variable {V : Type*} [NormedAddCommGroup V]

/-- A point in an actual norm closure has fast approximants in the same set. -/
theorem exists_sequence (D : Set V) (u : V) (hu : u ∈ closure D) :
    ∃ v : ℕ → V, (∀ n, v n ∈ D) ∧ Tendsto v atTop (𝓝 u) ∧
      Summable (fun n ↦ ((1/2 : ℝ)^n)⁻¹ * ‖v n-v (n+1)‖) := by
  choose v hv hd using fun n : ℕ ↦ (Metric.mem_closure_iff.mp hu) ((1/8 : ℝ)^n)
    (by positivity : 0 < (1/8 : ℝ)^n)
  have hnorm (n : ℕ) : ‖v n-u‖ ≤ (1/8 : ℝ)^n := by
    simpa only [dist_eq_norm, norm_sub_rev] using (hd n).le
  have ht : Tendsto (fun n : ℕ ↦ (1/8 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hvlim : Tendsto v atTop (𝓝 u) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hnorm ht
  refine ⟨v,hv,hvlim,?_⟩
  have hsum : Summable (fun n : ℕ ↦ (9/8 : ℝ)*(1/4 : ℝ)^n) :=
    (summable_geometric_of_abs_lt_one (by norm_num : |(1/4 : ℝ)| < 1)).mul_left _
  apply Summable.of_nonneg_of_le (fun n ↦ by positivity) _ hsum
  intro n
  calc
    ((1/2 : ℝ)^n)⁻¹ * ‖v n-v (n+1)‖ ≤
        ((1/2 : ℝ)^n)⁻¹ * (‖v n-u‖+‖v (n+1)-u‖) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [norm_sub_rev (u : V) (v (n+1))] using
        norm_sub_le_norm_sub_add_norm_sub (v n) u (v (n+1))
    _ ≤ ((1/2 : ℝ)^n)⁻¹ * ((1/8 : ℝ)^n+(1/8 : ℝ)^(n+1)) := by
      gcongr
      · exact hnorm n
      · exact hnorm (n+1)
    _ = (9/8 : ℝ)*(1/4 : ℝ)^n := by
      rw [pow_succ]
      have he : (1/8 : ℝ)^n = (1/2 : ℝ)^n*(1/4 : ℝ)^n := by
        rw [← mul_pow]; norm_num
      rw [he]
      field_simp
      ring
end BCCK.FastClosureApproximation

namespace BCCK.FastLimitZero
/-- The selected fast limit retains a literal common zero. -/
theorem value_zero {X : Type*} (f : ℕ → X → ℝ) (x : X) (hz : ∀ n, f n x=0) :
    FastContinuousSequence.value f x = 0 := by
  have ht : Tendsto (fun n ↦ f n x) atTop (𝓝 0) := by
    simpa only [hz] using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0:ℝ)) atTop (𝓝 0))
  exact tendsto_nhds_unique (FastContinuousSequence.tendsto_value f x ⟨0,ht⟩) ht
end BCCK.FastLimitZero

namespace BCCK.SourceFormPartQuasiContinuity
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t > 0, ∀ x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  (s : SourceHeatKernelProperties.SemigroupData μ p)
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (j : V →L[ℝ] Lp ℝ 2 μ) (hj : Function.Injective j)
  (hassoc : ∀ f a : Lp ℝ 2 μ, (f,a) ∈ s.generator.graph ↔
    ClosedFormAssociation.WeakGraph j f a)
local notation "con" => OriginalHeatContraction.norm_apply_le μ p hp hn hmass hsym r C hu s
local notation "sym" => OriginalHeatContraction.inner_operator μ p hp hn hmass hsym r C hu s
local notation "F" => OriginalHeatEnergy.Space μ p hp hn hmass hsym r C hu s


local notation "L" => SourceClosedFormAssociation.identification
  μ p hp hn hmass hsym r C hu s j hassoc
local notation "ι" => OriginalHeatEnergy.inclusion μ p hp hn hmass hsym r C hu s


include hp hn hmass hsym hu hj hassoc in
/-- Constrained continuous core approximants give a constrained quasi-continuous version. -/
theorem exists_version (S : Set X) (D : Set V)
    (hDrep : ∀ v ∈ D, ∃ f : X → ℝ, Continuous f ∧ (j v : X → ℝ) =ᵐ[μ] f ∧
      ∀ x, x ∉ S → f x=0) (u : V) (hmem : u ∈ closure D) :
    ∃ g : X → ℝ, g =ᵐ[μ] (j u : X → ℝ) ∧
      (∀ ε : ℝ, 0 < ε → ∃ U : Set X, IsOpen U ∧
        FormCapacity.capacity μ j U ≤ ENNReal.ofReal (ε^2) ∧ ContinuousOn g Uᶜ) ∧
      (∀ x, x ∉ S → g x=0) := by
  have hs := SourceClosedFormAssociation.surjective_identification
    μ p hp hn hmass hsym r C hu s j hj hassoc
  obtain ⟨a,ha⟩ := hs u
  obtain ⟨v,hv,hlim,hfast⟩ := FastClosureApproximation.exists_sequence D u hmem
  choose w hw using fun n ↦ hs (v n)
  choose f hf hrep hzero using fun n ↦ hDrep (v n) (hv n)
  have hrep' (n : ℕ) : (ι (w n) : X → ℝ) =ᵐ[μ] f n := by
    rw [← SourceClosedFormAssociation.identification_ambient
      μ p hp hn hmass hsym r C hu s j hassoc,hw]
    exact hrep n
  have hnorm (n : ℕ) : ‖w n-a‖ = ‖v n-u‖ := by
    rw [← (L).norm_map,map_sub,hw,ha]
  have hconv : Tendsto w atTop (𝓝 a) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [hnorm] using tendsto_iff_norm_sub_tendsto_zero.mp hlim
  have hsum : Summable (fun n ↦
      (OriginalAbsoluteCapacityTest.scale n)⁻¹ * ‖w n-w (n+1)‖) := by
    have he (n : ℕ) : ‖w n-w (n+1)‖ = ‖v n-v (n+1)‖ := by
      rw [← (L).norm_map,map_sub,hw,hw]
    simpa only [he,OriginalAbsoluteCapacityTest.scale] using hfast
  refine ⟨FastContinuousSequence.value f,?_,?_,?_⟩
  · have h := OriginalFormQuasiContinuity.representative
      μ p hp hn hmass hsym r C hu s w f hf hrep' hsum a hconv
    rwa [← SourceClosedFormAssociation.identification_ambient
      μ p hp hn hmass hsym r C hu s j hassoc,ha] at h
  · intro ε hε
    obtain ⟨U,hU,hcap,hcont⟩ := OriginalFormQuasiContinuity.small_open_continuity
      μ p hp hn hmass hsym r C hu s w f hf hrep' hsum ε hε
    refine ⟨U,hU,?_,hcont⟩
    rwa [OriginalFormCapacity.capacity_eq_given
      μ p hp hn hmass hsym r C hu s j hj hassoc] at hcap

  · intro x hx
    exact FastLimitZero.value_zero f x (fun n ↦ hzero n x hx)
include hp hn hmass hsym hu hj hassoc in
/-- The genuine compact-interior part has a version zero at every exterior point. -/
theorem exists_part_version (z : X) (R : ℝ) (u : V)
    (hmem : u ∈ (SourceFormCompactCore.core
      μ p hp hn hmass hsym r C hu s j hassoc z R).topologicalClosure) :
    ∃ g : X → ℝ, g =ᵐ[μ] (j u : X → ℝ) ∧
      (∀ ε : ℝ, 0 < ε → ∃ U : Set X, IsOpen U ∧
        FormCapacity.capacity μ j U ≤ ENNReal.ofReal (ε^2) ∧ ContinuousOn g Uᶜ) ∧
      (∀ x, x ∉ Metric.ball z R → g x=0) := by
  apply exists_version μ p hp hn hmass hsym r C hu s j hj hassoc
    (Metric.ball z R)
    (SourceFormCompactCore.core μ p hp hn hmass hsym r C hu s j hassoc z R : Set V) _ u hmem
  intro v hv
  obtain ⟨A,hAc,hAS,f,hfc,hf,hfz,hrep⟩ :=
    (SourceFormCompactCore.mem_core_iff μ p hp hn hmass hsym r C hu s j hj hassoc z R v).mp hv
  refine ⟨f,hfc,?_,?_⟩
  · rw [hrep]
    exact hf.coeFn_toLp
  · intro x hx
    exact hfz x (fun h ↦ hx (hAS h))
include hp hn hmass hsym hu hj hassoc in
/-- Same-class original-form quasi-continuous versions agree outside capacity zero. -/
theorem uniqueness_given (f g : X → ℝ) (he : f =ᵐ[μ] g)
    (hf : ∀ ε : ℝ, 0 < ε → ∃ U : Set X, IsOpen U ∧
      FormCapacity.capacity μ j U ≤ ENNReal.ofReal (ε^2) ∧ ContinuousOn f Uᶜ)
    (hg : ∀ ε : ℝ, 0 < ε → ∃ U : Set X, IsOpen U ∧
      FormCapacity.capacity μ j U ≤ ENNReal.ofReal (ε^2) ∧ ContinuousOn g Uᶜ) :
    FormCapacity.capacity μ j {x | f x ≠ g x} = 0 := by
  have hf' : ∀ ε : ℝ, 0 < ε → ∃ U : Set X, IsOpen U ∧
      OriginalFormCapacity.capacity μ p hp hn hmass hsym r C hu s U ≤
        ENNReal.ofReal (ε^2) ∧ ContinuousOn f Uᶜ := by
    simpa only [OriginalFormCapacity.capacity_eq_given
      μ p hp hn hmass hsym r C hu s j hj hassoc] using hf
  have hg' : ∀ ε : ℝ, 0 < ε → ∃ U : Set X, IsOpen U ∧
      OriginalFormCapacity.capacity μ p hp hn hmass hsym r C hu s U ≤
        ENNReal.ofReal (ε^2) ∧ ContinuousOn g Uᶜ := by
    simpa only [OriginalFormCapacity.capacity_eq_given
      μ p hp hn hmass hsym r C hu s j hj hassoc] using hg
  have hz := OriginalFormQuasiAlgebra.uniqueness μ p hp hn hmass hsym r C hu s f g he hf' hg'
  simpa only [OriginalFormCapacity.capacity_eq_given
      μ p hp hn hmass hsym r C hu s j hj hassoc] using hz
include hp hn hmass hsym hu hj hassoc in
/-- Any quasi-continuous compact-part version is zero quasi-everywhere on the full exterior. -/
theorem part_boundary_capacity_zero (z : X) (R : ℝ) (u : V)
    (hmem : u ∈ (SourceFormCompactCore.core
      μ p hp hn hmass hsym r C hu s j hassoc z R).topologicalClosure)
    (f : X → ℝ) (he : f =ᵐ[μ] (j u : X → ℝ))
    (hf : ∀ ε : ℝ, 0 < ε → ∃ U : Set X, IsOpen U ∧
      FormCapacity.capacity μ j U ≤ ENNReal.ofReal (ε^2) ∧ ContinuousOn f Uᶜ) :
    FormCapacity.capacity μ j {x | x ∉ Metric.ball z R ∧ f x ≠ 0} = 0 := by
  obtain ⟨g,hg,hqc,hzero⟩ := exists_part_version
    μ p hp hn hmass hsym r C hu s j hj hassoc z R u hmem
  have hz := uniqueness_given
    μ p hp hn hmass hsym r C hu s j hj hassoc f g (he.trans hg.symm) hf hqc
  have hs : {x | x ∉ Metric.ball z R ∧ f x ≠ 0} ⊆ {x | f x ≠ g x} := by
    intro x hx
    change f x ≠ g x
    rw [hzero x hx.1]
    exact hx.2
  exact le_antisymm ((FormCapacity.capacity_mono μ j hs).trans_eq hz) zero_le
end BCCK.SourceFormPartQuasiContinuity

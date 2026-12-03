module
public import BCCK.OriginalAbsoluteCapacityTest
public import BCCK.FormCapacityApproximateTest
public import BCCK.FormCapacityQuasiZero
public import BCCK.FormCapacityTail
public import BCCK.FormCapacityMeasure
/-! # Differences and q.e. uniqueness of actual original-form versions

Normal contraction makes genuine near-minimal open tests nonnegative. Their
actual sums bound exceptional cover unions, proving quasi-continuity of the
difference. The zero-class capacity theorem then yields q.e. uniqueness of
same-L² quasi-continuous original-form representatives. No hitting premise or
boundary restriction rule is used.
-/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped Topology NNReal ENNReal InnerProductSpace
noncomputable section
namespace BCCK.OriginalFormQuasiAlgebra
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t > 0, ∀ x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  (s : SourceHeatKernelProperties.SemigroupData μ p)
local notation "con" => OriginalHeatContraction.norm_apply_le μ p hp hn hmass hsym r C hu s
local notation "sym" => OriginalHeatContraction.inner_operator μ p hp hn hmass hsym r C hu s
local notation "F" => OriginalHeatEnergy.Space μ p hp hn hmass hsym r C hu s
local notation "j" => OriginalHeatEnergy.inclusion μ p hp hn hmass hsym r C hu s
local notation "E" => OriginalHeatEnergy.energy μ p hp hn hmass hsym r C hu s
local notation "N" => DominatedKernelNormalContraction.normalMap μ

local notation "Abs" => OriginalAbsoluteCapacityTest.absolute μ p hp hn hmass hsym r C hu s
local notation "cap" => OriginalFormCapacity.capacity μ p hp hn hmass hsym r C hu s

/-- Actual original normal contraction makes a near-minimal open test nonnegative. -/
theorem exists_nonneg_test (U : Set X) (hU : IsOpen U) (δ : ℝ) (hδ : 0 < δ)
    (hc : cap U < ENNReal.ofReal (δ^2)) :
    ∃ v : F, (∀ᵐ x ∂μ, 0 ≤ (j v : X → ℝ) x) ∧
      (∀ᵐ x ∂μ.restrict U, 1 ≤ (j v : X → ℝ) x) ∧ ‖v‖ < δ := by
  obtain ⟨v,ht,hv⟩ := FormCapacityApproximateTest.exists_test μ j U hU δ hδ hc
  have he := OriginalAbsoluteCapacityTest.absolute_ae μ p hp hn hmass hsym r C hu s v
  refine ⟨Abs v,?_,?_,?_⟩
  · filter_upwards [he] with x hx
    rw [hx]
    exact abs_nonneg _
  · filter_upwards [ae_restrict_of_ae he,ht] with x hx hy
    rw [hx]
    exact hy.trans (le_abs_self _)
  · exact (OriginalAbsoluteCapacityTest.norm_absolute_le
      μ p hp hn hmass hsym r C hu s v).trans_lt hv

/-- Quasi-continuity is stable under differences through actual positive union tests. -/
theorem difference (f g : X → ℝ)
    (hf : ∀ ε : ℝ, 0 < ε → ∃ U : Set X, IsOpen U ∧
      cap U ≤ ENNReal.ofReal (ε^2) ∧ ContinuousOn f Uᶜ)
    (hg : ∀ ε : ℝ, 0 < ε → ∃ U : Set X, IsOpen U ∧
      cap U ≤ ENNReal.ofReal (ε^2) ∧ ContinuousOn g Uᶜ) :
    ∀ ε : ℝ, 0 < ε → ∃ U : Set X, IsOpen U ∧
      cap U ≤ ENNReal.ofReal (ε^2) ∧ ContinuousOn (fun x ↦ f x-g x) Uᶜ := by
  intro ε hε
  obtain ⟨U,hU,hcapU,hfU⟩ := hf (ε/8) (by positivity)
  obtain ⟨W,hW,hcapW,hgW⟩ := hg (ε/8) (by positivity)
  have hlt : ENNReal.ofReal ((ε/8)^2) < ENNReal.ofReal ((ε/4)^2) := by
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    nlinarith [sq_pos_of_pos hε]
  obtain ⟨u,hpu,htu,hnu⟩ := exists_nonneg_test μ p hp hn hmass hsym r C hu s
    U hU (ε/4) (by positivity) (hcapU.trans_lt hlt)
  obtain ⟨v,hpv,htv,hnv⟩ := exists_nonneg_test μ p hp hn hmass hsym r C hu s
    W hW (ε/4) (by positivity) (hcapW.trans_lt hlt)
  refine ⟨U ∪ W,hU.union hW,?_,?_⟩
  · exact (FormCapacityApproximateTest.union_bound μ j U W hU hW u v hpu hpv htu htv).trans
      (ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (by positivity) hε.le).mpr (by linarith)))
  · exact (hfU.mono (by intro x hx; exact fun hu ↦ hx (Or.inl hu))).sub
      (hgW.mono (by intro x hx; exact fun hw ↦ hx (Or.inr hw)))

/-- Same-class original quasi-continuous representatives agree outside capacity zero. -/
theorem uniqueness (f g : X → ℝ) (he : f =ᵐ[μ] g)
    (hf : ∀ ε : ℝ, 0 < ε → ∃ U : Set X, IsOpen U ∧
      cap U ≤ ENNReal.ofReal (ε^2) ∧ ContinuousOn f Uᶜ)
    (hg : ∀ ε : ℝ, 0 < ε → ∃ U : Set X, IsOpen U ∧
      cap U ≤ ENNReal.ofReal (ε^2) ∧ ContinuousOn g Uᶜ) :
    cap {x | f x ≠ g x} = 0 := by
  have hz : (fun x ↦ f x-g x) =ᵐ[μ] 0 := by
    filter_upwards [he] with x hx
    simp only [hx,sub_self,Pi.zero_apply]
  have hh := FormCapacityQuasiZero.capacity_nonzero_zero μ j _ hz
    (difference μ p hp hn hmass hsym r C hu s f g hf hg)
  change FormCapacity.capacity μ j {x | f x ≠ g x} = 0
  simpa only [sub_ne_zero] using hh
end BCCK.OriginalFormQuasiAlgebra

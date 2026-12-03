module
public import BCCK.OriginalFormInteriorCutoff
public import BCCK.SourceFormCompactCore

/-! # Compact-interior localization in the original given associated form

The actual onto form isometry transfers BOTH honest regularity halves from the
original given shifted-form Hilbert space: density in its true form norm and
uniform approximation of continuous compact scalar functions. Its exact original
L² values are preserved. The verified cutoff/lattice theorem then puts bounded
nonnegative form vectors supported on an inner compact set in the genuine
original compact-interior core closure.

No target core membership, generator-domain truncation stability, boundary
capacity criterion or canonical killed-form identification is assumed.
-/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped Topology NNReal ENNReal InnerProductSpace
noncomputable section
namespace BCCK.SourceFormInteriorLocality
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t > 0, ∀ x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  (s : SourceHeatKernelProperties.SemigroupData μ p)
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (ι : V →L[ℝ] Lp ℝ 2 μ) (hj : Function.Injective ι)
  (hassoc : ∀ f a : Lp ℝ 2 μ, (f,a) ∈ s.generator.graph ↔
    ClosedFormAssociation.WeakGraph ι f a)
local notation "F" => OriginalHeatEnergy.Space μ p hp hn hmass hsym r C hu s

local notation "i" => OriginalHeatEnergy.inclusion μ p hp hn hmass hsym r C hu s
local notation "L" => SourceClosedFormAssociation.identification
  μ p hp hn hmass hsym r C hu s ι hassoc
local notation "onto" => SourceClosedFormAssociation.surjective_identification
  μ p hp hn hmass hsym r C hu s ι hj hassoc
local notation "same" => SourceClosedFormAssociation.identification_ambient
  μ p hp hn hmass hsym r C hu s ι hassoc

include hj in
theorem bounded_compact_support_mem_closure [LocallyCompactSpace X]
    (z : X) (R : ℝ) (K : Set X) (hK : IsCompact K) (hKU : K ⊆ Metric.ball z R)
    (hD : Dense {a : V | ∃ f : X → ℝ, Continuous f ∧ (ι a : X → ℝ) =ᵐ[μ] f})
    (hUniform : ∀ ψ : X → ℝ, Continuous ψ → HasCompactSupport ψ → ∀ ε : ℝ, 0 < ε →
      ∃ (w : V) (f : X → ℝ), Continuous f ∧ HasCompactSupport f ∧
        (ι w : X → ℝ) =ᵐ[μ] f ∧ ∀ x, |f x-ψ x| ≤ ε)
    (v : V) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ᵐ x ∂μ, 0 ≤ ι v x ∧ ι v x ≤ M)
    (hsupp : ∀ᵐ x ∂μ, x ∉ K → ι v x = 0) :
    v ∈ (SourceFormCompactCore.core μ p hp hn hmass hsym r C hu s
      ι hassoc z R).topologicalClosure := by
  have hDF : Dense {a : F | ∃ f : X → ℝ, Continuous f ∧ (i a : X → ℝ) =ᵐ[μ] f} := by
    apply Metric.dense_iff.mpr
    intro a ε hε
    obtain ⟨v,hv,hd⟩ := hD.exists_dist_lt (L a) hε
    obtain ⟨b,hb⟩ := onto v
    refine ⟨b,?_,?_⟩
    · change dist b a < ε
      rw [← (L).dist_map,hb]
      rw [dist_comm]
      exact hd
    · obtain ⟨f,hf,hrep⟩ := hv
      refine ⟨f,hf,?_⟩
      rw [← same b,hb]
      exact hrep
  have hUF : ∀ ψ : X → ℝ, Continuous ψ → HasCompactSupport ψ → ∀ ε : ℝ, 0 < ε →
      ∃ (w : F) (f : X → ℝ), Continuous f ∧ HasCompactSupport f ∧
        (i w : X → ℝ) =ᵐ[μ] f ∧ ∀ x, |f x-ψ x| ≤ ε := by
    intro ψ hc hcompact ε hε
    obtain ⟨v,f,hf,hfc,hrep,happ⟩ := hUniform ψ hc hcompact ε hε
    obtain ⟨w,hw⟩ := onto v
    refine ⟨w,f,hf,hfc,?_,happ⟩
    rw [← same w,hw]
    exact hrep
  obtain ⟨u,huv⟩ := onto v
  have he : i u = ι v := by rw [← same u,huv]
  have hcl := OriginalFormInteriorCutoff.bounded_compact_support_mem_closure
    μ p hp hn hmass hsym r C hu s z R K hK hKU hDF hUF u M hM
    (by rw [he]; exact hbound) (by rw [he]; exact hsupp)
  rw [← huv]
  exact (SourceFormCompactCore.closure_iff μ p hp hn hmass hsym r C hu s ι hassoc z R u).mpr hcl

end BCCK.SourceFormInteriorLocality

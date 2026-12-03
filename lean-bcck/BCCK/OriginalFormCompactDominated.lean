module

public import BCCK.OriginalFormCompactLocalization

/-! # Compactly supported approximations bounded by the original positive form vector -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace BCCK.OriginalFormCompactDominated

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t > 0, ∀ x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  (s : SourceHeatKernelProperties.SemigroupData μ p)

local notation "F" => OriginalHeatEnergy.Space μ p hp hn hmass hsym r C hu s
local notation "j" => OriginalHeatEnergy.inclusion μ p hp hn hmass hsym r C hu s
local notation "mn" => OriginalFormLattice.minimum μ p hp hn hmass hsym r C hu s
local notation "pos" => OriginalFormCompactLocalization.positive μ p hp hn hmass hsym r C hu s

/-- Compact support from the approximant and pointwise domination by the
target are both retained by original form clipping. -/
theorem exists_sequence
    (hD : Dense {a : F | ∃ f : X → ℝ,
      (j a : X → ℝ) =ᵐ[μ] f ∧ Continuous f ∧ HasCompactSupport f})
    (u : F) (hpos : ∀ᵐ x ∂μ, 0 ≤ j u x) :
    ∃ v : ℕ → F, Tendsto v atTop (𝓝 u) ∧
      ∀ n, (∀ᵐ x ∂μ, 0 ≤ j (v n) x ∧ j (v n) x ≤ j u x) ∧
        ∃ K : Set X, IsCompact K ∧ ∀ᵐ x ∂μ, x ∉ K → j (v n) x = 0 := by
  obtain ⟨a,ha,hlim⟩ := mem_closure_iff_seq_limit.mp (hD u)
  let v := fun n ↦ pos (mn (a n) u)
  have hmn := OriginalFormLatticeApproximation.minimum_tendsto μ p hp hn hmass hsym r C hu s
    a u u hlim (ae_of_all _ fun _ ↦ le_rfl)
  refine ⟨v,OriginalFormLatticeApproximation.positive_tendsto μ p hp hn hmass hsym r C hu s
    (fun n ↦ mn (a n) u) u hmn hpos,?_⟩
  intro n
  obtain ⟨f,hrep,_,hK⟩ := ha n
  have hval : (j (v n) : X → ℝ) =ᵐ[μ] fun x ↦ max (min (f x) (j u x)) 0 := by
    filter_upwards [hrep,OriginalFormLattice.minimum_ae μ p hp hn hmass hsym r C hu s (a n) u,
      OriginalFormCompactLocalization.positive_ae μ p hp hn hmass hsym r C hu s (mn (a n) u)]
      with x hx hm hh
    change j (pos (mn (a n) u)) x = max (min (f x) (j u x)) 0
    rw [hh,hm,hx]
  refine ⟨?_,tsupport f,hK,?_⟩
  · filter_upwards [hval,hpos] with x hx hz
    rw [hx]
    exact ⟨le_max_right _ _,max_le (min_le_right _ _) hz⟩
  · filter_upwards [hval] with x hx hnot
    rw [hx,image_eq_zero_of_notMem_tsupport hnot,max_eq_right (min_le_left _ _)]

end BCCK.OriginalFormCompactDominated

module
public import BCCK.OriginalFormTruncation

/-! # Arbitrary signed compact-interior original form vectors localize

Actual zero-preserving bounded normal contractions converge in the TRUE form
norm at every nonnegative target. Each retains the same compact spatial support,
so the verified bounded localization and closedness remove boundedness. Genuine
positive and negative parts retain that support; their exact difference is the
original vector, removing the sign restriction by the closed submodule laws.

Both honest regularity halves and local compactness remain explicit. The compact
set is strictly inside the OPEN ball. There is no outer-boundary support-only
criterion, supplied generator truncation stability or assumed killed-domain
identification.
-/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped Topology NNReal ENNReal InnerProductSpace
noncomputable section
namespace BCCK.OriginalFormCompactLocalization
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
local notation "mx" => OriginalFormLattice.maximum μ p hp hn hmass hsym r C hu s


local notation "tr" => OriginalFormTruncation.truncate μ p hp hn hmass hsym r C hu s
local notation "D" => fun z R ↦ OriginalCompactCore.core μ p hp hn hmass hsym r C hu s z R

def positive (u : F) : F := mx u 0
local notation "pos" => positive μ p hp hn hmass hsym r C hu s

theorem positive_ae (u : F) :
    (j (pos u) : X → ℝ) =ᵐ[μ] fun x ↦ max (j u x) 0 := by
  filter_upwards [OriginalFormLattice.maximum_ae μ p hp hn hmass hsym r C hu s u 0,
    Lp.coeFn_zero ℝ 2 μ] with x hx hz
  simpa only [positive,map_zero,hz,Pi.zero_apply] using hx

theorem neg_ae (u : F) : (j (-u) : X → ℝ) =ᵐ[μ] fun x ↦ -(j u x) := by
  rw [map_neg]
  exact Lp.coeFn_neg (j u)

theorem positive_support (u : F) (K : Set X) (hs : ∀ᵐ x ∂μ, x ∉ K → j u x = 0) :
    ∀ᵐ x ∂μ, x ∉ K → j (pos u) x = 0 := by
  filter_upwards [positive_ae μ p hp hn hmass hsym r C hu s u,hs] with x hx hs hnot
  rw [hx,hs hnot,max_self]

theorem positive_sub_positive_neg (u : F) : pos u-pos (-u) = u := by
  apply OriginalHeatEnergy.injective_inclusion μ p hp hn hmass hsym r C hu s
  rw [map_sub]
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (j (pos u)) (j (pos (-u))),
    positive_ae μ p hp hn hmass hsym r C hu s u,
    positive_ae μ p hp hn hmass hsym r C hu s (-u),
    neg_ae μ p hp hn hmass hsym r C hu s u] with x hs hp hn hneg
  simp only [hs,Pi.sub_apply,hp,hn,hneg]
  by_cases hx : 0 ≤ j u x
  · rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),sub_zero]
  · have hx0 := (lt_of_not_ge hx).le
    rw [max_eq_right hx0,max_eq_left (neg_nonneg.mpr hx0),zero_sub,neg_neg]

variable [LocallyCompactSpace X]

theorem nonnegative_mem_closure
    (hD : Dense {a : F | ∃ f : X → ℝ, Continuous f ∧ (j a : X → ℝ) =ᵐ[μ] f})
    (hUniform : ∀ ψ : X → ℝ, Continuous ψ → HasCompactSupport ψ → ∀ ε : ℝ, 0 < ε →
      ∃ (w : F) (f : X → ℝ), Continuous f ∧ HasCompactSupport f ∧
        (j w : X → ℝ) =ᵐ[μ] f ∧ ∀ x, |f x-ψ x| ≤ ε)
    (z : X) (R : ℝ) (K : Set X)
    (hK : IsCompact K) (hKU : K ⊆ Metric.ball z R)
    (u : F) (hpos : ∀ᵐ x ∂μ, 0 ≤ j u x) (hsupp : ∀ᵐ x ∂μ, x ∉ K → j u x = 0) :
    u ∈ (D z R).topologicalClosure := by
  have ht := OriginalFormTruncation.strong_tendsto μ p hp hn hmass hsym r C hu s u hpos
  apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto ht
  apply Eventually.of_forall
  intro n
  apply OriginalFormInteriorCutoff.bounded_compact_support_mem_closure
    μ p hp hn hmass hsym r C hu s z R K hK hKU hD hUniform (tr n u) ((n : ℝ)+1) (by positivity)
  · filter_upwards [OriginalFormTruncation.truncate_ae μ p hp hn hmass hsym r C hu s n u]
      with x hx
    rw [hx]
    exact ⟨OriginalFormTruncation.scalar_nonneg n _,OriginalFormTruncation.scalar_le n _⟩
  · filter_upwards [hsupp,
      OriginalFormTruncation.truncate_ae μ p hp hn hmass hsym r C hu s n u] with x hs ht hx
    rw [ht,hs hx,OriginalFormTruncation.scalar_zero]

theorem mem_closure
    (hD : Dense {a : F | ∃ f : X → ℝ, Continuous f ∧ (j a : X → ℝ) =ᵐ[μ] f})
    (hUniform : ∀ ψ : X → ℝ, Continuous ψ → HasCompactSupport ψ → ∀ ε : ℝ, 0 < ε →
      ∃ (w : F) (f : X → ℝ), Continuous f ∧ HasCompactSupport f ∧
        (j w : X → ℝ) =ᵐ[μ] f ∧ ∀ x, |f x-ψ x| ≤ ε)
    (z : X) (R : ℝ) (K : Set X)
    (hK : IsCompact K) (hKU : K ⊆ Metric.ball z R)
    (u : F) (hsupp : ∀ᵐ x ∂μ, x ∉ K → j u x = 0) :
    u ∈ (D z R).topologicalClosure := by
  have hneg : ∀ᵐ x ∂μ, x ∉ K → j (-u) x = 0 := by
    filter_upwards [hsupp,neg_ae μ p hp hn hmass hsym r C hu s u] with x hs hn hx
    rw [hn,hs hx,neg_zero]
  have hpos (v : F) : ∀ᵐ x ∂μ, 0 ≤ j (pos v) x := by
    filter_upwards [positive_ae μ p hp hn hmass hsym r C hu s v] with x hx
    rw [hx]
    exact le_max_right _ _
  have h₁ := nonnegative_mem_closure μ p hp hn hmass hsym r C hu s hD hUniform z R K hK hKU
    (pos u) (hpos u) (positive_support μ p hp hn hmass hsym r C hu s u K hsupp)
  have h₂ := nonnegative_mem_closure μ p hp hn hmass hsym r C hu s hD hUniform z R K hK hKU
    (pos (-u)) (hpos (-u)) (positive_support μ p hp hn hmass hsym r C hu s (-u) K hneg)
  have hs := (D z R).topologicalClosure.sub_mem h₁ h₂
  rwa [positive_sub_positive_neg] at hs

end BCCK.OriginalFormCompactLocalization

module

public import BCCK.OriginalFormCompactLocalization

/-! # Domination by an interior part-form vector -/

@[expose] public section
open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section

namespace BCCK.OriginalFormPartIdeal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [LocallyCompactSpace X]
  (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t > 0, ∀ x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  (s : SourceHeatKernelProperties.SemigroupData μ p)

local notation "F" => OriginalHeatEnergy.Space μ p hp hn hmass hsym r C hu s
local notation "j" => OriginalHeatEnergy.inclusion μ p hp hn hmass hsym r C hu s
local notation "mn" => OriginalFormLattice.minimum μ p hp hn hmass hsym r C hu s
local notation "mx" => OriginalFormLattice.maximum μ p hp hn hmass hsym r C hu s
local notation "D[" z "," R "]" => OriginalCompactCore.core μ p hp hn hmass hsym r C hu s z R

omit [LocallyCompactSpace X] in
private theorem minimum_neg (u v : F) : mn (-u) (-v) = -(mx u v) := by
  apply OriginalHeatEnergy.injective_inclusion μ p hp hn hmass hsym r C hu s
  apply Lp.ext
  rw [map_neg]
  filter_upwards [OriginalFormLattice.minimum_ae μ p hp hn hmass hsym r C hu s (-u) (-v),
    OriginalFormLattice.maximum_ae μ p hp hn hmass hsym r C hu s u v,
    OriginalFormCompactLocalization.neg_ae μ p hp hn hmass hsym r C hu s u,
    OriginalFormCompactLocalization.neg_ae μ p hp hn hmass hsym r C hu s v,
    Lp.coeFn_neg (j (mx u v))] with x hmin hmax hnu hnv hng
  simp only [Pi.neg_apply,hmin,hmax,hnu,hnv,hng]
  rcases le_total (j u x) (j v x) with h|h
  · rw [max_eq_right h,min_eq_right (neg_le_neg h)]
  · rw [max_eq_left h,min_eq_left (neg_le_neg h)]

omit [LocallyCompactSpace X] in
private theorem minimum_add_maximum (u v : F) : mn u v + mx u v = u+v := by
  rw [OriginalFormLattice.minimum,OriginalFormLattice.maximum,← smul_add]
  module

omit [LocallyCompactSpace X] in
private theorem minimum_tendsto_of_lower (v : ℕ → F) (w u : F)
    (hv : Tendsto v atTop (𝓝 w)) (hle : ∀ᵐ x ∂μ, j u x ≤ j w x) :
    Tendsto (fun n ↦ mn (v n) u) atTop (𝓝 u) := by
  have hneg : ∀ᵐ x ∂μ, j (-w) x ≤ j (-u) x := by
    filter_upwards [hle,OriginalFormCompactLocalization.neg_ae μ p hp hn hmass hsym r C hu s u,
      OriginalFormCompactLocalization.neg_ae μ p hp hn hmass hsym r C hu s w] with x hx hu hw
    simpa only [hu,hw] using neg_le_neg hx
  have hmin := OriginalFormLatticeApproximation.minimum_tendsto μ p hp hn hmass hsym r C hu s
    (fun n ↦ -v n) (-w) (-u) hv.neg hneg
  simp only [minimum_neg μ p hp hn hmass hsym r C hu s] at hmin
  have hmax := hmin.neg
  simp only [neg_neg] at hmax
  have hsum := (hv.add (tendsto_const_nhds (x := u))).sub hmax
  rw [add_sub_cancel_left] at hsum
  apply hsum.congr
  intro n
  exact sub_eq_of_eq_add ((minimum_add_maximum μ p hp hn hmass hsym r C hu s (v n) u).symm)

/-- The actual form-norm closed ball part is an order ideal for nonnegative
dominated vectors in the original form. The approximating clips have
literal compact support wholly inside the ball. -/
theorem mem_of_dominated
    (hD : Dense {a : F | ∃ f : X → ℝ, Continuous f ∧ (j a : X → ℝ) =ᵐ[μ] f})
    (hUniform : ∀ ψ : X → ℝ, Continuous ψ → HasCompactSupport ψ → ∀ ε : ℝ, 0 < ε →
      ∃ (w : F) (f : X → ℝ), Continuous f ∧ HasCompactSupport f ∧
        (j w : X → ℝ) =ᵐ[μ] f ∧ ∀ x, |f x-ψ x| ≤ ε)
    (z : X) (R : ℝ) (u w : F) (hw : w ∈ (D[z,R]).topologicalClosure)
    (hpos : ∀ᵐ x ∂μ, 0 ≤ j u x) (hle : ∀ᵐ x ∂μ, j u x ≤ j w x) :
    u ∈ (D[z,R]).topologicalClosure := by
  obtain ⟨v,hv,hlim⟩ := mem_closure_iff_seq_limit.mp hw
  have hclip := OriginalFormLatticeApproximation.positive_tendsto μ p hp hn hmass hsym r C hu s
    (fun n ↦ mn (v n) u) u (minimum_tendsto_of_lower μ p hp hn hmass hsym r C hu s v w u hlim hle) hpos
  apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hclip
  apply Eventually.of_forall
  intro n
  obtain ⟨K,hK,hKU,f,_,hf,hzero,hrep⟩ := hv n
  apply OriginalFormCompactLocalization.mem_closure μ p hp hn hmass hsym r C hu s
    hD hUniform z R K hK hKU
  have ha : (j (v n) : X → ℝ) =ᵐ[μ] f := hrep ▸ hf.coeFn_toLp
  filter_upwards [ha,OriginalFormLattice.minimum_ae μ p hp hn hmass hsym r C hu s (v n) u,
    OriginalFormCompactLocalization.positive_ae μ p hp hn hmass hsym r C hu s (mn (v n) u)]
    with x hx hm hp hxK
  change j (OriginalFormCompactLocalization.positive μ p _ hn hmass hsym r C hu s (mn (v n) u)) x = 0
  rw [hp,hm,hx,hzero x hxK]
  exact max_eq_right (min_le_left _ _)

end BCCK.OriginalFormPartIdeal

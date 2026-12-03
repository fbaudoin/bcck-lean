module
public import BCCK.OriginalFormLattice
public import BCCK.HilbertImageConvergence
/-! # Strong original-form convergence of ordered lattice approximants

The actual min/max shifted-energy inequality and derived inverse norm lower
semicontinuity upgrade spatial L² convergence to genuine original form-norm
convergence. Minimum with a fixed upper form vector converges when the target
lies below it; positive parts converge at a nonnegative target. No closure of
the generator domain under truncation or bounded form multiplier is assumed.
-/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped Topology NNReal ENNReal InnerProductSpace
noncomputable section
namespace BCCK.OriginalFormLatticeApproximation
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
local notation "mx" => OriginalFormLattice.maximum μ p hp hn hmass hsym r C hu s
local notation "hd" => OriginalFormLattice.denseRange_inclusion μ p hp hn hmass hsym r C hu s
local notation "hi" => OriginalHeatEnergy.injective_inclusion μ p hp hn hmass hsym r C hu s

theorem minimum_tendsto
    (v : ℕ → OriginalHeatEnergy.Space μ p hp hn hmass hsym r C hu s) (u w : F)
    (hv : Tendsto v atTop (𝓝 u)) (horder : ∀ᵐ x ∂μ, j u x ≤ j w x) :
    Tendsto (fun n ↦ mn (v n) w) atTop (𝓝 u) := by
  have hl := (j).continuous.continuousAt.tendsto.comp hv
  have hmin := OriginalFormLattice.tendsto_inclusion_minimum
    μ p hp hn hmass hsym r C hu s v u w hl
  rw [OriginalFormLattice.minimum_eq_left μ p hp hn hmass hsym r C hu s u w horder] at hmin
  have hmax := OriginalFormLattice.tendsto_inclusion_maximum
    μ p hp hn hmass hsym r C hu s v u w hl
  rw [OriginalFormLattice.maximum_eq_right μ p hp hn hmass hsym r C hu s u w horder] at hmax
  have hn : Tendsto (fun n ↦ ‖mn (v n) w‖) atTop (𝓝 ‖u‖) := by
    apply HilbertImageConvergence.norm_tendsto j hd hi _ u hmin
    intro b hb
    have hb0 : 0 < b := (norm_nonneg u).trans_lt hb
    let δ : ℝ := b^2-‖u‖^2
    have hδ : 0 < δ := by dsimp only [δ]; nlinarith [norm_nonneg u]
    have hfirst := (tendsto_order.mp (hv.norm.pow 2)).2
      (‖u‖^2+δ/2) (by linarith)
    have hsecond := HilbertImageConvergence.lower_norm_sq j hd hi
      (fun n ↦ mx (v n) w) w hmax (‖w‖^2-δ/2) (by linarith)
    filter_upwards [hfirst,hsecond] with n hnf hw
    have hs := OriginalFormLattice.norm_sq_sum_le μ p hp hn hmass hsym r C hu s (v n) w
    apply (sq_lt_sq₀ (norm_nonneg _) hb0.le).mp
    dsimp only [δ] at hnf hw
    nlinarith
  exact HilbertImageConvergence.strong_of_norm_tendsto j hd hi _ u hmin hn

theorem positive_tendsto
    (v : ℕ → OriginalHeatEnergy.Space μ p hp hn hmass hsym r C hu s) (u : F)
    (hv : Tendsto v atTop (𝓝 u)) (hpos : ∀ᵐ x ∂μ, 0 ≤ j u x) :
    Tendsto (fun n ↦ mx (v n) 0) atTop (𝓝 u) := by
  have horder : ∀ᵐ x ∂μ, j (0 : F) x ≤ j u x := by
    rw [map_zero]
    filter_upwards [hpos,Lp.coeFn_zero ℝ 2 μ] with x hx hz
    rw [hz]
    exact hx
  have hl := (j).continuous.continuousAt.tendsto.comp hv
  have hmax := OriginalFormLattice.tendsto_inclusion_maximum
    μ p hp hn hmass hsym r C hu s v u 0 hl
  rw [OriginalFormLattice.maximum_eq_left μ p hp hn hmass hsym r C hu s u 0 horder] at hmax
  have hn : Tendsto (fun n ↦ ‖mx (v n) 0‖) atTop (𝓝 ‖u‖) := by
    apply HilbertImageConvergence.norm_tendsto j hd hi _ u hmax
    intro b hb
    filter_upwards [(tendsto_order.mp hv.norm).2 b hb] with n hnf
    exact (OriginalFormLattice.norm_maximum_zero_le
      μ p hp hn hmass hsym r C hu s (v n)).trans_lt hnf
  exact HilbertImageConvergence.strong_of_norm_tendsto j hd hi _ u hmax hn
end BCCK.OriginalFormLatticeApproximation

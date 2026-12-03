module
public import BCCK.OriginalFormLatticeApproximation
public import BCCK.OriginalCompactCore
public import BCCK.FastDenseApproximation

/-! # Genuine compact-interior localization by original form lattice operations

Continuous representatives of original form approximants can be clipped between
zero and a genuine compact-interior form vector. The literal continuous clipped
representative has that same compact interior support. Actual strong min/max
convergence then puts every nonnegative dominated target in the true form-norm
closure of the interior core, with no target core-membership premise.

The dense continuous original form core is explicit in the density corollary.
Constructing a dominating interior vector from the uniform half of regularity,
removing boundedness and passing through actual inner-ball exhaustion are later
obligations. No outer-boundary support criterion or canonical killed-domain
identification is assumed or claimed.
-/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped Topology NNReal ENNReal InnerProductSpace
noncomputable section
namespace BCCK.OriginalFormInteriorLattice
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

/-- Positive clipping by a genuine compact interior vector retains genuine interior support. -/
theorem clipped_property (z : X) (R : ℝ) (a v : F)
    (f : X → ℝ) (hf : Continuous f) (ha : (j a : X → ℝ) =ᵐ[μ] f)
    (hv : OriginalCompactCore.Property μ p hp hn hmass hsym r C hu s z R v) :
    OriginalCompactCore.Property μ p hp hn hmass hsym r C hu s z R (mx (mn a v) 0) := by
  obtain ⟨K,hK,hKU,g,hg,hgLp,hgz,hgv⟩ := hv
  have hvg : (j v : X → ℝ) =ᵐ[μ] g := by rw [hgv]; exact hgLp.coeFn_toLp
  let h : X → ℝ := fun x ↦ max (min (f x) (g x)) 0
  have he : (j (mx (mn a v) 0) : X → ℝ) =ᵐ[μ] h := by
    filter_upwards [OriginalFormLattice.maximum_ae μ p hp hn hmass hsym r C hu s (mn a v) 0,
      OriginalFormLattice.minimum_ae μ p hp hn hmass hsym r C hu s a v,
      ha,hvg,Lp.coeFn_zero ℝ 2 μ] with x hx hm hfa hga hz
    simpa only [map_zero,hfa,hga,hm,hz,h,Pi.zero_apply] using hx
  have hLp : MemLp h 2 μ := (Lp.memLp (j (mx (mn a v) 0))).ae_eq he
  refine ⟨K,hK,hKU,h,(hf.min hg).max continuous_const,hLp,?_,?_⟩
  · intro x hx
    dsimp only [h]
    rw [hgz x hx]
    exact max_eq_right (min_le_right _ _)
  · apply Lp.ext
    exact he.trans hLp.coeFn_toLp.symm

/-- Continuous form approximants localize strongly inside an honest compact upper vector. -/
theorem closure_of_dominated_approximation (z : X) (R : ℝ) (u v : F)
    (hv : OriginalCompactCore.Property μ p hp hn hmass hsym r C hu s z R v)
    (hpos : ∀ᵐ x ∂μ, 0 ≤ j u x) (horder : ∀ᵐ x ∂μ, j u x ≤ j v x)
    (a : ℕ → F) (ha : Tendsto a atTop (𝓝 u))
    (f : ℕ → X → ℝ) (hf : ∀ n, Continuous (f n))
    (hrep : ∀ n, (j (a n) : X → ℝ) =ᵐ[μ] f n) :
    u ∈ (OriginalCompactCore.core μ p hp hn hmass hsym r C hu s z R).topologicalClosure := by
  have hmin := OriginalFormLatticeApproximation.minimum_tendsto
    μ p hp hn hmass hsym r C hu s a u v ha horder
  have hlim := OriginalFormLatticeApproximation.positive_tendsto
    μ p hp hn hmass hsym r C hu s (fun n ↦ mn (a n) v) u hmin hpos
  apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hlim
  apply Eventually.of_forall
  intro n
  apply Submodule.le_topologicalClosure
  exact clipped_property μ p hp hn hmass hsym r C hu s z R (a n) v (f n) (hf n) (hrep n) hv

/-- The actual form-norm density half of regularity supplies the continuous approximants. -/
theorem closure_of_dominated (z : X) (R : ℝ) (u v : F)
    (hD : Dense {a : F | ∃ f : X → ℝ, Continuous f ∧ (j a : X → ℝ) =ᵐ[μ] f})
    (hv : OriginalCompactCore.Property μ p hp hn hmass hsym r C hu s z R v)
    (hpos : ∀ᵐ x ∂μ, 0 ≤ j u x) (horder : ∀ᵐ x ∂μ, j u x ≤ j v x) :
    u ∈ (OriginalCompactCore.core μ p hp hn hmass hsym r C hu s z R).topologicalClosure := by
  obtain ⟨a,ha,hlim,_⟩ := FastDenseApproximation.exists_sequence _ hD u
  choose f hf hrep using ha
  exact closure_of_dominated_approximation μ p hp hn hmass hsym r C hu s
    z R u v hv hpos horder a hlim f hf hrep

end BCCK.OriginalFormInteriorLattice

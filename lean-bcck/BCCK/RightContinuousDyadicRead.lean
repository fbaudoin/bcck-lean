module
public import BCCK.DyadicJumpDetection
public import BCCK.DyadicContinuousPaths
public import BCCK.DyadicPathLaw

/-! # A continuous read of actual right-continuous paths from their dyadic grids -/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal
noncomputable section

namespace BCCK.RightContinuousDyadicRead
open DyadicGridLaw DyadicJumpDetection DyadicGridMoments DyadicGridExtension

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompleteSpace X] [MeasurableSpace Ω]

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X] in
/-- A simultaneous dyadic extension agrees with the original path on a
single event, given only right continuity of that path. -/
theorem eq_of_right (B : ℝ≥0 → X) (f : C(ℝ≥0, X))
    (hR : ∀ t, ContinuousWithinAt B (Ici t) t)
    (hgrid : ∀ n k, f (clock n k) = B (clock n k)) : ∀ t, f t = B t := by
  intro t
  rcases eq_or_lt_of_le (show 0 ≤ t from zero_le) with hzero | ht
  · simpa [← hzero, clock] using hgrid 0 0
  · have he := (tendsto_adjacent ht).2
    have h₁ := f.continuous.continuousAt.tendsto.comp (tendsto_nhdsWithin_iff.mp he).1
    have h₂ := (hR t).tendsto.comp he
    apply tendsto_nhds_unique h₁
    refine h₂.congr (fun n ↦ ?_)
    exact (hgrid n (leftIndex n t+1)).symm

variable [StandardBorelSpace X] [Nonempty X]
  (P : Measure Ω) (B : ℝ≥0 → Ω → X)
  (T : ℝ≥0 → Kernel X X) [∀ t, IsMarkovKernel (T t)]
  (hzero : T 0 = Kernel.id) (hcomp : ∀ s t, T t ∘ₖ T s = T (s+t))

private def samples (B : ℝ≥0 → Ω → X) (ω : Ω) (n k : ℕ) :=
  B (clock n k) ω

include hzero hcomp in
/-- Transfer the original semigroup ensemble's moment estimates to the actual
process and use its right-continuity to get simultaneous equality at all times. -/
theorem exists_read (x : X) (hB : ∀ t, Measurable (B t))
    (hgrid : ∀ n, P.map (fun ω k ↦ B (clock n k) ω) = gridLaw T x n)
    (hR : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s ↦ B s ω) (Ici t) t)
    {p q : ℝ} (hp : 0 < p) (hq : 1 < q) (C : ℝ≥0)
    (hrow : ∀ n (y : X), ∫⁻ z, edist y z^p ∂T (mesh n) y ≤
      (C : ℝ≥0∞)*(mesh n : ℝ≥0∞)^q) :
    ∃ read : Ω → C(ℝ≥0, X), Measurable read ∧ ∀ᵐ ω ∂P, ∀ t, read ω t = B t ω := by
  let A := samples B
  have hA : Measurable A := Measurable.of_eval fun n ↦
    Measurable.of_eval fun k ↦ hB (clock n k)
  have hc (ω : Ω) : Coherent (A ω) := by
    intro n
    funext k
    change B (clock (n+1) (2*k)) ω = B (clock n k) ω
    simpa using congrArg (fun t ↦ B t ω) (clock_expand n k 1)
  have hm := DyadicPathLaw.adjacentMoments_of_rows T hzero hcomp x p q C hrow
  have hmA : AdjacentMoments (P.map A) p q := by
    intro L
    obtain ⟨M, hM⟩ := hm L
    refine ⟨M, fun n k hk ↦ ?_⟩
    let g : (ℕ → X) → ℝ≥0∞ := fun a ↦ edist (a k) (a (k+1))^p
    have hg : Measurable g := ((measurable_pi_apply k).edist
      (measurable_pi_apply (k+1))).pow_const p
    let E : (ℕ → ℕ → X) → (ℕ → X) := fun a ↦ a n
    have hE : Measurable E := measurable_pi_apply n
    have hmap : (P.map A).map E = (ensemble T x).map E := by
      rw [Measure.map_map hE hA, map_ensemble_level T hcomp]
      exact hgrid n
    change (∫⁻ a, g (E a) ∂P.map A) ≤ _
    rw [← lintegral_map hg hE, hmap, lintegral_map hg hE]
    exact hM n k hk
  let γ := (q-1)/(2*p)
  have hγ : 0 < γ := div_pos (sub_pos.mpr hq) (by positivity)
  have hgap : 1+γ*p < q := by
    have h : γ*p = (q-1)/2 := by dsimp [γ]; field_simp
    rw [h]
    linarith
  let θ : ℝ≥0∞ := (2 : ℝ≥0∞)^(-γ)
  have hθ : θ < 1 := ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hγ)
  let F := DyadicContinuousPaths.path θ hθ x
  refine ⟨F ∘ A, (DyadicContinuousPaths.measurable_path θ hθ x).comp hA, ?_⟩
  have hgood : ∀ᵐ ω ∂P, Good θ (A ω) :=
    ae_of_ae_map hA.aemeasurable (ae_good hp hγ hgap hmA)
  filter_upwards [hgood, hR] with ω hw hr
  exact eq_of_right (fun t ↦ B t ω) (F (A ω)) hr
    (DyadicContinuousPaths.path_spec x ⟨hc ω, hw⟩).2

end BCCK.RightContinuousDyadicRead

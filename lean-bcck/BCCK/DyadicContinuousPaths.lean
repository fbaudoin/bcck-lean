module
public import BCCK.DyadicGridMoments
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! # Measurable continuous trajectories of the actual dyadic ensemble -/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
noncomputable section

namespace BCCK.DyadicContinuousPaths
open DyadicGridLaw DyadicGridExtension DyadicClockApproximation DyadicGridMoments

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

omit [MetricSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem measurable_coord (n k : ℕ) :
    Measurable (fun a : ℕ → ℕ → X ↦ a n k) :=
  (measurable_pi_apply k).comp (measurable_pi_apply n)

theorem measurableSet_coherent :
    MeasurableSet {a : ℕ → ℕ → X | Coherent a} := by
  rw [show {a : ℕ → ℕ → X | Coherent a} =
    ⋂ n : ℕ, ⋂ k : ℕ, {a : ℕ → ℕ → X | a (n+1) (2*k) = a n k} by
      ext a
      simp only [mem_ofPred_eq, mem_iInter]
      exact forall_congr' fun n ↦ funext_iff]
  exact .iInter fun n ↦ .iInter fun k ↦ measurableSet_eq_fun
    (measurable_coord (n+1) (2*k)) (measurable_coord n k)

theorem measurableSet_good (θ : ℝ≥0∞) :
    MeasurableSet {a : ℕ → ℕ → X | Good θ a} := by
  rw [show {a : ℕ → ℕ → X | Good θ a} =
    ⋂ L : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), ⋂ k : ℕ, ⋂ (_ : k < L*2^n),
      {a : ℕ → ℕ → X | edist (a n k) (a n (k+1)) ≤ θ^n} by
      ext a
      simp [Good]]
  exact .iInter fun L ↦ .iUnion fun N ↦ .iInter fun n ↦ .iInter fun _ ↦
    .iInter fun k ↦ .iInter fun _ ↦ measurableSet_le
      ((measurable_coord n k).edist (measurable_coord n (k+1))) measurable_const

variable [CompleteSpace X]

/-- On the measurable good event take the unique limit of the floor approximations.
Use the constant path at the given state on the complementary event. -/
def path (θ : ℝ≥0∞) (hθ : θ < 1) (x : X) (a : ℕ → ℕ → X) : C(ℝ≥0,X) := by
  classical
  exact if h : Coherent a ∧ Good θ a then (exists_extension h.1 hθ h.2).choose
  else ContinuousMap.const _ x

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem path_spec {θ : ℝ≥0∞} {hθ : θ < 1} (x : X) {a : ℕ → ℕ → X}
    (ha : Coherent a ∧ Good θ a) :
    (∀ t, Tendsto (fun n ↦ a n (index n t)) atTop (𝓝 (path θ hθ x a t))) ∧
      ∀ n k, path θ hθ x a (clock n k) = a n k := by
  simpa only [path, dite_eq_left ha] using (exists_extension ha.1 hθ ha.2).choose_spec

theorem measurable_path (θ : ℝ≥0∞) (hθ : θ < 1) (x : X) :
    Measurable (path θ hθ x) := by
  classical
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  let S : Set (ℕ → ℕ → X) := {a | Coherent a ∧ Good θ a}
  have hS : MeasurableSet S := measurableSet_coherent.inter (measurableSet_good θ)
  let F (n : ℕ) : (ℕ → ℕ → X) → X :=
    S.piecewise (fun a ↦ a n (index n t)) (fun _ ↦ x)
  refine measurable_of_tendsto_metrizable (f := F)
    (fun n ↦ (measurable_coord n (index n t)).piecewise hS measurable_const) ?_
  apply tendsto_pi_nhds.mpr
  intro a
  by_cases ha : a ∈ S
  · simpa only [F, piecewise_eq_of_mem S _ _ ha] using (path_spec x ha).1 t
  · have hbad : ¬ (Coherent a ∧ Good θ a) := ha
    simpa only [F, piecewise_eq_of_notMem S _ _ ha, path, dite_eq_right hbad,
      ContinuousMap.const_apply] using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ x) atTop (𝓝 x))

variable [StandardBorelSpace X] [Nonempty X]

/-- The dyadic ensemble has measurable continuous paths under adjacent moments with exponent
strictly greater than one. Agreement holds at all grid times on a common event. -/
theorem exists_ensemble_paths (T : ℝ≥0 → Kernel X X) [∀ t, IsMarkovKernel (T t)]
    (hcomp : ∀ s t, T t ∘ₖ T s = T (s+t)) (x : X) {p q : ℝ}
    (hp : 0 < p) (hq : 1 < q) (hm : AdjacentMoments (ensemble T x) p q) :
    ∃ f : (ℕ → ℕ → X) → C(ℝ≥0,X), Measurable f ∧
      ∀ᵐ a ∂ensemble T x, ∀ n k, f a (clock n k) = a n k := by
  let γ : ℝ := (q-1)/(2*p)
  have hγ : 0 < γ := div_pos (sub_pos.mpr hq) (by positivity)
  have hgap : 1+γ*p < q := by
    have h : γ*p = (q-1)/2 := by dsimp [γ]; field_simp
    rw [h]
    linarith
  let θ : ℝ≥0∞ := (2 : ℝ≥0∞)^(-γ)
  have hθ : θ < 1 := ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hγ)
  refine ⟨path θ hθ x,measurable_path θ hθ x,?_⟩
  filter_upwards [ae_ensemble_coherent T hcomp x, ae_good hp hγ hgap hm] with a hc hg
  exact (path_spec x (And.intro hc hg)).2

end BCCK.DyadicContinuousPaths

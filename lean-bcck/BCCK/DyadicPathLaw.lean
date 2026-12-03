module
public import BCCK.DyadicContinuousPaths

/-! # Continuous path laws from moments of the original transition rows -/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology
noncomputable section

namespace BCCK.DyadicPathLaw
open DyadicGridLaw DyadicGridPairs DyadicGridMoments DyadicContinuousPaths

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [StandardBorelSpace X] [Nonempty X]

/-- The exact grid moment is the iterated moment of the original two transition rows. -/
theorem lintegral_edge (T : ℝ≥0 → Kernel X X) [∀ t, IsMarkovKernel (T t)]
    (hzero : T 0 = Kernel.id) (hcomp : ∀ s t, T t ∘ₖ T s = T (s+t))
    (x : X) (p : ℝ) (n k : ℕ) :
    ∫⁻ a, edist (a n k) (a n (k+1))^p ∂ensemble T x =
      ∫⁻ y, ∫⁻ z, edist y z^p ∂T (mesh n) y ∂T (clock n k) x := by
  let coord (a : ℕ → ℕ → X) := (a n k,a n (k+1))
  let obs (a : ℕ → ℕ → X) := (observe (time n k) a, observe (time n (k+1)) a)
  have hc : Measurable coord :=
    ((measurable_pi_apply k).comp (measurable_pi_apply n)).prodMk
      ((measurable_pi_apply (k+1)).comp (measurable_pi_apply n))
  have he : obs =ᵐ[ensemble T x] coord :=
    (ae_observe_time_eq T hcomp x).mono (fun _ ha ↦ Prod.ext (ha n k) (ha n (k+1)))
  have hm : Measurable (fun z : X × X ↦ edist z.1 z.2 ^ p) :=
    (measurable_fst.edist measurable_snd).pow_const p
  change ∫⁻ a, (fun z : X × X ↦ edist z.1 z.2 ^ p) (coord a) ∂ensemble T x = _
  rw [← lintegral_map hm hc, ← Measure.map_congr he,
    show (ensemble T x).map obs = (T (clock n k) x) ⊗ₘ T (mesh n) from
      map_observe_adjacent T hzero hcomp x n k,
    Measure.lintegral_compProd hm]

/-- A state-uniform bound for each dyadic step supplies the needed moments of the ensemble. -/
theorem adjacentMoments_of_rows (T : ℝ≥0 → Kernel X X) [∀ t, IsMarkovKernel (T t)]
    (hzero : T 0 = Kernel.id) (hcomp : ∀ s t, T t ∘ₖ T s = T (s+t))
    (x : X) (p q : ℝ) (C : ℝ≥0)
    (hrow : ∀ n (y : X), ∫⁻ z, edist y z^p ∂T (mesh n) y ≤
      (C : ℝ≥0∞)*(mesh n : ℝ≥0∞)^q) :
    AdjacentMoments (ensemble T x) p q := by
  intro L
  refine ⟨C,fun n k _ ↦ ?_⟩
  rw [lintegral_edge T hzero hcomp]
  calc
    _ ≤ ∫⁻ _y, (C : ℝ≥0∞)*(mesh n : ℝ≥0∞)^q ∂T (clock n k) x :=
      lintegral_mono (hrow n)
    _ = _ := by simp

variable [CompleteSpace X]

omit [SecondCountableTopology X] [CompleteSpace X] in
/-- Every complete mesh trajectory of an extension has the prescribed original grid law. -/
theorem map_path_grid (T : ℝ≥0 → Kernel X X) [∀ t, IsMarkovKernel (T t)]
    (hcomp : ∀ s t, T t ∘ₖ T s = T (s+t)) (x : X)
    {f : (ℕ → ℕ → X) → C(ℝ≥0,X)} (hf : Measurable f)
    (ha : ∀ᵐ a ∂ensemble T x, ∀ n k, f a (clock n k) = a n k) (n : ℕ) :
    ((ensemble T x).map f).map (fun g : C(ℝ≥0,X) ↦ fun k ↦ g (clock n k)) =
      gridLaw T x n := by
  let sample : C(ℝ≥0,X) → (ℕ → X) := fun g k ↦ g (clock n k)
  have hsample : Measurable sample := Measurable.of_eval (fun k ↦
    ContinuousMap.measurable_eval (clock n k))
  have he : sample ∘ f =ᵐ[ensemble T x] (fun a ↦ a n) :=
    ha.mono (fun a hag ↦ funext (hag n))
  change ((ensemble T x).map f).map sample = _
  rw [Measure.map_map hsample hf, Measure.map_congr he, map_ensemble_level T hcomp]

/-- The path probability obtained from the coherent semigroup ensemble has the original row
as its evaluation marginal at every dyadic time. -/
theorem exists_pathLaw_of_rows (T : ℝ≥0 → Kernel X X) [∀ t, IsMarkovKernel (T t)]
    (hzero : T 0 = Kernel.id) (hcomp : ∀ s t, T t ∘ₖ T s = T (s+t))
    (x : X) {p q : ℝ} (hp : 0 < p) (hq : 1 < q) (C : ℝ≥0)
    (hrow : ∀ n (y : X), ∫⁻ z, edist y z^p ∂T (mesh n) y ≤
      (C : ℝ≥0∞)*(mesh n : ℝ≥0∞)^q) :
    ∃ f : (ℕ → ℕ → X) → C(ℝ≥0,X), Measurable f ∧
      (∀ᵐ a ∂ensemble T x, ∀ n k, f a (clock n k) = a n k) ∧
      IsProbabilityMeasure ((ensemble T x).map f) ∧
      ∀ t : Time, ((ensemble T x).map f).map (fun g : C(ℝ≥0,X) ↦ g t.val) =
        T t.val x := by
  obtain ⟨f,hf,ha⟩ := exists_ensemble_paths T hcomp x hp hq
    (adjacentMoments_of_rows T hzero hcomp x p q C hrow)
  have hP : IsProbabilityMeasure ((ensemble T x).map f) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine ⟨f,hf,ha,hP,fun t ↦ ?_⟩
  rw [Measure.map_map (ContinuousMap.measurable_eval t.val) hf]
  have he : ((fun g : C(ℝ≥0,X) ↦ g t.val) ∘ f) =ᵐ[ensemble T x] observe t := by
    obtain ⟨⟨n,k⟩,hk⟩ := t.property
    have ht : time n k = t := Subtype.ext hk
    subst t
    filter_upwards [ha,ae_observe_time_eq T hcomp x] with a hag hao
    exact (hag n k).trans (hao n k).symm
  rw [Measure.map_congr he, map_observe T hzero hcomp]

end BCCK.DyadicPathLaw

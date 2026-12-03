module
public import BCCK.DiscreteGridMarginals
public import BCCK.CoherentGridLaw

/-! # Compatible samples at every nonnegative dyadic time -/

@[expose] public section
open Filter Function MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

noncomputable section

namespace BCCK.DyadicGridLaw

/-- The size of one step at the stated dyadic level. -/
def mesh (n : ℕ) : ℝ≥0 := (1/2)^n

theorem mesh_pos (n : ℕ) : 0 < mesh n := by
  unfold mesh
  positivity

theorem mesh_double (n : ℕ) : mesh (n+1) + mesh (n+1) = mesh n := by
  simp only [mesh, pow_succ]
  ring

/-- The time of coordinate `k` at level `n`. -/
def clock (n k : ℕ) : ℝ≥0 := (k:ℝ≥0) * mesh n

theorem clock_expand (n k j : ℕ) : clock (n+j) (2^j*k) = clock n k := by
  unfold clock mesh
  rw [Nat.cast_mul, Nat.cast_pow, pow_add]
  have h : (2:ℝ≥0)^j * (1/2)^j = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    _ = ((2:ℝ≥0)^j * (1/2)^j) * ((k:ℝ≥0) * (1/2)^n) := by ring
    _ = _ := by rw [h, one_mul]

variable {X : Type*} [MeasurableSpace X]

/-- The ordinary grid law with the transition at the mesh size. -/
def gridLaw (T : ℝ≥0 → Kernel X X) [∀ t, IsMarkovKernel (T t)] (x : X) (n : ℕ) :
    Measure (ℕ → X) :=
  DiscreteMarkovGrid.law (T (mesh n)) x

instance gridLaw_probability (T : ℝ≥0 → Kernel X X) [∀ t, IsMarkovKernel (T t)]
    (x : X) (n : ℕ) : IsProbabilityMeasure (gridLaw T x n) := by
  unfold gridLaw
  infer_instance

theorem map_gridLaw_succ (T : ℝ≥0 → Kernel X X) [∀ t, IsMarkovKernel (T t)]
    (hcomp : ∀ s t, T t ∘ₖ T s = T (s+t)) (x : X) (n : ℕ) :
    (gridLaw T x (n+1)).map DiscreteGridMarginals.evenSample = gridLaw T x n := by
  unfold gridLaw
  rw [DiscreteGridMarginals.map_law_evenSample]
  have hcongr (K L : Kernel X X) [IsMarkovKernel K] [IsMarkovKernel L] (he : K = L) :
      DiscreteMarkovGrid.law K x = DiscreteMarkovGrid.law L x := by
    subst L
    rfl
  exact hcongr _ _ ((hcomp _ _).trans (congrArg T (mesh_double n)))

variable [StandardBorelSpace X] [Nonempty X]

/-- A probability measure carrying all of the dyadic grids simultaneously. -/
def ensemble (T : ℝ≥0 → Kernel X X) [∀ t, IsMarkovKernel (T t)] (x : X) :
    Measure (ℕ → ℕ → X) :=
  CoherentGridLaw.law DiscreteGridMarginals.evenSample DiscreteGridMarginals.measurable_evenSample
    (gridLaw T x)

instance ensemble_probability (T : ℝ≥0 → Kernel X X) [∀ t, IsMarkovKernel (T t)]
    (x : X) : IsProbabilityMeasure (ensemble T x) := by
  unfold ensemble
  infer_instance

/-- Every grid marginal is exactly the ordinary grid law of that level. -/
theorem map_ensemble_level (T : ℝ≥0 → Kernel X X) [∀ t, IsMarkovKernel (T t)]
    (hcomp : ∀ s t, T t ∘ₖ T s = T (s+t)) (x : X) (n : ℕ) :
    (ensemble T x).map (fun a : ℕ → ℕ → X ↦ a n) = gridLaw T x n :=
  CoherentGridLaw.map_level _ _ _ (map_gridLaw_succ T hcomp x) n

/-- All fine grids restrict to their adjacent coarse grids on one full-measure event. -/
theorem ae_ensemble_coherent (T : ℝ≥0 → Kernel X X) [∀ t, IsMarkovKernel (T t)]
    (hcomp : ∀ s t, T t ∘ₖ T s = T (s+t)) (x : X) :
    ∀ᵐ a ∂ensemble T x, ∀ n : ℕ, DiscreteGridMarginals.evenSample (a (n+1)) = a n :=
  CoherentGridLaw.ae_coherent _ _ _ (map_gridLaw_succ T hcomp x)

omit [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] in
theorem coherent_expand {a : ℕ → ℕ → X}
    (ha : ∀ n : ℕ, DiscreteGridMarginals.evenSample (a (n+1)) = a n)
    (n k j : ℕ) : a (n+j) (2^j*k) = a n k := by
  induction j with
  | zero => simp
  | succ j ih =>
    change a (n+j+1) (2^(j+1)*k) = a n k
    rw [pow_succ', mul_assoc]
    exact (congrFun (ha (n+j)) (2^j*k)).trans ih

omit [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] in
private theorem coherent_value_of_le {a : ℕ → ℕ → X}
    (ha : ∀ n : ℕ, DiscreteGridMarginals.evenSample (a (n+1)) = a n)
    {n m k l : ℕ} (hnm : n ≤ m) (h : clock n k = clock m l) :
    a n k = a m l := by
  let j := m-n
  have hj : n+j = m := Nat.add_sub_of_le hnm
  have heq : clock m (2^j*k) = clock m l := by
    rw [← hj, clock_expand, h, hj]
  unfold clock at heq
  have hindex : 2^j*k = l := Nat.cast_injective
    (mul_right_cancel₀ (mesh_pos m).ne' heq)
  have hval := coherent_expand ha n k j
  rw [hj, hindex] at hval
  exact hval.symm

omit [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] in
theorem coherent_value {a : ℕ → ℕ → X}
    (ha : ∀ n : ℕ, DiscreteGridMarginals.evenSample (a (n+1)) = a n)
    {n m k l : ℕ} (h : clock n k = clock m l) : a n k = a m l := by
  rcases le_total n m with hnm | hmn
  · exact coherent_value_of_le ha hnm h
  · exact (coherent_value_of_le ha hmn h.symm).symm

/-- The actual nonnegative dyadic times inside the usual time axis. -/
def Time := Set.range (fun p : ℕ × ℕ ↦ clock p.1 p.2)

/-- The point of the dyadic time set represented by a grid index. -/
def time (n k : ℕ) : Time := ⟨clock n k, ⟨(n,k), rfl⟩⟩

/-- Evaluate by a chosen representation, whose value on a coherent sample is independent
of that choice. -/
def observe (t : Time) (a : ℕ → ℕ → X) : X :=
  let p := t.property.choose
  a p.1 p.2

omit [StandardBorelSpace X] [Nonempty X] in
theorem measurable_observe (t : Time) : Measurable (observe (X := X) t) :=
  (measurable_pi_apply t.property.choose.2).comp
    (measurable_pi_apply t.property.choose.1)

omit [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] in
theorem observe_time_eq {a : ℕ → ℕ → X}
    (ha : ∀ n : ℕ, DiscreteGridMarginals.evenSample (a (n+1)) = a n)
    (n k : ℕ) : observe (time n k) a = a n k :=
  coherent_value ha (time n k).property.choose_spec

/-- The chosen dyadic coordinate agrees simultaneously with every mesh representation. -/
theorem ae_observe_time_eq (T : ℝ≥0 → Kernel X X) [∀ t, IsMarkovKernel (T t)]
    (hcomp : ∀ s t, T t ∘ₖ T s = T (s+t)) (x : X) :
    ∀ᵐ a ∂ensemble T x, ∀ n k : ℕ, observe (time n k) a = a n k :=
  (ae_ensemble_coherent T hcomp x).mono (fun _ ha ↦ observe_time_eq ha)

end BCCK.DyadicGridLaw

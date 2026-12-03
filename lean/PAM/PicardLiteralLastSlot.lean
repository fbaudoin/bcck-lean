module

public import PAM.TensorTimeLastSlot
public import PAM.PicardLiteralSum

/-!
# Literal last-slot recursion of the actual spatial heat-chain series

Appending the physical coordinate-noise vector retains the original masses and
signed covariance tensor norm. The recursion is first proved for each literal
coordinate contribution; spatial sums are transported only after proving their
absolute norm convergence.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

noncomputable section

namespace PAM.PicardLiteralLastSlot

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The original coordinate atom is obtained by genuinely appending its final vector. -/
theorem atom_snoc (n : ℕ) (y : Fin n → V) (z : V) :
    PicardLiteralSpatial.atom G N (n + 1) (Fin.snoc y z) =
      TensorTimeLastSlot.appendLast (PicardLiteralSpatial.Spatial G N) n
        (CoordinateNoiseIntegral.vector G N z) (PicardLiteralSpatial.atom G N n y) := by
  unfold PicardLiteralSpatial.atom
  rw [TensorTimeLastSlot.appendLast_pure]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

/-- The literal supported heat-chain coordinate term has the exact latest-time
recursion in its actual completed spatial tensor space. -/
theorem term_snoc (β : ℝ) (f : G.Bounded) (n : ℕ) (t r : ℝ≥0)
    (x z : V) (y : Fin n → V) (s : Fin n → ℝ≥0) :
    PicardLiteralSpatial.term G N β f (n + 1) t x (Fin.snoc y z) (Fin.snoc s r) =
      if 0 < r ∧ r < t then
        (β * G.heatTransitionKernel ((t : ℝ) - r) x z) •
          TensorTimeLastSlot.appendLast (PicardLiteralSpatial.Spatial G N) n
            (CoordinateNoiseIntegral.vector G N z) (PicardLiteralSpatial.term G N β f n r z y s)
      else 0 := by
  rw [PicardLiteralSpatial.term, PicardLiteralKernel.orderedPhysical_succ]
  simp only [Fin.snoc_last, Fin.snoc_castSucc]
  rw [atom_snoc]
  by_cases h : 0 < r ∧ r < t
  · simp [h, PicardLiteralSpatial.term, smul_smul]
  · simp only [h, ↓reduceIte, zero_smul]

/-- The actual previous-order spatial series may be appended term by term;
absolute covariance-norm convergence is proved by the existing graph majorant. -/
theorem appendLast_value (β L : ℝ) (hL : 0 ≤ L) (hd : ∀ y, N.covariance y y ≤ L)
    (f : G.Bounded) (n : ℕ) (r : ℝ≥0) (z : V) (s : Fin n → ℝ≥0) :
    TensorTimeLastSlot.appendLast (PicardLiteralSpatial.Spatial G N) n
        (CoordinateNoiseIntegral.vector G N z) (PicardLiteralSum.value G N β f n r z s) =
      ∑' y : Fin n → V, TensorTimeLastSlot.appendLast (PicardLiteralSpatial.Spatial G N) n
        (CoordinateNoiseIntegral.vector G N z) (PicardLiteralSpatial.term G N β f n r z y s) :=
  TensorTimeLastSlot.appendLast_tsum _ n _ _
    (PicardLiteralSum.summable_norm_term G N β L hL hd f n r z s).of_norm

/-- The spatially summed literal heat chain satisfies its actual last-slot
recursion. Both the tuple reindexing and the inner spatial limit are justified
by absolute convergence in the original signed covariance Hilbert norm. -/
theorem value_snoc (β L : ℝ) (hL : 0 ≤ L) (hd : ∀ y, N.covariance y y ≤ L)
    (f : G.Bounded) (n : ℕ) (t r : ℝ≥0) (x : V) (s : Fin n → ℝ≥0) :
    PicardLiteralSum.value G N β f (n + 1) t x (Fin.snoc s r) =
      if 0 < r ∧ r < t then
        ∑' z : V, (β * G.heatTransitionKernel ((t : ℝ) - r) x z) •
          TensorTimeLastSlot.appendLast (PicardLiteralSpatial.Spatial G N) n
            (CoordinateNoiseIntegral.vector G N z) (PicardLiteralSum.value G N β f n r z s)
      else 0 := by
  have hs := (PicardLiteralSum.summable_norm_term G N β L hL hd f (n + 1) t x
    (Fin.snoc s r)).of_norm
  let e := Fin.snocEquiv (fun _ : Fin (n + 1) ↦ V)
  have he := e.summable_iff.mpr hs
  change Summable (fun p : V × (Fin n → V) ↦
    PicardLiteralSpatial.term G N β f (n + 1) t x (e p) (Fin.snoc s r)) at he
  change (∑' y, PicardLiteralSpatial.term G N β f (n + 1) t x y (Fin.snoc s r)) = _
  rw [← e.tsum_eq, he.tsum_prod]
  simp only [e, Fin.snocEquiv_apply, term_snoc]
  by_cases h : 0 < r ∧ r < t
  · simp only [h, true_and, ite_true]
    apply tsum_congr
    intro z
    rw [tsum_const_smul'', ← appendLast_value G N β L hL hd f n r z s]
  · simp only [h, ↓reduceIte, tsum_zero]

/-- At a chronological last time the actual one-coordinate slice series is
summable in its completed spatial tensor norm, before stochastic realization. -/
theorem summable_lastSlice (β L : ℝ) (hL : 0 ≤ L) (hd : ∀ y, N.covariance y y ≤ L)
    (f : G.Bounded) (n : ℕ) (t r : ℝ≥0) (x : V) (s : Fin n → ℝ≥0)
    (hr : 0 < r ∧ r < t) :
    Summable (fun z : V ↦ (β * G.heatTransitionKernel ((t : ℝ) - r) x z) •
      TensorTimeLastSlot.appendLast (PicardLiteralSpatial.Spatial G N) n
        (CoordinateNoiseIntegral.vector G N z) (PicardLiteralSum.value G N β f n r z s)) := by
  let e := Fin.snocEquiv (fun _ : Fin (n + 1) ↦ V)
  have he := e.summable_iff.mpr
    (PicardLiteralSum.summable_norm_term G N β L hL hd f (n + 1) t x (Fin.snoc s r)).of_norm
  change Summable (fun p : V × (Fin n → V) ↦
    PicardLiteralSpatial.term G N β f (n + 1) t x (e p) (Fin.snoc s r)) at he
  convert he.prod using 1
  funext z
  simp only [e, Fin.snocEquiv_apply, term_snoc, hr, true_and, ite_true]
  rw [tsum_const_smul'', ← appendLast_value G N β L hL hd f n r z s]

end PAM.PicardLiteralLastSlot

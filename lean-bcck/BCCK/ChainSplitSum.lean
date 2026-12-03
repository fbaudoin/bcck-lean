module
public import BCCK.ChainSplitCoordinates
/-! # The original averaged endpoint coefficient is the sum of spatial split integrals

For every total degree N, each cutoff k gives the actual prefix and local suffix
on the original tuple. Their product is genuinely integrable in the common
spatial point. Summing its literal integrals recovers the ordered coefficient
away from the boundary and the original factorial-normalized coefficient almost
everywhere in the original white tuple measure. All zero-degree blocks remain.
-/
@[expose] public section
open MeasureTheory Set
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.ChainSplitSum
variable {X : Type*}

/-- The actual first k slots of an original total-degree tuple. -/
def firstTape {N : ℕ} (k : Fin (N+1)) (w : Fin N → ℝ × X) (i : Fin k.val) : ℝ × X :=
  w (Fin.castLE (Nat.le_of_lt_succ k.isLt) i)

/-- The actual remaining slots, with the local late time origin. -/
def lastTape {N : ℕ} (a : ℝ) (k : Fin (N+1)) (w : Fin N → ℝ × X)
    (j : Fin (N-k.val)) : ℝ × X :=
  let q := w (Fin.cast (by have := k.isLt; omega : k.val+(N-k.val) = N)
    (j.natAdd k.val))
  (q.1-a,q.2)

variable [MeasurableSpace X] (μ : Measure X) (p : ℝ → X → X → ℝ)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s+t) x y)

include hCK in
/-- Transport across the exact total-degree equality changes no original coordinate. -/
theorem integral_cut_cast {n m N : ℕ} (e : n+m = N)
    (β a T : ℝ) (ha : 0 < a) (haT : a < T) (x y : X)
    (w : Fin N → ℝ × X) :
    Integrable (fun z ↦ FundamentalKernel.ordered p β (T-a) x z
      (fun j : Fin m ↦ ((w (Fin.cast e (j.natAdd n))).1-a,
        (w (Fin.cast e (j.natAdd n))).2)) *
      FundamentalKernel.ordered p β a z y
        (fun i : Fin n ↦ w (Fin.cast e (i.castAdd m)))) μ ∧
      (∫ z, FundamentalKernel.ordered p β (T-a) x z
        (fun j : Fin m ↦ ((w (Fin.cast e (j.natAdd n))).1-a,
          (w (Fin.cast e (j.natAdd n))).2)) *
        FundamentalKernel.ordered p β a z y
          (fun i : Fin n ↦ w (Fin.cast e (i.castAdd m))) ∂μ) =
        ChainSplitPartition.windowedOrdered p β a T x y
          (⟨n,by omega⟩ : Fin (N+1)) w := by
  subst N
  exact ChainSplitCoordinates.integral_windowed μ p hCK (n := n) (m := m)
    β a T ha haT x y w

include hCK in
/-- Every cutoff gives a genuine common-point integral and the exact cutoff coefficient. -/
theorem integral_at_cut {N : ℕ} (β a T : ℝ) (ha : 0 < a) (haT : a < T)
    (x y : X) (k : Fin (N+1)) (w : Fin N → ℝ × X) :
    Integrable (fun z ↦ FundamentalKernel.ordered p β (T-a) x z (lastTape a k w) *
      FundamentalKernel.ordered p β a z y (firstTape k w)) μ ∧
      (∫ z, FundamentalKernel.ordered p β (T-a) x z (lastTape a k w) *
        FundamentalKernel.ordered p β a z y (firstTape k w) ∂μ) =
        ChainSplitPartition.windowedOrdered p β a T x y k w := by
  have e : k.val+(N-k.val) = N := by have := k.isLt; omega
  have h := integral_cut_cast μ p hCK e β a T ha haT x y w
  exact h

/-- The literal common-point integral for an actual original prefix/suffix split. -/
def spatialAt {N : ℕ} (β a T : ℝ) (x y : X) (k : Fin (N+1))
    (w : Fin N → ℝ × X) : ℝ :=
  ∫ z, FundamentalKernel.ordered p β (T-a) x z (lastTape a k w) *
    FundamentalKernel.ordered p β a z y (firstTape k w) ∂μ

include hCK in
/-- The integral family is exactly the proved strict-window coefficient family. -/
theorem spatialAt_eq_windowed {N : ℕ} (β a T : ℝ) (ha : 0 < a) (haT : a < T)
    (x y : X) (k : Fin (N+1)) :
    spatialAt μ p β a T x y k = ChainSplitPartition.windowedOrdered p β a T x y k :=
  funext (fun w ↦ (integral_at_cut μ p hCK β a T ha haT x y k w).2)

include hCK in
/-- The exact ordered spatial-integral partition away from the deterministic boundary. -/
theorem ordered_sum_spatial {N : ℕ} (β a T : ℝ) (ha : 0 < a) (haT : a < T)
    (x y : X) (w : Fin N → ℝ × X) (hb : ∀ i, (w i).1 ≠ a) :
    FundamentalKernel.ordered p β T x y w =
      ∑ k : Fin (N+1), spatialAt μ p β a T x y k w := by
  simp only [spatialAt_eq_windowed μ p hCK β a T ha haT x y]
  exact ChainSplitPartition.ordered_sum_windowed p β a T x y w hb

variable [SigmaFinite μ]
include hCK in
/-- The full averaged spatial-integral sum on the original white tuple measure. -/
theorem average_sum_spatial_ae (N : ℕ) (β a T : ℝ) (ha : 0 < a) (haT : a < T)
    (x y : X) :
    WhiteTensorAveraging.scalarAverage N (FundamentalKernel.ordered p β T x y) =ᵐ[
      WhiteHeatChainMeasure.tuple μ N] fun w ↦ ∑ k : Fin (N+1),
        WhiteTensorAveraging.scalarAverage N (spatialAt μ p β a T x y k) w := by
  simp only [spatialAt_eq_windowed μ p hCK β a T ha haT x y]
  exact ChainSplitPartition.average_sum_windowed_ae μ N p β a T x y
end BCCK.ChainSplitSum

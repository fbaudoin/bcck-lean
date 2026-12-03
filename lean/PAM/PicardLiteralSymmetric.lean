module

public import PAM.PicardLiteralTensor
public import PAM.TensorTimePermutation
public import PAM.PicardLiteralSymmetricValue

/-!
# Literal representatives of the symmetric heat-chain tensors

The deterministic tensor average realizes the actual spatial series with the
manuscript's symmetric `q` coefficients and original physical delta vectors.
The representative and its product-time L² membership are proved before any
identification with a Picard random variable or stochastic recursion.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators

noncomputable section

namespace PAM.PicardLiteralSymmetric

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The constructed symmetric heat tensor realizes exactly the normalized
time/spatial average of the original ordered L² kernel. -/
theorem realize_symmetric (β : ℝ) (f : G.Bounded) (n : ℕ) (t : ℝ≥0) (x : V) :
    TensorTimePower.realize (PicardLiteralSpatial.Spatial G N) n
        (PicardLiteralTensor.symmetric G N β f n t x).val =
      TensorTimePermutation.average (PicardLiteralSpatial.Spatial G N) n
        (PicardLiteralSum.kernel G N β f n t x) := by
  rw [PicardLiteralTensor.symmetric_val, TensorTimePermutation.realize_average,
    PicardLiteralTensor.realize_ordered]

/-- The tensor average retains its literal finite permutation sum of the
pointwise spatial heat-chain series, with convergence already proved. -/
theorem realize_symmetric_ae_eq_average (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (f : G.Bounded)
    (n : ℕ) (t : ℝ≥0) (x : V) :
    TensorTimePower.realize (PicardLiteralSpatial.Spatial G N) n
        (PicardLiteralTensor.symmetric G N β f n t x).val
      =ᵐ[TensorTimePower.timePi n] (fun s ↦ (Nat.factorial n : ℝ)⁻¹ •
        ∑ p : Equiv.Perm (Fin n),
          OrderedWienerTensor.permute (PicardLiteralSpatial.Spatial G N) p
            (PicardLiteralSum.value G N β f n t x (s ∘ p.symm))) := by
  rw [realize_symmetric]
  have hkernel := PicardLiteralSum.kernel_ae_eq_value G N β L hL hd f n t x
  have hp : ∀ᵐ s ∂TensorTimePower.timePi n, ∀ p : Equiv.Perm (Fin n),
      PicardLiteralSum.kernel G N β f n t x (s ∘ p.symm) =
        PicardLiteralSum.value G N β f n t x (s ∘ p.symm) :=
    ae_all_iff.mpr (fun p ↦ by
      have hm := (TensorTimePermutation.measurePreserving_timePerm p).quasiMeasurePreserving
      filter_upwards [hm.ae_eq_comp hkernel] with s hs
      change PicardLiteralSum.kernel G N β f n t x (TensorTimePermutation.timePerm p s) =
        PicardLiteralSum.value G N β f n t x (TensorTimePermutation.timePerm p s) at hs
      simpa only [TensorTimePermutation.timePerm_apply] using hs)
  filter_upwards [TensorTimePermutation.average_ae_eq (PicardLiteralSpatial.Spatial G N) n
    (PicardLiteralSum.kernel G N β f n t x), hp] with s hs hp
  rw [hs]
  congr 1
  exact Finset.sum_congr rfl (fun p _ ↦ congrArg
    (OrderedWienerTensor.permute (PicardLiteralSpatial.Spatial G N) p) (hp p))

/-- The genuine symmetric tensor has precisely the independently defined
literal symmetric `q`-chain spatial series as its product-time representative. -/
theorem realize_symmetric_ae_eq (β L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ y, N.covariance y y ≤ L) (f : G.Bounded)
    (n : ℕ) (t : ℝ≥0) (x : V) :
    TensorTimePower.realize (PicardLiteralSpatial.Spatial G N) n
        (PicardLiteralTensor.symmetric G N β f n t x).val
      =ᵐ[TensorTimePower.timePi n] PicardLiteralSymmetricValue.value G N β f n t x :=
  (realize_symmetric_ae_eq_average G N β L hL hd f n t x).trans
    (Filter.Eventually.of_forall (fun s ↦
      PicardLiteralSymmetricValue.average_value G N β L hL hd f n t x s))

/-- The original finite extended diagonal supremum suffices for the literal
symmetric representative; no further real covariance bound is assumed. -/
theorem realize_symmetric_ae_eq_of_diagonalBound_lt_top (β : ℝ) (f : G.Bounded)
    (hfin : Covariance.diagonalBound N.covariance < ⊤) (n : ℕ) (t : ℝ≥0) (x : V) :
    TensorTimePower.realize (PicardLiteralSpatial.Spatial G N) n
        (PicardLiteralTensor.symmetric G N β f n t x).val
      =ᵐ[TensorTimePower.timePi n] PicardLiteralSymmetricValue.value G N β f n t x :=
  realize_symmetric_ae_eq G N β (Covariance.diagonalBound N.covariance).toReal
    Covariance.toReal_diagonalBound_nonneg (Covariance.diag_le_toReal_diagonalBound hfin)
    f n t x

/-- The literal symmetric coefficient series itself belongs to the actual
product-time L² domain, including order zero and covariance-null directions. -/
theorem memLp_value (β L : ℝ) (hL : 0 ≤ L) (hd : ∀ y, N.covariance y y ≤ L)
    (f : G.Bounded) (n : ℕ) (t : ℝ≥0) (x : V) :
    MemLp (PicardLiteralSymmetricValue.value G N β f n t x) 2
      (TensorTimePower.timePi n) :=
  (Lp.memLp (TensorTimePower.realize (PicardLiteralSpatial.Spatial G N) n
    (PicardLiteralTensor.symmetric G N β f n t x).val)).ae_eq
      (realize_symmetric_ae_eq G N β L hL hd f n t x)

/-- The manuscript's finite extended covariance diagonal gives membership of
the literal symmetric series without an additional real-bound hypothesis. -/
theorem memLp_value_of_diagonalBound_lt_top (β : ℝ) (f : G.Bounded)
    (hfin : Covariance.diagonalBound N.covariance < ⊤) (n : ℕ) (t : ℝ≥0) (x : V) :
    MemLp (PicardLiteralSymmetricValue.value G N β f n t x) 2
      (TensorTimePower.timePi n) :=
  memLp_value G N β (Covariance.diagonalBound N.covariance).toReal
    Covariance.toReal_diagonalBound_nonneg (Covariance.diag_le_toReal_diagonalBound hfin)
    f n t x

end PAM.PicardLiteralSymmetric

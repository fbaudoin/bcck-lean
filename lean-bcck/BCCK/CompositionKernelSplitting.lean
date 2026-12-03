module
public import BCCK.AppendSymmetry
public import BCCK.TemporalShiftComposition
public import BCCK.WienerWindowShift
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Symmetric tensor products on consecutive absolute intervals -/

@[expose] public section
open MeasureTheory Finset
open scoped BigOperators
noncomputable section
namespace BCCK.CompositionKernelSplitting
open PAM.OrderedWienerTensor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Full symmetrization of the completed product of the two consecutive blocks. -/
def symmetrizedAppend {n m : ℕ} (u : SymmetricPower H n) (v : SymmetricPower H m) :
    SymmetricPower H (n+m) :=
  HilbertSymmetrization.projection H (n+m) (CompletedTensorAppend.append H n m u.val v.val)

private theorem completedMap_append (e : H →ₗᵢ[ℝ] H) (n m : ℕ)
    (u : HilbertPower H n) (v : HilbertPower H m) :
    HilbertTensorTransport.completedMap e (n+m) (CompletedTensorAppend.append H n m u v) =
      CompletedTensorAppend.append H n m (HilbertTensorTransport.completedMap e n u)
        (HilbertTensorTransport.completedMap e m v) := by
  let B := CompletedTensorAppend.bilinear H n m
  let S := (HilbertTensorTransport.completedMap e n).toContinuousLinearMap
  let T := (HilbertTensorTransport.completedMap e m).toContinuousLinearMap
  let R := (HilbertTensorTransport.completedMap e (n+m)).toContinuousLinearMap
  have hp (f : Fin n → H) (g : Fin m → H) :
      R (B (pureHilbert H f) (pureHilbert H g)) = B (S (pureHilbert H f)) (T (pureHilbert H g)) := by
    simp only [B, S, T, R, CompletedTensorAppend.bilinear_apply,
      LinearIsometry.coe_toContinuousLinearMap, CompletedTensorAppend.append_pure,
      HilbertTensorTransport.completedMap_pure]
    congr 1
    funext j
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j <;>
      simp only [Fin.append_left, Fin.append_right]
  have he (f : Fin n → H) (w : HilbertPower H m) :
      R (B (pureHilbert H f) w) = B (S (pureHilbert H f)) (T w) := by
    have h := continuousLinearMap_ext_pure H (R.comp (B (pureHilbert H f)))
      ((B (S (pureHilbert H f))).comp T) (hp f)
    exact congrArg (fun L ↦ L w) h
  have h := continuousLinearMap_ext_pure H (R.comp (B.flip v))
    ((B.flip (T v)).comp S) (fun f ↦ he f v)
  exact congrArg (fun L ↦ L u) h

/-- The same slotwise time translation on both factors commutes with the full symmetric product. -/
theorem symmetricMap_symmetrizedAppend (e : H →ₗᵢ[ℝ] H) {n m : ℕ}
    (u : SymmetricPower H n) (v : SymmetricPower H m) :
    HilbertTensorTransport.symmetricMap e (n+m) (symmetrizedAppend u v) =
      symmetrizedAppend (HilbertTensorTransport.symmetricMap e n u)
        (HilbertTensorTransport.symmetricMap e m v) := by
  apply Subtype.ext
  change HilbertTensorTransport.completedMap e (n+m)
    (average H (n+m) (CompletedTensorAppend.append H n m u.val v.val)) =
    average H (n+m) (CompletedTensorAppend.append H n m
      (HilbertTensorTransport.completedMap e n u.val) (HilbertTensorTransport.completedMap e m v.val))
  rw [HilbertTensorTransport.completedMap_average, completedMap_append]

variable {X : Type*}
local notation "V" => TemporalNoise.Space H
local notation "J" => TemporalExtension.shift (H := H)
local notation "SymMap" => fun (b : ℝ) (hb : 0 ≤ b) ↦ HilbertTensorTransport.symmetricMap (J b hb)

/-- Positive-duration symmetric endpoint kernels in all finite orders. -/
abbrev KernelFamily (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (X : Type*) :=
  (n : ℕ) → (t : ℝ) → 0 < t → X → X → ↥(SymmetricPower (TemporalNoise.Space H) n)

variable (K : KernelFamily H X)

/-- Each original endpoint kernel on `(b,t)` is the all-slot shift of the elapsed-time kernel. -/
def intervalKernel (n : ℕ) (b t : ℝ) (hb : 0 ≤ b) (hbt : b < t) (x y : X) :
    SymmetricPower V n :=
  SymMap b hb n (K n (t-b) (sub_pos.mpr hbt) x y)

/-- The block product based at zero, reindexed by the exact equality of total degree. -/
def initialBlock (N : ℕ) (a t : ℝ) (ha : 0 < a) (hat : a < t)
    (x y : X) (ij : HasAntidiagonal.antidiagonal N) (z : X) : SymmetricPower V N :=
  Eq.ndrec (motive := fun k ↦ ↥(SymmetricPower V k))
    (symmetrizedAppend (K ij.val.1 a ha z y) (intervalKernel K ij.val.2 a t ha.le hat x z))
    (HasAntidiagonal.mem_antidiagonal.mp ij.property)

/-- The actual two shifted, symmetrized factors at the shared spatial point. -/
def intervalBlock (N : ℕ) (b a t : ℝ) (hb : 0 ≤ b) (ha : b < a) (hat : a < t)
    (x y : X) (ij : HasAntidiagonal.antidiagonal N) (z : X) : SymmetricPower V N :=
  Eq.ndrec (motive := fun k ↦ ↥(SymmetricPower V k))
    (symmetrizedAppend (intervalKernel K ij.val.1 b a hb ha z y)
      (intervalKernel K ij.val.2 a t (hb.trans ha.le) hat x z))
    (HasAntidiagonal.mem_antidiagonal.mp ij.property)

private theorem map_initialBlock (N : ℕ) (b a t : ℝ) (hb : 0 ≤ b) (ha : b < a) (hat : a < t)
    (x y : X) (ij : HasAntidiagonal.antidiagonal N) (z : X) :
    SymMap b hb N
      (initialBlock K N (a-b) (t-b) (sub_pos.mpr ha) (sub_lt_sub_right hat b) x y ij z) =
      intervalBlock K N b a t hb ha hat x y ij z := by
  obtain ⟨⟨n,m⟩,hmem⟩ := ij
  have hN := HasAntidiagonal.mem_antidiagonal.mp hmem
  change n+m = N at hN
  subst N
  change SymMap b hb (n+m) (symmetrizedAppend (K n (a-b) (sub_pos.mpr ha) z y)
    (intervalKernel K m (a-b) (t-b) (sub_pos.mpr ha).le (sub_lt_sub_right hat b) x z)) =
      symmetrizedAppend (intervalKernel K n b a hb ha z y)
        (intervalKernel K m a t (hb.trans ha.le) hat x z)
  rw [symmetricMap_symmetrizedAppend]
  congr 1
  unfold intervalKernel
  rw [← WienerWindowShift.symmetricMap_comp, TemporalShiftComposition.shift_add]
  have hshift : ∀ {s w : ℝ}, s = w → (hs : 0 ≤ s) → (hw : 0 ≤ w) → J s hs = J w hw := by
    rintro _ _ rfl _ _
    rfl
  rw [hshift (show b + (a-b) = a by ring)]
  have htime : ∀ {s w : ℝ} (hs : 0 < s) (hw : 0 < w), s = w → K m s hs x z = K m w hw x z := by
    rintro _ _ _ _ rfl
    rfl
  rw [htime _ (sub_pos.mpr hat) (show t-b-(a-b) = t-a by ring)]

variable [MeasurableSpace X] (μ : Measure X)

/-- A zero-start split with genuinely integrable blocks transports to arbitrary original starts. -/
theorem interval_of_initial (N : ℕ) (b a t : ℝ) (hb : 0 ≤ b) (ha : b < a) (hat : a < t)
    (x y : X)
    (hI : ∀ ij : HasAntidiagonal.antidiagonal N,
      Integrable (initialBlock K N (a-b) (t-b) (sub_pos.mpr ha) (sub_lt_sub_right hat b) x y ij) μ)
    (hs : (∑ ij : HasAntidiagonal.antidiagonal N,
      ∫ z, initialBlock K N (a-b) (t-b) (sub_pos.mpr ha) (sub_lt_sub_right hat b) x y ij z ∂μ) =
        K N (t-b) (sub_pos.mpr (ha.trans hat)) x y) :
    (∀ ij : HasAntidiagonal.antidiagonal N,
      Integrable (intervalBlock K N b a t hb ha hat x y ij) μ) ∧
    (∑ ij : HasAntidiagonal.antidiagonal N, ∫ z, intervalBlock K N b a t hb ha hat x y ij z ∂μ) =
      intervalKernel K N b t hb (ha.trans hat) x y := by
  let L := (SymMap b hb N).toContinuousLinearMap
  refine ⟨fun ij ↦ (L.integrable_comp (hI ij)).congr (ae_of_all μ
    (map_initialBlock K N b a t hb ha hat x y ij)), ?_⟩
  calc
    _ = ∑ ij : HasAntidiagonal.antidiagonal N,
        L (∫ z, initialBlock K N (a-b) (t-b) (sub_pos.mpr ha) (sub_lt_sub_right hat b) x y ij z ∂μ) := by
      apply Finset.sum_congr rfl
      intro ij _
      rw [← L.integral_comp_comm (hI ij)]
      exact integral_congr_ae (ae_of_all μ (fun z ↦
        (map_initialBlock K N b a t hb ha hat x y ij z).symm))
    _ = _ := (map_sum L _ Finset.univ).symm.trans (congrArg L hs)

end BCCK.CompositionKernelSplitting

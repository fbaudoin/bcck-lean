module

public import PAM.OrderedWienerRows
public import PAM.OrderedWienerFull

/-!
# The deterministic past of an ordered Wiener kernel

The past subspace is defined by the actual finite chronological prefix tensors,
then closed in the existing deterministic Hilbert norm. Appending an original
coordinate interval proves that every deterministic past-valued interval row
belongs to the constructed causal row realization.
-/

@[expose] public section

open MeasureTheory UniformSpace Set
open scoped NNReal TensorProduct BigOperators Topology ENNReal

noncomputable section

namespace PAM.OrderedWienerCausal

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- A degenerate chronological rectangle at one locally supplied vertex. -/
def zeroRectangle (y : V) : OrderedWienerCompletion.Rectangle V where
  left _ := 0
  right _ := 0
  site _ := y
  ordered _ := le_rfl
  separated _ _ _ := le_rfl

/-- The literal deterministic scalar kernel in the ordered zeroth domain.
A vertex is supplied locally, not as a global nonemptiness hypothesis. -/
def zeroKernel (y : V) (c : ℝ) : OrderedWienerCompletion.Domain G N 0 :=
  c • OrderedWienerRows.prefixKernel G N 0 (zeroRectangle y)

/-- Literal finite chronological prefix kernels whose used times lie in the deterministic past. -/
def generators (n : ℕ) (a : ℝ≥0) : Set (OrderedWienerCompletion.Domain G N n) :=
  {h | ∃ r : OrderedWienerCompletion.Rectangle V,
    (∀ i < n, r.right i ≤ a) ∧ h = OrderedWienerRows.prefixKernel G N n r}

/-- The deterministic past subspace in the original covariance-null Hilbert completion. -/
def Past (n : ℕ) (a : ℝ≥0) : Submodule ℝ (OrderedWienerCompletion.Domain G N n) :=
  (Submodule.span ℝ (generators G N n a)).topologicalClosure

/-- The deterministic past is norm closed by its construction. -/
theorem isClosed_past (n : ℕ) (a : ℝ≥0) :
    IsClosed (Past G N n a : Set (OrderedWienerCompletion.Domain G N n)) :=
  Submodule.isClosed_topologicalClosure _

/-- Every original chronological prefix ending in the past belongs to its past space. -/
theorem prefix_mem_past (n : ℕ) (a : ℝ≥0) (r : OrderedWienerCompletion.Rectangle V)
    (hr : ∀ i < n, r.right i ≤ a) :
    OrderedWienerRows.prefixKernel G N n r ∈ Past G N n a :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨r, hr, rfl⟩)

/-- Zeroth-order deterministic scalar kernels belong to every deterministic past. -/
theorem zeroKernel_mem_past (y : V) (c : ℝ) (a : ℝ≥0) :
    zeroKernel G N y c ∈ Past G N 0 a := by
  apply (Past G N 0 a).smul_mem
  apply prefix_mem_past
  intro i hi
  exact False.elim (Nat.not_lt_zero _ hi)

/-- Later deterministic past spaces contain earlier ones. -/
theorem past_mono (n : ℕ) {a b : ℝ≥0} (hab : a ≤ b) :
    Past G N n a ≤ Past G N n b := by
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro h ⟨r, hr, rfl⟩
  exact ⟨r, fun i hi ↦ (hr i hi).trans hab, rfl⟩

/-- Replacing unused presentation data leaves the actual deterministic prefix class unchanged. -/
theorem prefix_eq_of_used_eq (n : ℕ) (r s : OrderedWienerCompletion.Rectangle V)
    (hl : ∀ i < n, r.left i = s.left i)
    (hr : ∀ i < n, r.right i = s.right i)
    (hy : ∀ i < n, r.site i = s.site i) :
    OrderedWienerRows.prefixKernel G N n r = OrderedWienerRows.prefixKernel G N n s := by
  apply (OrderedWienerCompletion.tensor G N n).injective
  rw [OrderedWienerRows.tensor_prefix, OrderedWienerRows.tensor_prefix]
  unfold OrderedWienerCompletion.rectangleTensor OrderedWienerFixedGrid.rectangle
  congr 1
  funext i
  rw [hl i i.isLt, hr i i.isLt, hy i i.isLt]

/-- The auxiliary local vertex does not affect the actual deterministic scalar zeroth kernel. -/
theorem zeroKernel_eq (y z : V) (c : ℝ) : zeroKernel G N y c = zeroKernel G N z c := by
  unfold zeroKernel
  congr 1
  apply prefix_eq_of_used_eq G N 0
  all_goals intro i hi; exact False.elim (Nat.not_lt_zero _ hi)

section CompleteNoise

variable [μ.IsComplete]

/-- The ordered zeroth kernel integrates to its original scalar constant. -/
theorem integral_zeroKernel (y : V) (c : ℝ) :
    OrderedWienerCompletion.integral G N 0 (zeroKernel G N y c) =
      OrderedWienerFull.constant N c := by
  rw [zeroKernel, map_smul, OrderedWienerRows.integral_prefix]
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul c (OrderedWienerCompletion.rectangleIntegral N 0 (zeroRectangle y)),
    OrderedWienerLinear.wordLp_ae_eq N (zeroRectangle y).left (zeroRectangle y).right
      (zeroRectangle y).ordered (zeroRectangle y).separated 0 (zeroRectangle y).site,
    OrderedWienerFull.constant_ae_eq N c] with ω hs hw hc
  rw [hs, hc]
  change c * OrderedWienerLinear.wordLp N _ _ _ _ 0 _ ω = c
  rw [hw]
  simp only [OrderedWienerRectangles.word, mul_one]

/-- The literal deterministic scalar zeroth kernel has its original absolute-value norm. -/
theorem norm_zeroKernel (y : V) (c : ℝ) : ‖zeroKernel G N y c‖ = |c| := by
  rw [← (OrderedWienerCompletion.integral G N 0).norm_map, integral_zeroKernel,
    (OrderedWienerFull.constant N).norm_map, Real.norm_eq_abs]

end CompleteNoise

/-- Append one original coordinate interval after a finite chronological prefix,
using a degenerate tail; no additional model hypothesis is required. -/
def append (n : ℕ) (r : OrderedWienerCompletion.Rectangle V) (a b : ℝ≥0) (y : V)
    (hab : a ≤ b) (hpast : ∀ i < n, r.right i ≤ a) : OrderedWienerCompletion.Rectangle V where
  left i := if hi : i < n then r.left i else if i = n then a else b
  right i := if hi : i < n then r.right i else b
  site i := if hi : i < n then r.site i else y
  ordered i := by
    by_cases hi : i < n
    · simp only [dite_eq_left hi]
      exact r.ordered i
    · simp only [dite_eq_right hi]
      split_ifs
      · exact hab
      · exact le_rfl
  separated i j hij := by
    by_cases hj : j < n
    · have hi : i < n := hij.trans hj
      simp only [dite_eq_left hi, dite_eq_left hj]
      exact r.separated i j hij
    · by_cases hi : i < n
      · simp only [dite_eq_left hi, dite_eq_right hj]
        split_ifs
        · exact hpast i hi
        · exact (hpast i hi).trans hab
      · have hjn : j ≠ n := by omega
        simp only [dite_eq_right hi, dite_eq_right hj, ite_eq_right hjn]
        exact le_rfl

/-- Appending a last interval preserves every original deterministic prefix class. -/
theorem prefix_append (n : ℕ) (r : OrderedWienerCompletion.Rectangle V)
    (a b : ℝ≥0) (y : V) (hab : a ≤ b) (hpast : ∀ i < n, r.right i ≤ a) :
    OrderedWienerRows.prefixKernel G N n (append n r a b y hab hpast) =
      OrderedWienerRows.prefixKernel G N n r := by
  apply prefix_eq_of_used_eq G N n
  · intro i hi
    simp only [append, dite_eq_left hi]
  · intro i hi
    simp only [append, dite_eq_left hi]
  · intro i hi
    simp only [append, dite_eq_left hi]

/-- Tensoring with one physical coordinate, after the proved deterministic
Hilbert equivalence of the original ordered domain. -/
def tensorVector (n : ℕ) (y : V) : OrderedWienerCompletion.Domain G N n →L[ℝ]
    OrderedWienerRows.Value G N n := by
  let S := SpatialCovarianceHilbert.Hilbert (SpatialCovarianceHilbert.ofGraphNoise G N)
  let A := OrderedWienerCompletion.Hilbert G N n
  let L : A →L[ℝ] S →L[ℝ] Completion (S ⊗[ℝ] A) := TensorLp.vector
  exact (L.flip (CoordinateNoiseIntegral.vector G N y)).comp
    (OrderedWienerCompletion.hilbertEquiv G N n).toLinearIsometry.toContinuousLinearMap

/-- The coordinate interval row is continuous linear in its deterministic prefix. -/
def row (n : ℕ) (a b : ℝ≥0) (y : V) : OrderedWienerCompletion.Domain G N n →L[ℝ]
    Lp (OrderedWienerRows.Value G N n) 2 HilbertStepEnergy.timeMeasure :=
  (TensorLp.indicator (E := OrderedWienerRows.Value G N n) HilbertStepEnergy.timeMeasure (measurableSet_Ioc (a := a) (b := b))
    (by rw [HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)).comp
      (tensorVector G N n y)

/-- The deterministic coordinate row is its original tensor-valued time indicator. -/
theorem row_apply (n : ℕ) (a b : ℝ≥0) (y : V) (d : OrderedWienerCompletion.Domain G N n) :
    row G N n a b y d = indicatorConstLp 2 (measurableSet_Ioc (a := a) (b := b))
      (by rw [HilbertStepEnergy.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)
      (((CoordinateNoiseIntegral.vector G N y ⊗ₜ[ℝ]
        OrderedWienerCompletion.hilbertEquiv G N n d) :
          SpatialCovarianceHilbert.Hilbert (SpatialCovarianceHilbert.ofGraphNoise G N) ⊗[ℝ]
            OrderedWienerCompletion.Hilbert G N n) : OrderedWienerRows.Value G N n) := rfl

/-- The deterministic last-row realization has norm-closed image. -/
theorem isClosed_range_realize (n : ℕ) :
    IsClosed (Set.range (OrderedWienerRows.realize G N n)) :=
  (OrderedWienerRows.realize G N n).isometry.isUniformInducing.isComplete_range.isClosed

set_option maxHeartbeats 1600000 in
/-- Appending a final interval has exactly its literal deterministic last-row value. -/
theorem realize_prefix_append (n : ℕ) (r : OrderedWienerCompletion.Rectangle V)
    (a b : ℝ≥0) (y : V) (hab : a ≤ b) (hpast : ∀ i < n, r.right i ≤ a) :
    OrderedWienerRows.realize G N n
      (OrderedWienerRows.prefixKernel G N (n + 1) (append n r a b y hab hpast)) =
        row G N n a b y (OrderedWienerRows.prefixKernel G N n r) := by
  calc
    _ = OrderedWienerRows.step G N n (append n r a b y hab hpast) := by
      unfold OrderedWienerRows.prefixKernel
      erw [OrderedWienerRows.realize_mk]
      simp only [OrderedWienerRows.raw, Finsupp.linearCombination_single, one_smul]
    _ = _ := by
      rw [OrderedWienerRows.step, prefix_append G N n r a b y hab hpast]
      simpa only [append, dite_eq_right (Nat.lt_irrefl n), ite_eq_left rfl] using
        (row_apply G N n a b y (OrderedWienerRows.prefixKernel G N n r)).symm

/-- Every original chronological interval row is actually realized by appending
its interval to the independent deterministic prefix tensor. -/
theorem row_prefix_mem_range (n : ℕ) (r : OrderedWienerCompletion.Rectangle V)
    (a b : ℝ≥0) (y : V) (hab : a ≤ b) (hpast : ∀ i < n, r.right i ≤ a) :
    row G N n a b y (OrderedWienerRows.prefixKernel G N n r) ∈
      LinearMap.range (OrderedWienerRows.realize G N n).toLinearMap :=
  ⟨OrderedWienerRows.prefixKernel G N (n + 1) (append n r a b y hab hpast),
    realize_prefix_append G N n r a b y hab hpast⟩

/-- Every deterministic past tensor, including arbitrary covariance-null limits,
gives an actual realized coordinate interval row. -/
theorem row_mem_range_of_past (n : ℕ) (a b : ℝ≥0) (y : V) (hab : a ≤ b)
    (d : OrderedWienerCompletion.Domain G N n) (hd : d ∈ Past G N n a) :
    row G N n a b y d ∈ LinearMap.range (OrderedWienerRows.realize G N n).toLinearMap := by
  let R := LinearMap.range (OrderedWienerRows.realize G N n).toLinearMap
  let A := R.comap (row G N n a b y).toLinearMap
  have hR : IsClosed (R : Set (Lp (OrderedWienerRows.Value G N n) 2 HilbertStepEnergy.timeMeasure)) :=
    isClosed_range_realize G N n
  have hA : IsClosed (A : Set (OrderedWienerCompletion.Domain G N n)) :=
    hR.preimage (row G N n a b y).continuous
  have hle : Past G N n a ≤ A := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨r, hr, rfl⟩
      exact row_prefix_mem_range G N n r a b y hab hr
    · exact hA
  exact hle hd

/-- The causal last-row space whose entire ordered kernel lies before the
specified terminal horizon, as a subspace of the actual deterministic L² rows. -/
def RowPast (n : ℕ) (T : ℝ≥0) :
    Submodule ℝ (Lp (OrderedWienerRows.Value G N n) 2 HilbertStepEnergy.timeMeasure) :=
  (Past G N (n + 1) T).map (OrderedWienerRows.realize G N n).toLinearMap

/-- The bounded-horizon causal row image is closed in the original L² norm. -/
theorem isClosed_rowPast (n : ℕ) (T : ℝ≥0) :
    IsClosed (RowPast G N n T :
      Set (Lp (OrderedWienerRows.Value G N n) 2 HilbertStepEnergy.timeMeasure)) := by
  change IsClosed ((OrderedWienerRows.realize G N n) ''
    (Past G N (n + 1) T : Set (OrderedWienerCompletion.Domain G N (n + 1))))
  exact (OrderedWienerRows.realize G N n).isometry.isClosedEmbedding.isClosedMap _
    (isClosed_past G N (n + 1) T)

/-- The appended deterministic kernel remains in the stated terminal past. -/
theorem prefix_append_mem_past (n : ℕ) (r : OrderedWienerCompletion.Rectangle V)
    (a b T : ℝ≥0) (y : V) (hab : a ≤ b) (hbT : b ≤ T)
    (hpast : ∀ i < n, r.right i ≤ a) :
    OrderedWienerRows.prefixKernel G N (n + 1) (append n r a b y hab hpast) ∈
      Past G N (n + 1) T := by
  apply prefix_mem_past G N (n + 1) T
  intro i hi
  by_cases hin : i < n
  · simp only [append, dite_eq_left hin]
    exact ((hpast i hin).trans hab).trans hbT
  · simp only [append, dite_eq_right hin]
    exact hbT

/-- A literal finite chronological prefix yields a last row in the terminal past. -/
theorem row_prefix_mem_rowPast (n : ℕ) (r : OrderedWienerCompletion.Rectangle V)
    (a b T : ℝ≥0) (y : V) (hab : a ≤ b) (hbT : b ≤ T)
    (hpast : ∀ i < n, r.right i ≤ a) :
    row G N n a b y (OrderedWienerRows.prefixKernel G N n r) ∈ RowPast G N n T :=
  ⟨OrderedWienerRows.prefixKernel G N (n + 1) (append n r a b y hab hpast),
    prefix_append_mem_past G N n r a b T y hab hbT hpast,
    realize_prefix_append G N n r a b y hab hpast⟩

/-- Closed deterministic past limits produce actual bounded-horizon causal rows. -/
theorem row_mem_rowPast_of_past (n : ℕ) (a b T : ℝ≥0) (y : V) (hab : a ≤ b) (hbT : b ≤ T)
    (d : OrderedWienerCompletion.Domain G N n) (hd : d ∈ Past G N n a) :
    row G N n a b y d ∈ RowPast G N n T := by
  let A := (RowPast G N n T).comap (row G N n a b y).toLinearMap
  have hA : IsClosed (A : Set (OrderedWienerCompletion.Domain G N n)) :=
    (isClosed_rowPast G N n T).preimage (row G N n a b y).continuous
  have hle : Past G N n a ≤ A := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨r, hr, rfl⟩
      exact row_prefix_mem_rowPast G N n r a b T y hab hbT hr
    · exact hA
  exact hle hd

end PAM.OrderedWienerCausal

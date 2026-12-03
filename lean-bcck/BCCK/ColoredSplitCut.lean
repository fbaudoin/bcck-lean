module
public import BCCK.CovarianceTemporalMask
public import BCCK.ColoredEndpointBlock
public import BCCK.ChainSplitPartition

/-! # Actual finite colored cut-vector partition on the original temporal product

Each strict before/after prefix window masks the full original ordered endpoint test.
The masks are genuine finite-energy covariance tests and give actual tensor vectors.
Original temporal singleton nullness, rather than pointwise boundary equality, proves
that their finite sum is the original ordered vector. Full projection gives exactly
the original symmetric source kernel, with its canonical-typed alias verified elsewhere.
The restriction also contracts the full ordered-vector norm. All degrees include zero.
-/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredSplitCut
open PAM.OrderedWienerTensor

/-- The prescribed strict prefix/suffix window in the original time coordinates. -/
def window {N : ℕ} (a : ℝ) (k : Fin (N+1)) : Set (Fin N → ℝ) :=
  {t | ChainSplitPartition.slotWindow a k t}

/-- The actual finite strict time window is measurable. -/
theorem measurable_window {N : ℕ} (a : ℝ) (k : Fin (N+1)) :
    MeasurableSet (window a k) := by
  classical
  unfold window ChainSplitPartition.slotWindow
  simp only [Set.ofPred_forall,Set.ofPred_and]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter (fun _ : i.val < k.val ↦
      measurableSet_lt (measurable_pi_apply i) measurable_const)
  · exact MeasurableSet.iInter (fun _ : k.val ≤ i.val ↦
      measurableSet_lt measurable_const (measurable_pi_apply i))

/-- Original positive-time product tuples avoid the fixed split time almost everywhere. -/
theorem ae_avoid_split (N : ℕ) (a : ℝ) :
    ∀ᵐ t ∂PositiveTimePiL2Equivalence.realMeasure N, ∀ i : Fin N, t i ≠ a := by
  let : NullSingletonClass TemporalNoise.timeMeasure := by
    unfold TemporalNoise.timeMeasure
    infer_instance
  apply ae_all_iff.mpr
  intro i
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin N ↦ TemporalNoise.timeMeasure) i).ae
    (Measure.ae_ne TemporalNoise.timeMeasure a)

section Sum
variable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν]
  {K : Y → Y → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
  (S : ℕ → Set Y) (hS : ∀ k, MeasurableSet (S k))
  (hadmS : ∀ k, AdmissibleTests.Admissible ν K ((S k).indicator (fun _ ↦ (1 : ℝ))))
  (hcover : ∀ y, ∀ᶠ k in atTop, y ∈ S k)
local notation "CV" => CovarianceTemporalTests.vector ν hK S hS hadmS hcover

/-- Finite raw temporal-a.e. partitions pass through the actual original test-vector map. -/
private theorem sum_vectors_of_ae {ι : Type*} [Fintype ι] (N : ℕ)
    (f : ι → CovarianceTemporalTests.TestSpace ν hK N)
    (g : CovarianceTemporalTests.TestSpace ν hK N)
    (h : ∀ᵐ t ∂PositiveTimePiL2Equivalence.realMeasure N, ∀ x,
      (∑ i, (f i : (Fin N → ℝ) × (Fin N → Y) → ℝ) (t,x)) =
        (g : (Fin N → ℝ) × (Fin N → Y) → ℝ) (t,x)) :
    (∑ i, CV N (f i)) = CV N g := by
  classical
  let L := CovarianceTemporalTests.linearMap ν hK S hS hadmS hcover N
  have he : L (∑ i, f i) = CV N g := by
    apply CovarianceTemporalMask.vector_congr_ae
    filter_upwards [h] with t ht
    intro x
    simpa only [Submodule.coe_sum,Finset.sum_apply] using ht x
  exact (map_sum L f Finset.univ).symm.trans he
end Sum

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (heat : SourceHeatKernelProperties.Properties μ p)
  (β γ r C : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hC : 0 ≤ C)
  (hD : 0 < 1+2*γ-r) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
local notation "RK" => RieszKernel.kernel γ p
local notation "hRK" => RieszKernel.measurable γ p heat.measurable
local notation "Base" => SobolevCompletion.Hilbert (AdmissiblePotential.transform μ hRK)
local notation "H" => TemporalNoise.Space Base
local notation "Cut" => RieszProductCutoffs.admissible_cutoff μ p heat.measurable heat.nonneg
  heat.mass r C hu heat.symmetric heat.chapman γ hγ h2γr
local notation "Cover" => RieszProductCutoffs.eventually_mem_cutoff μ
local notation "V" => CovarianceTemporalTests.vector μ hRK (spanningSets μ)
  (measurableSet_spanningSets μ) Cut Cover
local notation "Ord" => FundamentalColoredTensor.orderedTest μ p β heat.measurable heat.nonneg
  heat.mass heat.symmetric heat.chapman γ r C hγ h2γr hC hD hu

/-- Full joint admissibility of each literal original ordered cut coefficient. -/
def cutTest {N : ℕ} (a T : ℝ) (hT : 0 < T) (x y : X) (k : Fin (N+1)) :
    CovarianceTemporalTests.TestSpace μ hRK N :=
  CovarianceTemporalMask.test μ hRK (window a k) (measurable_window a k) (Ord N T hT x y)

/-- The actual original covariance tensor of that full cut test. -/
def cut {N : ℕ} (a T : ℝ) (hT : 0 < T) (x y : X) (k : Fin (N+1)) : HilbertPower H N :=
  V N (cutTest μ p heat β γ r C hγ h2γr hC hD hu a T hT x y k)
local notation "CT" => cutTest μ p heat β γ r C hγ h2γr hC hD hu
local notation "B" => cut μ p heat β γ r C hγ h2γr hC hD hu

/-- Every cut test retains the exact literal windowed original endpoint coefficient. -/
theorem cutTest_apply {N : ℕ} (a T : ℝ) (hT : 0 < T) (x y : X) (k : Fin (N+1))
    (t : Fin N → ℝ) (v : Fin N → X) :
    (CT a T hT x y k : (Fin N → ℝ) × (Fin N → X) → ℝ) (t,v) =
      ChainSplitPartition.windowedOrdered p β a T x y k (fun i ↦ (t i,v i)) := by
  classical
  change (window a k).indicator
    (fun s ↦ FundamentalColoredTensor.raw p β N T x y (s,v)) t = _
  unfold ChainSplitPartition.windowedOrdered
  split_ifs with ht
  · rw [indicator_of_mem ht]
    exact (FundamentalKernel.ordered_eq_chain p β y N T x (fun i ↦ (t i,v i))).symm
  · rw [indicator_of_notMem ht]

include μ p heat β γ r C hγ h2γr hC hD hu in
/-- The genuine finite cut-vector sum is exactly the original ordered-test vector. -/
theorem sum_cut {N : ℕ} (a T : ℝ) (hT : 0 < T) (x y : X) :
    (∑ k : Fin (N+1), B a T hT x y k) = V N (Ord N T hT x y) := by
  apply sum_vectors_of_ae (K := RK) μ hRK (spanningSets μ)
    (measurableSet_spanningSets μ) Cut Cover N
    (fun k ↦ CT a T hT x y k) (Ord N T hT x y)
  filter_upwards [ae_avoid_split N a] with t ht
  intro v
  calc
    (∑ k : Fin (N+1), (CT a T hT x y k :
        (Fin N → ℝ) × (Fin N → X) → ℝ) (t,v)) =
      ∑ k : Fin (N+1), ChainSplitPartition.windowedOrdered p β a T x y k
        (fun i ↦ (t i,v i)) := by
        apply Finset.sum_congr rfl
        intro k _
        exact cutTest_apply μ p heat β γ r C hγ h2γr hC hD hu a T hT x y k t v
    _ = FundamentalKernel.ordered p β T x y (fun i ↦ (t i,v i)) :=
      (ChainSplitPartition.ordered_sum_windowed p β a T x y (fun i ↦ (t i,v i)) ht).symm
    _ = _ := FundamentalKernel.ordered_eq_chain p β y N T x (fun i ↦ (t i,v i))

/-- Each actual cut contracts the full original ordered-vector norm. -/
theorem norm_cut_le {N : ℕ} (a T : ℝ) (hT : 0 < T) (x y : X) (k : Fin (N+1)) :
    ‖B a T hT x y k‖ ≤ ‖V N (Ord N T hT x y)‖ :=
  CovarianceTemporalMask.norm_vector_test_le μ hRK (spanningSets μ)
    (measurableSet_spanningSets μ) Cut Cover (window a k) (measurable_window a k) (Ord N T hT x y)

include μ p heat β γ r C hγ h2γr hC hD hu in
/-- Full projection of all cuts recovers the actual original source symmetric kernel. -/
theorem sum_projected_cut {N : ℕ} (a T : ℝ) (hT : 0 < T) (x y : X) :
    (∑ k : Fin (N+1), HilbertSymmetrization.projection H N (B a T hT x y k)) =
      ColoredEndpointBlock.kernel μ p heat β γ r C hγ h2γr hC hD hu N T hT x y := by
  let L := HilbertSymmetrization.projection H N
  calc
    _ = L (∑ k : Fin (N+1), B a T hT x y k) := (map_sum L _ Finset.univ).symm
    _ = L (V N (Ord N T hT x y)) :=
      congrArg L (sum_cut μ p heat β γ r C hγ h2γr hC hD hu a T hT x y)
    _ = _ := ColoredEndpointBlock.projection_eq_kernel μ p heat β γ r C hγ h2γr hC hD hu
      N T hT x y
end BCCK.ColoredSplitCut

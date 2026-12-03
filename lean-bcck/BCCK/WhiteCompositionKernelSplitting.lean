module
public import BCCK.WhiteCompositionMajorant
public import BCCK.CompositionKernelSplitting

/-! # Exact finite white kernel splitting before Wiener integration -/

@[expose] public section
open MeasureTheory Finset Set
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteCompositionKernelSplitting
open PAM.OrderedWienerTensor

variable {X : Type*}

/-- On the strict time simplex, the full white scalar average has exactly the source
normalization `β^n/n!`. -/
theorem scalarAverage_of_chronological (p : ℝ → X → X → ℝ) (β t : ℝ) (n : ℕ)
    (x y : X) (w : Fin n → ℝ × X) (hw : HeatChaosKernel.chronological (fun i ↦ (w i).1) t) :
    WhiteTensorAveraging.scalarAverage n (FundamentalKernel.ordered p β t x y) w =
      (β^n / n.factorial) * FundamentalKernel.pathProduct p t x y w := by
  classical
  let e : Equiv.Perm (Fin n) := Equiv.refl _
  unfold WhiteTensorAveraging.scalarAverage
  rw [Finset.sum_eq_single e]
  · change (n.factorial : ℝ)⁻¹ * FundamentalKernel.ordered p β t x y w = _
    rw [FundamentalKernel.ordered, ite_eq_left hw, div_eq_mul_inv]
    ring
  · intro q _ hq
    have hn : ¬ HeatChaosKernel.chronological (fun i ↦ (w (q i)).1) t := by
      intro hz
      apply hq
      exact (HeatChaosKernel.permutation_eq_sort (fun i ↦ (w i).1) q hz.1).trans
        (HeatChaosKernel.permutation_eq_sort (fun i ↦ (w i).1) e (by simpa [e] using hw.1)).symm
    exact ite_eq_right hn
  · intro he
    exact (he (Finset.mem_univ e)).elim

variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C) (hr : 0 ≤ r) (hr1 : r < 1)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))
local notation "V" => WhiteNoiseSpace.Space μ
local notation "ub" => FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu
local notation "K" => FundamentalWhiteTensor.kernel μ p β heat r C hr hr1 hC.le ub
local notation "Cut" => WhiteSplitCutTensor.cut μ p heat β r C hr hr1 hC.le ub
local notation "Block" => WhiteEndpointBlockTensor.block μ p heat β r C hr hr1 hC.le ub
local notation "Initial" => CompositionKernelSplitting.initialBlock K
local notation "Proj" => HilbertSymmetrization.projection V

include hdw hl D basis in
private theorem integrate_initial_block (N : ℕ) (a t : ℝ) (ha : 0 < a) (hat : a < t)
    (x y : X) (ij : HasAntidiagonal.antidiagonal N) :
    Integrable (Initial N a t ha hat x y ij) μ ∧
    (∫ z, Initial N a t ha hat x y ij z ∂μ) =
      Proj N (Cut a t (ha.trans hat) x y (Finset.Nat.antidiagonalEquivFin N ij)) := by
  obtain ⟨⟨n,m⟩,hmem⟩ := ij
  have hN := HasAntidiagonal.mem_antidiagonal.mp hmem
  change n+m = N at hN
  subst N
  let L := Proj (n+m)
  have hI := WhiteEndpointBlockIntegrability.integrable_block μ p heat β r dw c C
    hdw hc hC hr hr1 hl hu D basis n m a t ha hat x y
  have hrep (z : X) : Initial (n+m) a t ha hat x y ⟨(n,m),hmem⟩ z =
      L (Block n m a t ha hat x y z) :=
    WhiteEndpointBlockTensor.projection_sym μ p heat β r C hr hr1 hC.le ub n m a t ha hat x y z
  refine ⟨(L.integrable_comp hI).congr (ae_of_all μ (fun z ↦ (hrep z).symm)), ?_⟩
  calc
    _ = ∫ z, L (Block n m a t ha hat x y z) ∂μ := integral_congr_ae (ae_of_all μ hrep)
    _ = L (∫ z, Block n m a t ha hat x y z ∂μ) := L.integral_comp_comm hI
    _ = _ := congrArg L (WhiteSplitBlockIntegral.integral_block p β μ heat r dw c C
      hdw hc hC hr hr1 hl hu D basis n m a t ha hat x y)

include hdw hl D basis in
/-- The finite splitting of the deterministic symmetric kernel, based at zero. -/
theorem initial (N : ℕ) (a t : ℝ) (ha : 0 < a) (hat : a < t) (x y : X) :
    (∀ ij : HasAntidiagonal.antidiagonal N, Integrable (Initial N a t ha hat x y ij) μ) ∧
    (∑ ij : HasAntidiagonal.antidiagonal N, ∫ z, Initial N a t ha hat x y ij z ∂μ) =
      K N t (ha.trans hat) x y := by
  let f (k : Fin (N+1)) := Proj N (Cut a t (ha.trans hat) x y k)
  have h := integrate_initial_block μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis
    N a t ha hat x y
  refine ⟨fun ij ↦ (h ij).1, ?_⟩
  calc
    _ = ∑ ij : HasAntidiagonal.antidiagonal N, f (Finset.Nat.antidiagonalEquivFin N ij) :=
      Finset.sum_congr rfl (fun ij _ ↦ (h ij).2)
    _ = ∑ k : Fin (N+1), f k := Equiv.sum_comp (Finset.Nat.antidiagonalEquivFin N) f
    _ = _ := by
      dsimp only [f]
      rw [← map_sum, WhiteSplitCutTensor.sum_cut]
      rfl

include hdw hl D basis in
/-- `eq:kernel-splitting` for white noise on every absolute interval, before applying `I_N`. -/
theorem interval (N : ℕ) (b a t : ℝ) (hb : 0 ≤ b) (ha : b < a) (hat : a < t) (x y : X) :
    (∀ ij : HasAntidiagonal.antidiagonal N,
      Integrable (CompositionKernelSplitting.intervalBlock K N b a t hb ha hat x y ij) μ) ∧
    (∑ ij : HasAntidiagonal.antidiagonal N,
      ∫ z, CompositionKernelSplitting.intervalBlock K N b a t hb ha hat x y ij z ∂μ) =
      CompositionKernelSplitting.intervalKernel K N b t hb (ha.trans hat) x y := by
  obtain ⟨hI,h⟩ := initial μ p heat β r dw c C hdw hc hC hr hr1 hl hu D basis N
    (a-b) (t-b) (sub_pos.mpr ha) (sub_lt_sub_right hat b) x y
  exact CompositionKernelSplitting.interval_of_initial K μ N b a t hb ha hat x y hI h

omit [BorelSpace X] [SecondCountableTopology X] in
/-- The disjoint-window product on the original noise in arbitrary absolute intervals. -/
theorem coefficient_product_ae (n m : ℕ) (b a t : ℝ) (hb : 0 ≤ b) (ha : b < a) (hat : a < t)
    (x y z : X) :
    let early := CompositionKernelSplitting.intervalKernel K n b a hb ha z y
    let late := CompositionKernelSplitting.intervalKernel K m a t (hb.trans ha.le) hat x z
    let coeff := WhiteCompositionMajorant.intervalCoefficient μ p heat β r dw c C
      hc hC hr hr1 hu D basis
    HilbertWienerTransport.integral D basis (n+m)
      (CompositionKernelSplitting.symmetrizedAppend early late) =ᵐ[P]
      (fun ω ↦ coeff a t (hb.trans ha.le) hat m x z ω * coeff b a hb ha n z y ω) := by
  have hd : Disjoint (Ioo b (b+(a-b))) (Ioo a (a+(t-a))) := by
    rw [show b+(a-b) = a by ring, show a+(t-a) = t by ring]
    exact Set.disjoint_left.mpr (fun _ hw hw' ↦ (not_lt_of_gt hw.2) hw'.1)
  have h := ShiftedWienerSupport.shifted_product_ae D basis b a hb (hb.trans ha.le) (a-b) (t-a)
    hd n m (K n (a-b) (sub_pos.mpr ha) z y) (K m (t-a) (sub_pos.mpr hat) x z)
    (FundamentalWindowSupport.white_sections p β μ heat r C hC.le ub hr hr1
      n (a-b) (sub_pos.mpr ha) z y)
    (FundamentalWindowSupport.white_sections p β μ heat r C hC.le ub hr hr1
      m (t-a) (sub_pos.mpr hat) x z)
  exact h.trans (ae_of_all _ (fun ω ↦ mul_comm _ _))

end BCCK.WhiteCompositionKernelSplitting

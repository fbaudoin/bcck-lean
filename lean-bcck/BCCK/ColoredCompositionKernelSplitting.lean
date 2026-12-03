module
public import BCCK.ColoredCompositionMajorant
public import BCCK.CompositionKernelSplitting

/-! # Exact finite colored kernel splitting before Wiener integration -/

@[expose] public section
open MeasureTheory Finset UniformSpace Set
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredCompositionKernelSplitting
open PAM.OrderedWienerTensor

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hD : 0 < 1+2*γ-r)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
local notation "V" => TemporalNoise.Space (SobolevCompletion.Hilbert
  (AdmissiblePotential.transform μ (RieszKernel.measurable γ p heat.measurable)))
local notation "J" => TemporalExtension.shift (H := SobolevCompletion.Hilbert
  (AdmissiblePotential.transform μ (RieszKernel.measurable γ p heat.measurable)))
local notation "ub" => FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu
local notation "K" => ColoredEndpointBlock.kernel μ p heat β γ r C hγ h2γr hC.le hD ub
local notation "Cut" => ColoredSplitCut.cut μ p heat β γ r C hγ h2γr hC.le hD ub
local notation "Block" => ColoredBlockIntegrability.block μ p heat β r dw c C hc hC γ hγ h2γr hD hu
local notation "O" => ColoredOrderedNorm.ordered μ p heat β r dw c C hc hC γ hγ h2γr hD hu
local notation "Initial" => CompositionKernelSplitting.initialBlock K
local notation "Proj" => HilbertSymmetrization.projection V

include hdw hl in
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
  have hI := ColoredBlockIntegrability.integrable_block μ p heat β r dw c C
    hdw hc hC γ hγ h2γr hD hl hu n m a t ha hat x y
  have hrep (z : X) : Initial (n+m) a t ha hat x y ⟨(n,m),hmem⟩ z =
      L (Block n m a t ha hat x y z) := by
    let u := O n a ha z y
    let v := O m (t-a) (sub_pos.mpr hat) x z
    let e := J a ha.le
    change L (CompletedTensorAppend.append V n m (average V n u)
      (HilbertTensorTransport.completedMap e m (average V m v))) =
      L (CompletedTensorAppend.append V n m u (HilbertTensorTransport.completedMap e m v))
    exact (congrArg (fun w ↦ L (CompletedTensorAppend.append V n m (average V n u) w))
      (HilbertTensorTransport.completedMap_average e m v)).trans
      (AppendSymmetry.projection_append V n m u (HilbertTensorTransport.completedMap e m v))
  refine ⟨(L.integrable_comp hI).congr (ae_of_all μ (fun z ↦ (hrep z).symm)), ?_⟩
  calc
    _ = ∫ z, L (Block n m a t ha hat x y z) ∂μ := integral_congr_ae (ae_of_all μ hrep)
    _ = L (∫ z, Block n m a t ha hat x y z ∂μ) := L.integral_comp_comm hI
    _ = _ := congrArg L (ColoredSplitBlockIntegral.integral_block μ p heat β r dw c C
      hdw hc hC γ hγ h2γr hD hl hu n m a t ha hat x y)

include hdw hl in
/-- The finite splitting of the deterministic symmetric kernel, based at zero. -/
theorem initial (N : ℕ) (a t : ℝ) (ha : 0 < a) (hat : a < t) (x y : X) :
    (∀ ij : HasAntidiagonal.antidiagonal N, Integrable (Initial N a t ha hat x y ij) μ) ∧
    (∑ ij : HasAntidiagonal.antidiagonal N, ∫ z, Initial N a t ha hat x y ij z ∂μ) =
      K N t (ha.trans hat) x y := by
  let f (k : Fin (N+1)) := Proj N (Cut a t (ha.trans hat) x y k)
  have h := integrate_initial_block μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
    N a t ha hat x y
  refine ⟨fun ij ↦ (h ij).1, ?_⟩
  calc
    _ = ∑ ij : HasAntidiagonal.antidiagonal N, f (Finset.Nat.antidiagonalEquivFin N ij) :=
      Finset.sum_congr rfl (fun ij _ ↦ (h ij).2)
    _ = ∑ k : Fin (N+1), f k := Equiv.sum_comp (Finset.Nat.antidiagonalEquivFin N) f
    _ = _ := ColoredSplitCut.sum_projected_cut μ p heat β γ r C hγ h2γr hC.le hD ub
      a t (ha.trans hat) x y

include hdw hl in
/-- `eq:kernel-splitting` for positive color on every absolute interval, before applying `I_N`. -/
theorem interval (N : ℕ) (b a t : ℝ) (hb : 0 ≤ b) (ha : b < a) (hat : a < t) (x y : X) :
    (∀ ij : HasAntidiagonal.antidiagonal N,
      Integrable (CompositionKernelSplitting.intervalBlock K N b a t hb ha hat x y ij) μ) ∧
    (∑ ij : HasAntidiagonal.antidiagonal N,
      ∫ z, CompositionKernelSplitting.intervalBlock K N b a t hb ha hat x y ij z ∂μ) =
      CompositionKernelSplitting.intervalKernel K N b t hb (ha.trans hat) x y := by
  obtain ⟨hI,h⟩ := initial μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu N
    (a-b) (t-b) (sub_pos.mpr ha) (sub_lt_sub_right hat b) x y
  exact CompositionKernelSplitting.interval_of_initial K μ N b a t hb ha hat x y hI h

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ γ p heat.measurable) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ γ p heat.measurable)))

omit [BorelSpace X] [SecondCountableTopology X] in
/-- The disjoint-window product on the original colored noise in arbitrary absolute intervals. -/
theorem coefficient_product_ae (n m : ℕ) (b a t : ℝ) (hb : 0 ≤ b) (ha : b < a) (hat : a < t)
    (x y z : X) :
    let early := CompositionKernelSplitting.intervalKernel K n b a hb ha z y
    let late := CompositionKernelSplitting.intervalKernel K m a t (hb.trans ha.le) hat x z
    let coeff := ColoredCompositionMajorant.intervalCoefficient μ p heat β r dw c C
      hc hC γ hγ h2γr hD hu D basis
    HilbertWienerTransport.integral D basis (n+m)
      (CompositionKernelSplitting.symmetrizedAppend early late) =ᵐ[P]
      (fun ω ↦ coeff a t (hb.trans ha.le) hat m x z ω * coeff b a hb ha n z y ω) := by
  have hd : Disjoint (Ioo b (b+(a-b))) (Ioo a (a+(t-a))) := by
    rw [show b+(a-b) = a by ring, show a+(t-a) = t by ring]
    exact Set.disjoint_left.mpr (fun _ hw hw' ↦ (not_lt_of_gt hw.2) hw'.1)
  have h := ShiftedWienerSupport.shifted_product_ae D basis b a hb (hb.trans ha.le) (a-b) (t-a)
    hd n m (K n (a-b) (sub_pos.mpr ha) z y) (K m (t-a) (sub_pos.mpr hat) x z)
    (FundamentalWindowSupport.colored_sections p β μ heat r C hC.le ub γ hγ h2γr hD
      n (a-b) (sub_pos.mpr ha) z y)
    (FundamentalWindowSupport.colored_sections p β μ heat r C hC.le ub γ hγ h2γr hD
      m (t-a) (sub_pos.mpr hat) x z)
  exact h.trans (ae_of_all _ (fun ω ↦ mul_comm _ _))

end BCCK.ColoredCompositionKernelSplitting

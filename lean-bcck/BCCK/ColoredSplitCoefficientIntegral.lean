module
public import BCCK.ColoredSplitBlockIntegral
public import BCCK.HilbertWienerTransport
/-! # Original colored finite Wiener coefficient integration and antidiagonals

The actual original multiple-Wiener map composed with symmetric projection is
continuous linear. Genuine spatial Bochner integrability and the proved cut
vector identity therefore identify the spatial coefficient integral. Summing
the exact degree antidiagonal recovers the actual original endpoint coefficient,
including degree zero and arbitrary signed coupling. The original sample law,
noise and factorial normalization remain those of HilbertWienerTransport.

The fixed-shared-point product interpretation is the separately proved
ColoredEndpointBlock.integral_ae together with vector_blockTest. This module
asserts no all-degree product/series interchange or full colored flow.
-/

@[expose] public section
open MeasureTheory Set Filter UniformSpace Finset
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredSplitCoefficientIntegral
open PAM.OrderedWienerTensor
private theorem sum_antidiagonal {E : Type*} [AddCommMonoid E] (N : ℕ)
    (F : ℕ × ℕ → E) (G : Fin (N+1) → E)
    (h : ∀ k : HasAntidiagonal.antidiagonal N,
      F k.val = G (Finset.Nat.antidiagonalEquivFin N k)) :
    (∑ k ∈ HasAntidiagonal.antidiagonal N, F k) = ∑ k : Fin (N+1), G k := by
  rw [← Finset.sum_finset_coe]
  calc
    _ = ∑ k : HasAntidiagonal.antidiagonal N,
        G (Finset.Nat.antidiagonalEquivFin N k) := Finset.sum_congr rfl (fun k _ ↦ h k)
    _ = _ := Equiv.sum_comp (Finset.Nat.antidiagonalEquivFin N) G
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hD : 0 < 1+2*γ-r)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
  {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (SobolevCompletion.Hilbert
    (AdmissiblePotential.transform μ (RieszKernel.measurable γ p heat.measurable))) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space
    (SobolevCompletion.Hilbert
      (AdmissiblePotential.transform μ (RieszKernel.measurable γ p heat.measurable)))))
local notation "Base" => SobolevCompletion.Hilbert
  (AdmissiblePotential.transform μ (RieszKernel.measurable γ p heat.measurable))
local notation "TN" => TemporalNoise.Space Base
local notation "U" => FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu
local notation "Block" => ColoredBlockIntegrability.block μ p heat β r dw c C hc hC
  γ hγ h2γr hD hu
local notation "Cut" => ColoredSplitCut.cut μ p heat β γ r C hγ h2γr hC.le hD U
local notation "Kern" => ColoredEndpointBlock.kernel μ p heat β γ r C hγ h2γr hC.le hD U
local notation "I" => HilbertWienerTransport.integral D basis
local notation "Proj" => HilbertSymmetrization.projection TN

include hdw hl in
/-- The actual original Wiener coefficient block is Bochner integrable in the shared point. -/
theorem integrable_coefficient (n m : ℕ) (a T : ℝ) (ha : 0 < a) (haT : a < T) (x y : X) :
    Integrable (fun z ↦ I (n+m) (Proj (n+m) (Block n m a T ha haT x y z))) μ :=
  ((I (n+m)).comp (Proj (n+m))).integrable_comp
    (ColoredBlockIntegrability.integrable_block μ p heat β r dw c C hdw hc hC
      γ hγ h2γr hD hl hu n m a T ha haT x y)

include hdw hl in
/-- Continuous linear original Wiener integration preserves the genuine spatial cut identity. -/
theorem integral_coefficient (n m : ℕ) (a T : ℝ) (ha : 0 < a) (haT : a < T) (x y : X) :
    (∫ z, I (n+m) (Proj (n+m) (Block n m a T ha haT x y z)) ∂μ) =
      I (n+m) (Proj (n+m)
        (Cut a T (ha.trans haT) x y (⟨n,by omega⟩ : Fin (n+m+1)))) := by
  let L := (I (n+m)).comp (Proj (n+m))
  have hI := ColoredBlockIntegrability.integrable_block μ p heat β r dw c C hdw hc hC
    γ hγ h2γr hD hl hu n m a T ha haT x y
  calc
    _ = L (∫ z, Block n m a T ha haT x y z ∂μ) := L.integral_comp_comm hI
    _ = _ := congrArg L (ColoredSplitBlockIntegral.integral_block μ p heat β r dw c C
      hdw hc hC γ hγ h2γr hD hl hu n m a T ha haT x y)

include hdw hl in
/-- The actual finite degree antidiagonal is exactly the original source endpoint coefficient. -/
theorem antidiagonal (N : ℕ) (a T : ℝ) (ha : 0 < a) (haT : a < T) (x y : X) :
    (∑ k ∈ HasAntidiagonal.antidiagonal N,
      ∫ z, I (k.1+k.2) (Proj (k.1+k.2) (Block k.1 k.2 a T ha haT x y z)) ∂μ) =
      I N (Kern N T (ha.trans haT) x y) := by
  have h (k : HasAntidiagonal.antidiagonal N) :
      (∫ z, I (k.val.1+k.val.2)
        (Proj (k.val.1+k.val.2) (Block k.val.1 k.val.2 a T ha haT x y z)) ∂μ) =
      I N (Proj N (Cut a T (ha.trans haT) x y (Finset.Nat.antidiagonalEquivFin N k))) := by
    obtain ⟨⟨n,m⟩,hmem⟩ := k
    have hx := HasAntidiagonal.mem_antidiagonal.mp hmem
    change n+m = N at hx
    subst N
    exact integral_coefficient μ p heat β r dw c C hdw hc hC γ hγ h2γr hD hl hu
      D basis n m a T ha haT x y
  calc
    _ = ∑ k : Fin (N+1), I N (Proj N (Cut a T (ha.trans haT) x y k)) :=
      sum_antidiagonal N _ _ h
    _ = I N (∑ k : Fin (N+1), Proj N (Cut a T (ha.trans haT) x y k)) :=
      (map_sum (I N) _ Finset.univ).symm
    _ = _ := congrArg (I N) (ColoredSplitCut.sum_projected_cut μ p heat β γ r C
      hγ h2γr hC.le hD U a T (ha.trans haT) x y)
end BCCK.ColoredSplitCoefficientIntegral

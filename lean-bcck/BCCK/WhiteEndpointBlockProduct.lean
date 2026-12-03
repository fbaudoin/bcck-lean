module
public import BCCK.WhiteEndpointBlockTensor
public import BCCK.FundamentalWindowSupport
public import BCCK.ShiftedWienerSupport

/-! # Exact original white finite-chaos product on a deterministic split -/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped ENNReal TensorProduct
noncomputable section
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteEndpointBlockProduct
open PAM.OrderedWienerTensor

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (heat : SourceHeatKernelProperties.Properties μ p)
  (β r C : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C)
  (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))
local notation "V" => WhiteNoiseSpace.Space μ
local notation "K" => FundamentalWhiteTensor.kernel μ p β heat r C hr hr1 hC hu
local notation "B" => WhiteEndpointBlockTensor.block μ p heat β r C hr hr1 hC hu
local notation "J" => TemporalExtension.shift (H := Lp ℝ 2 μ)
local notation "I" => HilbertWienerTransport.integral D basis

/-- The actual early and shifted later white endpoint terms give the exact full ordered block integral. -/
theorem product_ae (n m : ℕ) (a T : ℝ) (ha : 0 < a) (haT : a < T) (x y z : X) :
    I (n+m) (HilbertSymmetrization.projection V (n+m) (B n m a T ha haT x y z)) =ᵐ[P]
      (fun ω ↦ I n (K n a ha z y) ω *
        HilbertWienerTransport.integral (IsonormalTimeTransport.data D (J a ha.le)) basis m
          (K m (T-a) (sub_pos.mpr haT) x z) ω) := by
  obtain ⟨u,hu₀⟩ := TemporalWindowTensor.exists_symmetric (Lp ℝ 2 μ)
    (Ioo 0 a) measurableSet_Ioo n (K n a ha z y)
    (FundamentalWindowSupport.white_sections p β μ heat r C hC hu hr hr1 n a ha z y)
  obtain ⟨v,hv₀⟩ := WienerWindowShift.exists_shifted_symmetric a ha.le (T-a) m
    (K m (T-a) (sub_pos.mpr haT) x z)
    (FundamentalWindowSupport.white_sections p β μ heat r C hC hu hr hr1 m (T-a) (sub_pos.mpr haT) x z)
  have hd : Disjoint (Ioo 0 a) (Ioo a (a+(T-a))) := by
    apply Set.disjoint_left.mpr
    intro t ht ht'
    exact (not_lt_of_gt ht.2) ht'.1
  have he := WienerSupportedProduct.integral_ae D basis measurableSet_Ioo measurableSet_Ioo hd n m u v
  let statement (f : SymmetricPower V n) (g : SymmetricPower V m) : Prop :=
    I (n+m) (HilbertSymmetrization.projection V (n+m)
      (CompletedTensorAppend.append V n m f.val g.val)) =ᵐ[P]
        (fun ω ↦ I n f ω * I m g ω)
  have hs := (congrArg₂ statement hu₀ hv₀).mp he
  have hp := WhiteEndpointBlockTensor.projection_sym μ p heat β r C hr hr1 hC hu n m a T ha haT x y z
  let k := K m (T-a) (sub_pos.mpr haT) x z
  let g := HilbertTensorTransport.symmetricMap (J a ha.le) m k
  have hs' : I (n+m) (HilbertSymmetrization.projection V (n+m) (CompletedTensorAppend.append V n m
      (K n a ha z y).val g.val)) =ᵐ[P] (fun ω ↦ I n (K n a ha z y) ω * I m g ω) := hs
  have hp' : I (n+m) (HilbertSymmetrization.projection V (n+m) (CompletedTensorAppend.append V n m
      (K n a ha z y).val g.val)) = I (n+m) (HilbertSymmetrization.projection V (n+m) (B n m a T ha haT x y z)) :=
    congrArg (I (n+m)) hp
  have hi : HilbertWienerTransport.integral (IsonormalTimeTransport.data D (J a ha.le)) basis m k = I m g :=
    WienerIsometryTransport.integral D basis (J a ha.le) m k
  filter_upwards [hs'] with ω hω
  exact (congrArg (fun f : Lp ℝ 2 P ↦ f ω) hp').symm.trans
    (hω.trans (congrArg (fun f : Lp ℝ 2 P ↦ I n (K n a ha z y) ω * f ω) hi).symm)
end BCCK.WhiteEndpointBlockProduct

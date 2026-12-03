module
public import BCCK.ColoredBlockIntegrability
public import BCCK.ColoredBlockRawIntegral
public import BCCK.CovarianceTemporalIntegral
/-! # Spatial integration gives the actual original colored cut tensor

The existing actual ordered early tensor and shifted late tensor form a
Bochner-integrable curve on the original spatial measure. The original full
block test has the literal heat product as its raw value. Genuine signed and
absolute Chapman--Kolmogorov integration supplies the inputs to signed-potential
Fubini and the canonical full-completion integral criterion. Thus its spatial
integral is exactly the original strict-cut tensor, in every finite degree.
No stochastic identity or all-degree flow premise is supplied.
-/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.ColoredSplitBlockIntegral
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (μ : Measure X) [SigmaFinite μ] (p : ℝ → X → X → ℝ)
  (heat : SourceHeatKernelProperties.Properties μ p)
  (β r dw c C : ℝ) (hdw : 1 < dw) (hc : 0 < c) (hC : 0 < C)
  (γ : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hD : 0 < 1+2*γ-r)
  (hl : ∀ t > 0, ∀ x y,
    c*t^(-r)*Real.exp (-(C*(dist x y^dw/t)^(1/(dw-1)))) ≤ p t x y)
  (hu : ∀ t > 0, ∀ x y,
    p t x y ≤ C*t^(-r)*Real.exp (-(c*(dist x y^dw/t)^(1/(dw-1)))))
local notation "Base" => SobolevCompletion.Hilbert
  (AdmissiblePotential.transform μ (RieszKernel.measurable γ p heat.measurable))
local notation "hRK" => RieszKernel.measurable γ p heat.measurable
local notation "U" => FundamentalWhiteNorm.uniform_upper p r dw c C hc hC hu
local notation "Adm" => RieszProductCutoffs.admissible_cutoff μ p heat.measurable heat.nonneg
  heat.mass r C U heat.symmetric heat.chapman γ hγ h2γr
local notation "Cover" => RieszProductCutoffs.eventually_mem_cutoff μ
local notation "V" => CovarianceTemporalTests.vector μ hRK (spanningSets μ)
  (measurableSet_spanningSets μ) Adm Cover
local notation "BT" => ColoredEndpointBlock.blockTest μ p heat β γ r C hγ h2γr hC.le hD U
local notation "CT" => ColoredSplitCut.cutTest μ p heat β γ r C hγ h2γr hC.le hD U
local notation "Cut" => ColoredSplitCut.cut μ p heat β γ r C hγ h2γr hC.le hD U
local notation "Block" => ColoredBlockIntegrability.block μ p heat β r dw c C hc hC
  γ hγ h2γr hD hu
local notation "Q" => (fun n : ℕ ↦ (Fin n → ℝ) × (Fin n → X))

omit [BorelSpace X] [SecondCountableTopology X] in
/-- The actual full block-test vector is precisely the original completed tensor block. -/
theorem vector_blockTest (n m : ℕ) (a T : ℝ) (ha : 0 < a) (haT : a < T) (x y z : X) :
    V (n+m) (BT n m a T ha haT x y z) = Block n m a T ha haT x y z := by
  unfold ColoredEndpointBlock.blockTest
  rw [CovarianceTemporalAppend.vector_test, CovarianceTemporalShift.vector_test]
  rfl

include hdw hl in
/-- Genuine original spatial Bochner integration identifies the prescribed cut tensor. -/
theorem integral_block (n m : ℕ) (a T : ℝ) (ha : 0 < a) (haT : a < T) (x y : X) :
    (∫ z, Block n m a T ha haT x y z ∂μ) =
      Cut a T (ha.trans haT) x y (⟨n,by omega⟩ : Fin (n+m+1)) := by
  let f := fun z ↦ BT n m a T ha haT x y z
  let g := CT a T (ha.trans haT) x y (⟨n,by omega⟩ : Fin (n+m+1))
  have hm : Measurable (fun q : X × Q (n+m) ↦ (f q.1 : Q (n+m) → ℝ) q.2) := by
    have he : (fun q : X × Q (n+m) ↦ (f q.1 : Q (n+m) → ℝ) q.2) =
        ColoredBlockRawIntegral.raw p β n m a T x y := by
      funext q
      exact ColoredBlockRawIntegral.blockTest_apply p β μ heat γ r C hγ h2γr hC.le hD U
        n m a T ha haT x y q.1 q.2
    rw [he]
    exact ColoredBlockRawIntegral.measurable_raw p β heat.measurable n m a T x y
  have he (z : X) : V (n+m) (f z) = Block n m a T ha haT x y z :=
    vector_blockTest μ p heat β r dw c C hc hC γ hγ h2γr hD hu n m a T ha haT x y z
  have hv : Integrable (fun z ↦ V (n+m) (f z)) μ := by
    have hI := ColoredBlockIntegrability.integrable_block μ p heat β r dw c C hdw hc hC
      γ hγ h2γr hD hl hu n m a T ha haT x y
    exact hI.congr (Filter.Eventually.of_forall (fun z ↦ (he z).symm))
  have hr (t : Fin (n+m) → ℝ) (u : Fin (n+m) → X) :
      Integrable (fun z ↦ (f z : Q (n+m) → ℝ) (t,u)) μ := by
    simp only [f,ColoredBlockRawIntegral.blockTest_apply]
    exact (ColoredBlockRawIntegral.integral_raw p β μ heat.chapman
      n m a T ha haT x y (t,u)).1
  have hab (t : Fin (n+m) → ℝ) (u : Fin (n+m) → X) :
      (∫ z, |(f z : Q (n+m) → ℝ) (t,u)| ∂μ) = |(g : Q (n+m) → ℝ) (t,u)| := by
    simp only [f,g,ColoredBlockRawIntegral.blockTest_apply,ColoredSplitCut.cutTest_apply]
    exact ColoredBlockRawIntegral.integral_abs_raw p β μ heat.chapman heat.nonneg
      n m a T ha haT x y (t,u)
  have hs (t : Fin (n+m) → ℝ) (u : Fin (n+m) → X) :
      (∫ z, (f z : Q (n+m) → ℝ) (t,u) ∂μ) = (g : Q (n+m) → ℝ) (t,u) := by
    simp only [f,g,ColoredBlockRawIntegral.blockTest_apply,ColoredSplitCut.cutTest_apply]
    exact (ColoredBlockRawIntegral.integral_raw p β μ heat.chapman
      n m a T ha haT x y (t,u)).2
  have hi := CovarianceTemporalIntegral.integral_vector μ μ hRK (spanningSets μ)
    (measurableSet_spanningSets μ) Adm Cover (n+m) f g hm hv hr hab hs
  calc
    _ = ∫ z, V (n+m) (f z) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall (fun z ↦ (he z).symm))
    _ = V (n+m) g := hi
    _ = _ := rfl
end BCCK.ColoredSplitBlockIntegral

module
public import BCCK.WhiteHeatChronologicalRows
public import BCCK.ChronologicalDivergenceSeries
public import BCCK.WhiteSourceChaosSum
/-! # A genuine original predictable sum of all white heat-chaos creation rows

Actual source factorial energy and the original ordered-kernel norm identity
prove square summability of the original chronological kernels. Their genuine
predictable lifts therefore have a true sum on the original noise and law.
Its SAME original Itô integral is the original white chaos sum minus its literal
initial heat mean. Identifying this predictable sum with the physical heat
convolution of the constructed random field remains a separate obligation.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace BCCK.WhiteHeatCreationSum

/-- A genuine convergent isometric image series identifies the integral of the true input sum. -/
theorem isometry_sum_eq {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L : A →ₗᵢ[ℝ] B) (f : ℕ → A) (hf : Summable f) (g : ℕ → B) (b : B)
    (hg : HasSum g b) (he : ∀ n, L (f n) = g n) : L (∑' n, f n) = b := by
  have hs := L.toContinuousLinearMap.hasSum hf.hasSum
  simp only [LinearIsometry.coe_toContinuousLinearMap] at hs
  exact (hs.congr_fun (fun n ↦ (he n).symm)).unique hg

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧ (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x, p t x x ≤ C * t ^ (-r))
  (hr : r < 1) (hC : 0 ≤ C) (β : ℝ)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))

local notation "K" => WhiteSourceChaosSum.kernels μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb
local notation "I" => HilbertWienerTransport.integral D basis

local notation "V" => WhiteSourceChaosSum.value μ p hp hn hmass hsym hCK r C hu hr hC
  β u₀ h₀ hb D basis
local notation "OK" => WhiteHeatChronologicalRows.orderedKernel μ p hp hn hmass hsym hCK
  r C hu hr hC β u₀ h₀ hb D basis
local notation "v₀" => HeatInitialProfile.value μ p u₀
local instance predictable_fact : Fact (D.filtration.predictable ≤
    (inferInstance : MeasurableSpace (ℝ≥0 × Ω))) :=
  ⟨PAM.PredictableHilbertLp.predictable_le D.filtration⟩

/-- The actual source chronological heat kernels have genuinely summable squared norms. -/
theorem summable_kernel_energy (t : ℝ) (ht : 0 < t) (x : X) :
    Summable (fun n ↦ ‖OK n t ht x‖ ^ 2) := by
  have he := (HilbertWienerTransport.hasSum_energy D basis (K t ht x) _
    (WhiteSourceChaosSum.hasSum_value μ p hp hn hmass hsym hCK r C hu hr hC
      β u₀ h₀ hb D basis t ht x)).summable
  have hs := (summable_nat_add_iff 1).mpr he
  convert hs using 1
  funext n
  change ‖(OK n t ht x).val‖ ^ 2 = _
  rw [WhiteHeatChronologicalRows.orderedKernel_val]
  exact (WhiteSourceChaosEnergy.factorial_norm_kernel_sq μ p hp hn hmass hsym hCK
    r C hu hr hC β u₀ h₀ hb n t ht x).symm

/-- Every positive terminal parameter has a genuine original predictable heat-row sum. -/
theorem summable_lift (t : ℝ) (ht : 0 < t) (x : X) :
    Summable (fun n ↦ GivenChronologicalCreation.lift D basis n (OK n t ht x)) :=
  ChronologicalDivergenceSeries.summable_lift D basis (fun n ↦ OK n t ht x)
    (summable_kernel_energy μ p hp hn hmass hsym hCK r C hu hr hC
      β u₀ h₀ hb D basis t ht x)

/-- The true sum of the SAME original predictable source heat-chaos lifts. -/
abbrev value (t : ℝ) (ht : 0 < t) (x : X) :=
  ∑' n, GivenChronologicalCreation.lift D basis n (OK n t ht x)


/-- The actual original predictable creation series genuinely converges to its true sum. -/
abbrev hasSum_value (t : ℝ) (ht : 0 < t) (x : X) :=
  (summable_lift μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis t ht x).hasSum

/-- The SAME original Itô integral of the true lift sum is the original chaos sum minus its mean. -/
abbrev integral_value (t : ℝ) (ht : 0 < t) (x : X) :=
  isometry_sum_eq (GivenChronologicalCreation.integral D basis)
    (fun n ↦ GivenChronologicalCreation.lift D basis n (OK n t ht x))
    (summable_lift μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb D basis t ht x)
    (fun n ↦ I (n + 1) (WhiteHeatKernelSource.kernelTensor μ p hp hn hmass hsym hCK
      r C hu hr hC β u₀ h₀ hb n t ht x))
    (V t ht x - PAM.OrderedWienerFull.constant D.indexedNoise (v₀ t x))
    (by
      have hv := (hasSum_nat_add_iff' 1).mpr
        (WhiteSourceChaosSum.hasSum_value μ p hp hn hmass hsym hCK r C hu hr hC
          β u₀ h₀ hb D basis t ht x)
      simpa only [Finset.sum_range_one, WhiteSourceChaosSum.kernels,
        HilbertWienerTransport.integral_zero] using hv)
    (fun n ↦ WhiteHeatChronologicalRows.integral_lift_kernel μ p hp hn hmass hsym hCK
      r C hu hr hC β u₀ h₀ hb D basis n t ht x)

end BCCK.WhiteHeatCreationSum

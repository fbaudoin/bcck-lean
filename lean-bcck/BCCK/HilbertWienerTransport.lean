module

public import BCCK.HilbertTensorTransport
public import BCCK.GivenHilbertWienerFirst
public import PAM.WienerChaosCompleteness

/-! # Actual symmetric Wiener integrals on the original time Hilbert space

The genuine onto temporal correspondence and actual tensor equivalence reindex
PAM's constructed Wiener integrals on the same original probability space.
Noise-generated measurability is explicit; unrelated randomness is not included.
-/

@[expose] public section
open MeasureTheory UniformSpace
open scoped Topology NNReal
noncomputable section
namespace BCCK.HilbertWienerTransport
open PAM.OrderedWienerTensor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "G" => HilbertNoisePresentation.unitMass (H := H)
local notation "N" => D.indexedNoise
local notation "T" => TemporalNoise.Space H
local notation "TE" => GivenHilbertWienerFirst.temporalEquivalence D basis

/-- Full original symmetric deterministic kernels, with their original tensor norm. -/
abbrev Kernel (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (n : ℕ) :=
  SymmetricPower (TemporalNoise.Space H) n

/-- The genuine onto correspondence of each complete symmetric tensor power. -/
def kernelEquivalence (n : ℕ) : Kernel H n ≃ₗᵢ[ℝ]
    SymmetricPower (PAM.OrderedWienerFirst.Domain G N) n :=
  HilbertTensorTransport.symmetricEquivalence (TE).symm n

/-- The actual all-order symmetric integral on original Ω/P, not an assumed target map. -/
def integral (n : ℕ) : Kernel H n →L[ℝ] Lp ℝ 2 P :=
  (PAM.OrderedWienerFull.integral G N n).comp
    (kernelEquivalence D basis n).toLinearIsometry.toContinuousLinearMap

/-- Exact original factorial energy, at every order including zero. -/
theorem norm_integral_sq (n : ℕ) (f : Kernel H n) :
    ‖integral D basis n f‖ ^ 2 = (n.factorial : ℝ) * ‖f‖ ^ 2 := by
  change ‖PAM.OrderedWienerFull.integral G N n (kernelEquivalence D basis n f)‖ ^ 2 = _
  rw [PAM.OrderedWienerFull.norm_integral_sq, (kernelEquivalence D basis n).norm_map]

/-- Exact original factorial covariance, with no normalization change. -/
theorem inner_integral (n : ℕ) (f g : Kernel H n) :
    inner ℝ (integral D basis n f) (integral D basis n g) =
      (n.factorial : ℝ) * inner ℝ f g :=
  PAM.OrderedWienerMultiple.inner_of_norm_sq (integral D basis n) (n.factorial : ℝ)
    (norm_integral_sq D basis n) f g

/-- Different actual orders are orthogonal on the original probability space. -/
theorem inner_integral_of_ne (m n : ℕ) (hmn : m ≠ n) (f : Kernel H m) (g : Kernel H n) :
    inner ℝ (integral D basis m f) (integral D basis n g) = 0 :=
  PAM.OrderedWienerFull.inner_integral_of_ne G N m n hmn
    (kernelEquivalence D basis m f) (kernelEquivalence D basis n g)

/-- Every positive-order actual integral is centered. -/
theorem integral_mean_zero (n : ℕ) (hn : 0 < n) (f : Kernel H n) :
    (∫ ω, integral D basis n f ω ∂P) = 0 :=
  PAM.OrderedWienerFull.integral_mean_zero G N n hn (kernelEquivalence D basis n f)

/-- All integral classes use only the actual original interval-noise information. -/
theorem aestronglyMeasurable_integral (n : ℕ) (f : Kernel H n) :
    AEStronglyMeasurable[PAM.WienerChaosCompleteness.noiseSigma N] (integral D basis n f) P := by
  apply (mem_lpMeas_iff_aestronglyMeasurable (𝕜 := ℝ)).mp
  rw [← PAM.WienerChaosCompleteness.chaosSpace_eq_lpMeas G N]
  exact PAM.WienerDamping.integral_mem_chaosSpace G N n (kernelEquivalence D basis n f)

/-- Every actual convergent original expansion has the full factorial energy series. -/
theorem hasSum_energy (f : (n : ℕ) → Kernel H n) (F : Lp ℝ 2 P)
    (hs : HasSum (fun n ↦ integral D basis n (f n)) F) :
    HasSum (fun n ↦ (n.factorial : ℝ) * ‖f n‖ ^ 2) (‖F‖ ^ 2) := by
  have h := PAM.WienerChaosCompleteness.hasSum_energy G N
    (fun n ↦ kernelEquivalence D basis n (f n)) F hs
  simpa only [LinearIsometryEquiv.norm_map] using h

/-- The exact source energy sum for every genuinely convergent original expansion. -/
theorem parseval (f : (n : ℕ) → Kernel H n) (F : Lp ℝ 2 P)
    (hs : HasSum (fun n ↦ integral D basis n (f n)) F) :
    (∑' n, (n.factorial : ℝ) * ‖f n‖ ^ 2) = ‖F‖ ^ 2 := by
  have h := PAM.WienerChaosCompleteness.parseval G N
    (fun n ↦ kernelEquivalence D basis n (f n)) F hs
  simpa only [LinearIsometryEquiv.norm_map] using h

/-- Every original coordinate-noise-measurable L² class has a unique actual symmetric expansion. -/
theorem existsUnique_expansion (F : Lp ℝ 2 P)
    (hF : AEStronglyMeasurable[PAM.WienerChaosCompleteness.noiseSigma N] F P) :
    ∃! f : (n : ℕ) → Kernel H n, HasSum (fun n ↦ integral D basis n (f n)) F := by
  obtain ⟨g, hg, huniq⟩ := PAM.WienerChaosCompleteness.existsUnique_expansion G N F hF
  let f : (n : ℕ) → Kernel H n := fun n ↦ (kernelEquivalence D basis n).symm (g n)
  refine ⟨f, ?_, ?_⟩
  · simpa only [integral, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      f, LinearIsometryEquiv.apply_symm_apply] using hg
  · intro f' hf'
    have he := huniq (fun n ↦ kernelEquivalence D basis n (f' n)) hf'
    funext n
    apply (kernelEquivalence D basis n).injective
    exact (congrFun he n).trans ((kernelEquivalence D basis n).apply_symm_apply (g n)).symm

/-- The original scalar zeroth kernels retain literal scalar multiplication. -/
theorem scalarKernel_smul {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] (c : ℝ) :
    PAM.OrderedWienerFull.scalarKernel K c = c • PAM.OrderedWienerFull.scalarKernel K 1 := by
  apply Subtype.ext
  change Completion.toComplₗᵢ (𝕜 := ℝ) (E := Power K 0) (ULift.up c) =
    c • Completion.toComplₗᵢ (𝕜 := ℝ) (E := Power K 0) (ULift.up (1 : ℝ))
  have he : (ULift.up c : Power K 0) = c • (ULift.up (1 : ℝ) : Power K 0) := by
    apply ULift.ext
    change c = c * 1
    rw [mul_one]
  exact (congrArg (Completion.toComplₗᵢ (𝕜 := ℝ) (E := Power K 0)) he).trans
    ((Completion.toComplₗᵢ (𝕜 := ℝ) (E := Power K 0)).map_smul c (ULift.up (1 : ℝ)))

omit [P.IsComplete] in
/-- The scalar unit kernel is retained by the actual onto tensor transport. -/
theorem kernelEquivalence_scalar_one :
    kernelEquivalence D basis 0 (PAM.OrderedWienerFull.scalarKernel T 1) =
      PAM.OrderedWienerFull.scalarKernel (PAM.OrderedWienerFirst.Domain G N) 1 := by
  have h := HilbertTensorTransport.symmetricEquivalence_sym (TE).symm
    (fun _ : Fin 0 ↦ (0 : T))
  change kernelEquivalence D basis 0 (PAM.WienerDiagonalTensor.diagonal T 0 0) =
    PAM.WienerDiagonalTensor.diagonal (PAM.OrderedWienerFirst.Domain G N) 0 ((TE).symm 0) at h
  simpa only [PAM.WienerDiagonalTensor.diagonal_zero] using h

omit [P.IsComplete] in
/-- Every original scalar zeroth kernel is retained, without an empty-index convention. -/
theorem kernelEquivalence_scalar (c : ℝ) :
    kernelEquivalence D basis 0 (PAM.OrderedWienerFull.scalarKernel T c) =
      PAM.OrderedWienerFull.scalarKernel (PAM.OrderedWienerFirst.Domain G N) c := by
  rw [scalarKernel_smul, map_smul, kernelEquivalence_scalar_one]
  exact (scalarKernel_smul c).symm

/-- The actual zeroth integral is exactly the original scalar constant L² class. -/
theorem integral_zero (c : ℝ) :
    integral D basis 0 (PAM.OrderedWienerFull.scalarKernel T c) =
      PAM.OrderedWienerFull.constant N c := by
  change PAM.OrderedWienerFull.integral G N 0
    (kernelEquivalence D basis 0 (PAM.OrderedWienerFull.scalarKernel T c)) = _
  rw [kernelEquivalence_scalar, PAM.OrderedWienerFull.integral_scalarKernel]

/-- The zeroth integral has the literal original scalar representative a.e. -/
theorem integral_zero_ae (c : ℝ) :
    integral D basis 0 (PAM.OrderedWienerFull.scalarKernel T c) =ᵐ[P] (fun _ ↦ c) := by
  rw [integral_zero]
  exact PAM.OrderedWienerFull.constant_ae_eq N c

omit [P.IsComplete] in
/-- The full one-slot kernel keeps the exact original temporal vector. -/
theorem kernelEquivalence_firstTensor (f : T) :
    kernelEquivalence D basis 1 (PAM.OrderedWienerCompatibility.firstTensor T f) =
      PAM.OrderedWienerCompatibility.firstTensor (PAM.OrderedWienerFirst.Domain G N)
        ((TE).symm f) := by
  simp only [PAM.OrderedWienerCompatibility.firstTensor_apply]
  exact HilbertTensorTransport.symmetricEquivalence_sym (TE).symm (fun _ : Fin 1 ↦ f)

/-- The actual first integral agrees with the given original isonormal map on every test. -/
theorem integral_firstTensor (f : T) :
    integral D basis 1 (PAM.OrderedWienerCompatibility.firstTensor T f) = D.isometry f := by
  change PAM.OrderedWienerFull.integral G N 1
    (kernelEquivalence D basis 1 (PAM.OrderedWienerCompatibility.firstTensor T f)) = _
  rw [kernelEquivalence_firstTensor, PAM.OrderedWienerCompatibility.integral_firstTensor,
    GivenHilbertWienerFirst.integral_symm_eq]

/-- The first integral retains the literal given raw W observable on original Ω/P. -/
theorem integral_firstTensor_ae (f : T) :
    integral D basis 1 (PAM.OrderedWienerCompatibility.firstTensor T f) =ᵐ[P] D.W f := by
  rw [integral_firstTensor]
  exact D.noise_ae f

end BCCK.HilbertWienerTransport

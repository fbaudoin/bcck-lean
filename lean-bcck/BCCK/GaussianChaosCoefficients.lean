module
public import BCCK.FiniteWienerClosability

/-! # Genuine bounded original chaos coefficient extraction

The inverse coefficient maps on actual finite original Gaussian polynomials
are bounded by proved factorial energy. Dense extension constructs actual
continuous coefficient maps on original all-W L², without a chosen ambient
unitary model or an assumed coefficient-continuity conclusion.
-/

@[expose] public section
open MeasureTheory
open scoped DirectSum Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.GaussianChaosCoefficients
open FiniteWienerPolynomials
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

local instance noiseSigma_fact : Fact (GivenNoiseSigma.sourceSigma D ≤ ‹MeasurableSpace Ω›) :=
  ⟨GivenNoiseSigma.sourceSigma_le D⟩

local instance core_uniform : IsUniformAddGroup (LinearMap.range (integral D basis)) :=
  .comap (LinearMap.range (integral D basis)).subtype.toAddMonoidHom

/-- Actual nth coefficient on the proved injective original finite-polynomial range. -/
def core (n : ℕ) : LinearMap.range (integral D basis) →ₗ[ℝ] HilbertWienerTransport.Kernel H n :=
  (DirectSum.component ℝ ℕ (fun j ↦ ↥(HilbertWienerTransport.Kernel H j)) n).comp
    (LinearEquiv.ofInjective (integral D basis) (integral_injective D basis)).symm.toLinearMap

/-- Inverse extraction recovers every literal finite original coefficient. -/
theorem core_integral (n : ℕ) (a : Coefficients H) :
    core D basis n ⟨integral D basis a, ⟨a, rfl⟩⟩ = a n := by
  change ((LinearEquiv.ofInjective (integral D basis) (integral_injective D basis)).symm
    ((LinearEquiv.ofInjective (integral D basis) (integral_injective D basis)) a)) n = _
  rw [LinearEquiv.symm_apply_apply]

/-- The actual coefficient extraction is bounded in the ORIGINAL random-variable norm. -/
theorem norm_core_le (n : ℕ) (F : LinearMap.range (integral D basis)) :
    ‖core D basis n F‖ ≤ ‖F‖ := by
  obtain ⟨a, ha⟩ := F.property
  have he : F = ⟨integral D basis a, ⟨a, rfl⟩⟩ := Subtype.ext ha.symm
  rw [he, core_integral]
  exact FiniteWienerClosability.norm_coefficient_le D basis a n

/-- The bounded map on the genuine finite original core. -/
def coreL (n : ℕ) : LinearMap.range (integral D basis) →L[ℝ] HilbertWienerTransport.Kernel H n := by
  exact LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := LinearMap.range (integral D basis)) (F := HilbertWienerTransport.Kernel H n)
    (core D basis n) (1 : ℝ)
    (fun F ↦ by simpa only [one_mul] using norm_core_le D basis n F)

/-- Actual original chaos coefficient CLM, constructed by proved dense-core extension. -/
def coefficient (n : ℕ) : NoiseL2 D →L[ℝ] HilbertWienerTransport.Kernel H n := by
  exact ContinuousLinearMap.extend (E := LinearMap.range (integral D basis))
    (F := HilbertWienerTransport.Kernel H n) (Eₗ := NoiseL2 D)
    (coreL D basis n) (LinearMap.range (integral D basis)).subtypeL

/-- Dense extension retains every original finite coefficient exactly. -/
theorem coefficient_integral (n : ℕ) (a : Coefficients H) :
    coefficient D basis n (integral D basis a) = a n := by
  have he := (coreL D basis n).extend_eq (e := (LinearMap.range (integral D basis)).subtypeL)
    (dense_range_integral D basis).denseRange_val
    (show IsUniformInducing (LinearMap.range (integral D basis)).subtypeL from
      isUniformEmbedding_subtype_val.isUniformInducing)
    (⟨integral D basis a, ⟨a, rfl⟩⟩ : LinearMap.range (integral D basis))
  exact he.trans (core_integral D basis n a)

/-- The actual extended map remains contractive without assuming coefficient continuity. -/
theorem norm_coefficient_le (n : ℕ) (F : NoiseL2 D) :
    ‖coefficient D basis n F‖ ≤ ‖F‖ := by
  refine (dense_range_integral D basis).denseRange_val.induction_on
    (p := fun v : NoiseL2 D ↦ ‖coefficient D basis n v‖ ≤ ‖v‖) F ?_ ?_
  · exact isClosed_le (coefficient D basis n).continuous.norm continuous_norm
  · intro x
    obtain ⟨a, ha⟩ := x.property
    rw [← ha, coefficient_integral]
    exact FiniteWienerClosability.norm_coefficient_le D basis a n

/-- Each original homogeneous integral has precisely its own kernel coefficient. -/
theorem coefficient_grade (n m : ℕ) (f : HilbertWienerTransport.Kernel H m) :
    coefficient D basis n (gradeIntegral D basis m f) =
      (DirectSum.lof ℝ ℕ (fun j ↦ ↥(HilbertWienerTransport.Kernel H j)) m f) n := by
  rw [← integral_lof, coefficient_integral]

/-- Actual nth extraction on the original source HasSum recovers its original unique kernel. -/
theorem coefficient_of_hasSum (F : NoiseL2 D)
    (f : (n : ℕ) → HilbertWienerTransport.Kernel H n)
    (hf : HasSum (fun n ↦ HilbertWienerTransport.integral D basis n (f n)) F.val) (n : ℕ) :
    coefficient D basis n F = f n := by
  classical
  have hs : HasSum (fun m ↦ gradeIntegral D basis m (f m)) F := by
    exact (Topology.IsInducing.hasSum_iff (g := (NoiseL2 D).subtypeL.toAddMonoidHom)
      (show Topology.IsInducing ((NoiseL2 D).subtypeL.toAddMonoidHom : NoiseL2 D → Lp ℝ 2 P)
        from Topology.IsEmbedding.subtypeVal.isInducing)
      (fun m ↦ gradeIntegral D basis m (f m)) F).mp hf
  have hc := (coefficient D basis n).hasSum hs
  have he : (∑' m, coefficient D basis n (gradeIntegral D basis m (f m))) =
      coefficient D basis n (gradeIntegral D basis n (f n)) := by
    apply tsum_eq_single n
    intro m hmn
    rw [coefficient_grade]
    simp only [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hmn)]
  have hsame : coefficient D basis n (gradeIntegral D basis n (f n)) = f n := by
    rw [coefficient_grade]
    exact DirectSum.of_eq_same _ _
  exact hc.tsum_eq.symm.trans (he.trans hsame)

/-- The constructed coefficient maps give the actual original source Wiener expansion of every F. -/
theorem hasSum_coefficients (F : NoiseL2 D) :
    HasSum (fun n ↦ HilbertWienerTransport.integral D basis n (coefficient D basis n F)) F.val := by
  obtain ⟨f, hf, _⟩ := SourceWienerExpansion.existsUnique_expansion D basis F.val
    (mem_lpMeas_iff_aestronglyMeasurable.mp F.property)
  simpa only [coefficient_of_hasSum D basis F f hf] using hf

end BCCK.GaussianChaosCoefficients

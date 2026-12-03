module
public import BCCK.WienerDivergenceSeries
public import BCCK.GaussianGradientDomain

/-! # Exact divergence domain for genuinely represented original Gaussian fields

Every coefficient sequence with finite original row-L² energy constructs its
actual original random field. Finite original gradient tests identify the
positive chaos coefficients of any actual divergence, proving necessity as
well as sufficiency of the literal symmetrized creation energy.
-/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped DirectSum Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace BCCK.WienerDivergenceDomain
open PAM.OrderedWienerTensor FiniteWienerPolynomials WienerDivergenceRows
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "T" => TemporalNoise.Space H
local notation "C" => GaussianChaosCoefficients.coefficient D basis
local instance noiseSigma_fact : Fact (GivenNoiseSigma.sourceSigma D ≤ ‹MeasurableSpace Ω›) :=
  ⟨GivenNoiseSigma.sourceSigma_le D⟩

/-- Genuine original scalar coefficient pairing, derived from the actual original HasSum expansion. -/
theorem inner_noise_grade (Z : NoiseL2 D) (n : ℕ) (g : HilbertWienerTransport.Kernel H n) :
    inner ℝ Z (gradeIntegral D basis n g) = (n.factorial : ℝ) * inner ℝ (C n Z) g := by
  have hs := (innerSL ℝ (gradeIntegral D basis n g)).hasSum
    (GaussianGradientDomain.hasSum_noise D basis Z)
  have he := hs.tsum_eq
  change (∑' j, inner ℝ (gradeIntegral D basis n g) (gradeIntegral D basis j (C j Z))) =
    inner ℝ (gradeIntegral D basis n g) Z at he
  have ht : (∑' j, inner ℝ (gradeIntegral D basis n g)
      (gradeIntegral D basis j (C j Z))) =
      inner ℝ (gradeIntegral D basis n g) (gradeIntegral D basis n (C n Z)) := by
    apply tsum_eq_single n
    intro j hj
    exact HilbertWienerTransport.inner_integral_of_ne D basis n j (Ne.symm hj) g (C j Z)
  rw [ht] at he
  calc
    _ = inner ℝ (gradeIntegral D basis n g) Z := real_inner_comm _ _
    _ = inner ℝ (gradeIntegral D basis n g) (gradeIntegral D basis n (C n Z)) := he.symm
    _ = (n.factorial : ℝ) * inner ℝ g (C n Z) :=
      HilbertWienerTransport.inner_integral D basis n g (C n Z)
    _ = _ := congrArg (fun a : ℝ ↦ (n.factorial : ℝ) * a) (real_inner_comm _ _)

/-- The actual sum of original vector fields pairs against a finite gradient in its ONE true grade. -/
theorem inner_field_sum_grade (c : (n : ℕ) → Rows (H := H) n)
    (hc : Summable (fun n ↦ (n.factorial : ℝ) * ‖c n‖ ^ 2))
    (n : ℕ) (g : HilbertWienerTransport.Kernel H (n + 1)) :
    inner ℝ (∑' m, field D basis m (c m)) (gradeGradient D basis (n + 1) g) =
      inner ℝ (field D basis n (c n)) (gradeGradient D basis (n + 1) g) := by
  have hs := (innerSLFlip ℝ (gradeGradient D basis (n + 1) g)).map_tsum
    (WienerDivergenceSeries.summable_field D basis c hc)
  change inner ℝ (∑' m, field D basis m (c m)) (gradeGradient D basis (n + 1) g) =
    ∑' m, inner ℝ (field D basis m (c m)) (gradeGradient D basis (n + 1) g) at hs
  rw [hs]
  apply tsum_eq_single n
  intro m hmn
  rw [WienerDivergenceRowEnergy.field_eq_firstSlot]
  change inner ℝ (WienerChaosGradient.firstSlot D basis m (tensor (H := H) m (c m)))
    ((n + 1 : ℝ) • WienerChaosGradient.firstSlot D basis n g) = 0
  rw [real_inner_smul_right, WienerChaosGradient.inner_firstSlot_of_ne D basis m n hmn,
    mul_zero]

/-- Actual adjoint membership forces the precise original positive scalar creation coefficient. -/
theorem coefficient_divergence (c : (n : ℕ) → Rows (H := H) n)
    (hc : Summable (fun n ↦ (n.factorial : ℝ) * ‖c n‖ ^ 2))
    (hu : (∑' m, field D basis m (c m)) ∈ (GaussianDivergence.divergence D basis).domain) (n : ℕ) :
    C (n + 1) (GaussianDivergence.divergence D basis ⟨∑' m, field D basis m (c m), hu⟩) =
      HilbertSymmetrization.projection T (n + 1) (tensor (H := H) n (c n)) := by
  let Z := GaussianDivergence.divergence D basis ⟨∑' m, field D basis m (c m), hu⟩
  let q := HilbertSymmetrization.projection T (n + 1) (tensor (H := H) n (c n))
  have hpair (g : HilbertWienerTransport.Kernel H (n + 1)) :
      ((n + 1).factorial : ℝ) * inner ℝ (C (n + 1) Z) g =
        ((n + 1).factorial : ℝ) * inner ℝ q g := by
    have hz := GaussianDivergence.finite_duality D basis
      ⟨∑' m, field D basis m (c m), hu⟩
      (DirectSum.lof ℝ ℕ (fun j ↦ ↥(HilbertWienerTransport.Kernel H j)) (n + 1) g)
    rw [integral_lof, gradient, DirectSum.toModule_lof] at hz
    change inner ℝ Z (gradeIntegral D basis (n + 1) g) =
      inner ℝ (∑' m, field D basis m (c m)) (gradeGradient D basis (n + 1) g) at hz
    rw [inner_field_sum_grade D basis c hc n g] at hz
    obtain ⟨hr, he⟩ := WienerDivergenceRows.divergence_field D basis n (c n)
    have hrow := GaussianDivergence.finite_duality D basis ⟨field D basis n (c n), hr⟩
      (DirectSum.lof ℝ ℕ (fun j ↦ ↥(HilbertWienerTransport.Kernel H j)) (n + 1) g)
    rw [he, integral_lof, gradient, DirectSum.toModule_lof] at hrow
    change inner ℝ (output D basis n (c n)) (gradeIntegral D basis (n + 1) g) =
      inner ℝ (field D basis n (c n)) (gradeGradient D basis (n + 1) g) at hrow
    calc
      _ = inner ℝ Z (gradeIntegral D basis (n + 1) g) := (inner_noise_grade D basis Z _ g).symm
      _ = inner ℝ (output D basis n (c n)) (gradeIntegral D basis (n + 1) g) := hz.trans hrow.symm
      _ = _ := HilbertWienerTransport.inner_integral D basis (n + 1) q g
  apply sub_eq_zero.mp
  apply (@inner_self_eq_zero ℝ _ _ _ _).mp
  rw [inner_sub_left]
  apply sub_eq_zero.mpr
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1)))
    (hpair (C (n + 1) Z - q))

/-- Necessity of literal full-symmetric factorial energy follows from ACTUAL divergence membership. -/
theorem summable_creation_of_mem (c : (n : ℕ) → Rows (H := H) n)
    (hc : Summable (fun n ↦ (n.factorial : ℝ) * ‖c n‖ ^ 2))
    (hu : (∑' m, field D basis m (c m)) ∈ (GaussianDivergence.divergence D basis).domain) :
    Summable (fun n ↦ ((n + 1).factorial : ℝ) *
      ‖HilbertSymmetrization.projection T (n + 1) (tensor (H := H) n (c n))‖ ^ 2) := by
  let Z := GaussianDivergence.divergence D basis ⟨∑' m, field D basis m (c m), hu⟩
  have hs := HilbertWienerTransport.hasSum_energy D basis (fun n ↦ C n Z) Z.val
    (GaussianChaosCoefficients.hasSum_coefficients D basis Z)
  have hpos := hs.summable.comp_injective (i := fun n : ℕ ↦ n + 1)
    (fun _ _ h ↦ Nat.add_right_cancel h)
  change Summable (fun n ↦ ((n + 1).factorial : ℝ) * ‖C (n + 1) Z‖ ^ 2) at hpos
  simpa only [Z, coefficient_divergence D basis c hc hu] using hpos

/-- EXACT divergence criterion for every genuine original square-integrable homogeneous-row expansion. -/
theorem mem_domain_iff (c : (n : ℕ) → Rows (H := H) n)
    (hc : Summable (fun n ↦ (n.factorial : ℝ) * ‖c n‖ ^ 2)) :
    (∑' n, field D basis n (c n)) ∈ (GaussianDivergence.divergence D basis).domain ↔
      Summable (fun n ↦ ((n + 1).factorial : ℝ) *
        ‖HilbertSymmetrization.projection T (n + 1) (tensor (H := H) n (c n))‖ ^ 2) := by
  constructor
  · exact summable_creation_of_mem D basis c hc
  · intro ho
    exact (WienerDivergenceSeries.divergence_sum D basis c hc ho).choose

end BCCK.WienerDivergenceDomain

module
public import BCCK.WickCylinderGradient

/-! # Actual original Wick diagonal totality

Original exponential-cylinder totality and the genuine convergent Wick series
prove totality of normalized one-direction Wick polynomials. No ambient-noise
completeness or deterministic polarization premise is supplied.
-/

@[expose] public section
open MeasureTheory
open scoped Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.WickDiagonalDensity
open FiniteWienerPolynomials
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "T" => TemporalNoise.Space H
local notation "G" => (HilbertNoisePresentation.unitMass : PAM.LocallyFiniteGraph.WeightedGraph H)
local notation "N" => D.indexedNoise
local notation "K" => PAM.OrderedWienerFirst.Domain G N
local notation "E" => GivenHilbertWienerFirst.temporalEquivalence D basis

/-- Orthogonality to every actual normalized original Wick polynomial forces zero
in the original all-W L² space, including degenerate/zero Hilbert spaces. -/
theorem eq_zero_of_inner_values (F : NoiseL2 D)
    (hz : ∀ (n : ℕ) (h : T), inner ℝ F (WickCylinderGradient.value D basis n h) = 0) : F = 0 := by
  let : IsProbabilityMeasure P := (N).gaussian.isProbabilityMeasure
  have hterm (h : K) (n : ℕ) :
      inner ℝ F.val (PAM.WienerExponentialSeries.term G N h n) = 0 := by
    have he := hz n ((E) h)
    change inner ℝ F.val (WickCylinderGradient.value D basis n ((E) h)).val = 0 at he
    rw [WickCylinderGradient.value_eq_term, (E).symm_apply_apply] at he
    exact he
  have hwick (h : K) : inner ℝ F.val (PAM.WienerExponentialPairing.value G N h) = 0 := by
    have hs := (PAM.WienerExponentialSeries.hasSum_term G N h).map
      (innerSL ℝ F.val) (innerSL ℝ F.val).continuous
    change HasSum (fun n ↦ inner ℝ F.val (PAM.WienerExponentialSeries.term G N h n))
      (inner ℝ F.val (PAM.WienerExponentialPairing.value G N h)) at hs
    have hs0 : HasSum (fun _ : ℕ ↦ (0 : ℝ))
        (inner ℝ F.val (PAM.WienerExponentialPairing.value G N h)) := by
      simpa only [hterm] using hs
    exact hs0.unique hasSum_zero
  have hm : F.val ∈ lpMeas ℝ ℝ (PAM.WienerChaosCompleteness.noiseSigma N) 2 P := by
    rw [← GivenNoiseSigma.noiseLpMeas_eq D basis]
    exact F.property
  have hf := mem_lpMeas_iff_aestronglyMeasurable.mp hm
  apply Subtype.ext
  apply PAM.ExponentialCylinderTotality.eq_zero_of_inner_exponential_eq_zero
    (PAM.WienerChaosCompleteness.coordinates N)
    (fun q ↦ (N).measurable q.1 q.2) (PAM.WienerChaosCompleteness.memLp_exponential_form G N)
    F.val hf
  intro S a
  obtain ⟨h, hh⟩ := PAM.WienerChaosCompleteness.exists_exponential_wick G N S a
  have he : PAM.ExponentialCylinderTotality.exponential
      (PAM.WienerChaosCompleteness.coordinates N)
      (PAM.WienerChaosCompleteness.memLp_exponential_form G N) S a =
      Real.exp (‖h‖ ^ 2 / 2) • PAM.WienerExponentialPairing.value G N h := by
    apply Lp.ext
    filter_upwards [PAM.ExponentialCylinderTotality.exponential_ae_eq
      (PAM.WienerChaosCompleteness.coordinates N)
      (PAM.WienerChaosCompleteness.memLp_exponential_form G N) S a, hh,
      Lp.coeFn_smul (Real.exp (‖h‖ ^ 2 / 2)) (PAM.WienerExponentialPairing.value G N h),
      PAM.WienerExponentialPairing.value_ae G N h] with ω he hw hs hv
    rw [he, hw, hs]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hv]
  rw [he, inner_smul_right, hwick, mul_zero]

include D basis in
/-- Every genuine completed symmetric kernel is determined by its pairings
with literal one-direction diagonal tensors; no polarization identity is assumed. -/
theorem kernel_eq_zero_of_inner_diagonal (n : ℕ) (f : HilbertWienerTransport.Kernel H n)
    (hf : ∀ h : T, inner ℝ f (PAM.WienerDiagonalTensor.diagonal T n h) = 0) : f = 0 := by
  have hz : gradeIntegral D basis n f = 0 := by
    apply eq_zero_of_inner_values D basis
    intro m h
    change inner ℝ (HilbertWienerTransport.integral D basis n f)
      (HilbertWienerTransport.integral D basis m (WickCylinderGradient.kernel m h)) = 0
    by_cases hnm : n = m
    · subst m
      rw [HilbertWienerTransport.inner_integral]
      simp only [WickCylinderGradient.kernel, inner_smul_right, hf, mul_zero]
    · exact HilbertWienerTransport.inner_integral_of_ne D basis n m hnm f _
  have hn := HilbertWienerTransport.norm_integral_sq D basis n f
  have hv : HilbertWienerTransport.integral D basis n f = 0 := congrArg Subtype.val hz
  rw [hv, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hn
  have hfact : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hn.symm).resolve_left hfact))

include D basis in
/-- Actual diagonal tensors span densely in each full completed symmetric degree. -/
theorem diagonal_span_dense (n : ℕ) : Dense
    (↑(Submodule.span ℝ (Set.range (PAM.WienerDiagonalTensor.diagonal T n))) :
      Set (HilbertWienerTransport.Kernel H n)) := by
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply Submodule.topologicalClosure_eq_top_iff.mpr
  apply (Submodule.eq_bot_iff _).mpr
  intro f hf
  apply kernel_eq_zero_of_inner_diagonal D basis n f
  intro h
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal _ f).mp hf _
    (Submodule.subset_span ⟨h, rfl⟩)

end BCCK.WickDiagonalDensity

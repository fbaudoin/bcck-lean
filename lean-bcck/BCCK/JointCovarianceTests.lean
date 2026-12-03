module

public import BCCK.JointCovarianceEnergy
public import BCCK.FactorKernelTransport

/-! # Original integrated full covariance tests form a linear space

Original absolute potentials prove finite sums and scalar closure. Actual
measure-preserving changes of parameter and spatial coordinates preserve full
energy under literal kernel symmetries. Time is kept as a separate measure;
no temporal delta kernel or new stochastic test restriction is introduced.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.JointCovarianceTests
variable {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
  (ν : Measure A) (μ : Measure X) [SFinite μ]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))

private theorem square_add_le (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2) := by
  have h := ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow a b (by norm_num : (0 : ℝ) ≤ 2)
  norm_num only [ENNReal.rpow_two, ENNReal.rpow_natCast, pow_two] at h ⊢
  exact h

include hK in
theorem energy_add_le {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g) :
    AdmissibleTests.energy μ K (f + g) ≤
      4 * (AdmissibleTests.energy μ K f + AdmissibleTests.energy μ K g) := by
  rw [AdmissibleTests.energy_eq_square μ hK (hf.add hg)]
  calc
    _ ≤ ∫⁻ x, 4 * (AdmissibleTests.absolutePotential μ K f x ^ 2 +
        AdmissibleTests.absolutePotential μ K g x ^ 2) ∂μ := by
      apply lintegral_mono
      intro x
      exact (pow_le_pow_left'
        (AdmissibleTests.absolutePotential_add_le μ hK hf hg x) 2).trans (square_add_le _ _)
    _ = _ := by
      rw [lintegral_const_mul' _ _ (by norm_num),
        lintegral_add_left ((AdmissibleTests.measurable_absolutePotential μ hK hf).pow_const 2),
        ← AdmissibleTests.energy_eq_square μ hK hf,
        ← AdmissibleTests.energy_eq_square μ hK hg]

include hK in
theorem joint_energy_add_le {Φ Ψ : A × X → ℝ} (hΦ : Measurable Φ) (hΨ : Measurable Ψ) :
    AdmissibleJointFields.energy ν μ (K := K) (Φ + Ψ) ≤
      4 * (AdmissibleJointFields.energy ν μ (K := K) Φ +
        AdmissibleJointFields.energy ν μ (K := K) Ψ) := by
  unfold AdmissibleJointFields.energy
  calc
    _ ≤ ∫⁻ a, 4 * (AdmissibleTests.energy μ K (fun x ↦ Φ (a, x)) +
        AdmissibleTests.energy μ K (fun x ↦ Ψ (a, x))) ∂ν := by
      apply lintegral_mono
      intro a
      exact energy_add_le μ hK
        (hΦ.comp (measurable_const.prodMk measurable_id))
        (hΨ.comp (measurable_const.prodMk measurable_id))
    _ = _ := by
      rw [lintegral_const_mul' _ _ (by norm_num),
        lintegral_add_left (JointCovarianceEnergy.measurable_section_energy μ hK hΦ)]

omit [SFinite μ] in
theorem joint_energy_smul (c : ℝ) (Φ : A × X → ℝ) :
    AdmissibleJointFields.energy ν μ (K := K) (c • Φ) =
      ENNReal.ofReal |c| ^ 2 * AdmissibleJointFields.energy ν μ (K := K) Φ := by
  unfold AdmissibleJointFields.energy
  simp_rw [show ∀ a, (fun x ↦ (c • Φ) (a, x)) = c • (fun x ↦ Φ (a, x)) by intro a; rfl,
    AdmissibleTests.energy_smul]
  exact lintegral_const_mul' _ _ (by finiteness)

def space : Submodule ℝ (A × X → ℝ) where
  carrier := {Φ | Measurable Φ ∧ AdmissibleJointFields.energy ν μ (K := K) Φ < ∞}
  zero_mem' := by
    refine ⟨measurable_const, ?_⟩
    simp [AdmissibleJointFields.energy, AdmissibleTests.energy]
  add_mem' hΦ hΨ := ⟨hΦ.1.add hΨ.1,
    (joint_energy_add_le ν μ hK hΦ.1 hΨ.1).trans_lt
      (ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr ⟨hΦ.2, hΨ.2⟩))⟩
  smul_mem' c Φ hΦ := by
    refine ⟨measurable_const.smul hΦ.1, ?_⟩
    rw [joint_energy_smul]
    exact ENNReal.mul_lt_top (by finiteness) hΦ.2

include hK in
theorem energy_transport (e : X ≃ᵐ X)
    (he : MeasurePreserving e μ μ) (hInv : ∀ x y, K (e x) (e y) = K x y)
    {f : X → ℝ} (hf : Measurable f) :
    AdmissibleTests.energy μ K (fun x ↦ f (e x)) = AdmissibleTests.energy μ K f := by
  have hk : FactorKernelTransport.kernel e (K := K) = K := by
    funext x y
    exact hInv x y
  simpa only [hk] using FactorKernelTransport.energy μ μ e he hK hf

include hK in
theorem joint_energy_transport (eA : A ≃ᵐ A) (hA : MeasurePreserving eA ν ν)
    (eX : X ≃ᵐ X) (hX : MeasurePreserving eX μ μ)
    (hInv : ∀ x y, K (eX x) (eX y) = K x y)
    {Φ : A × X → ℝ} (hΦ : Measurable Φ) :
    AdmissibleJointFields.energy ν μ (K := K) (fun q ↦ Φ (eA q.1, eX q.2)) =
      AdmissibleJointFields.energy ν μ (K := K) Φ := by
  unfold AdmissibleJointFields.energy
  have hpoint (a : A) :
      AdmissibleTests.energy μ K (fun x ↦ Φ (eA a, eX x)) =
        AdmissibleTests.energy μ K (fun x ↦ Φ (eA a, x)) :=
    energy_transport μ hK eX hX hInv
      (hΦ.comp (measurable_const.prodMk measurable_id))
  simp_rw [hpoint]
  exact hA.lintegral_comp (JointCovarianceEnergy.measurable_section_energy μ hK hΦ)


omit [SFinite μ] in
theorem energy_sum_unique {ι : Type*} [Fintype ι] (f : ι → X → ℝ)
    (hunique : ∀ i j, f i ≠ 0 → f j ≠ 0 → i = j) :
    AdmissibleTests.energy μ K (∑ i, f i) = ∑ i, AdmissibleTests.energy μ K (f i) := by
  classical
  by_cases h : ∃ i, f i ≠ 0
  · obtain ⟨i, hi⟩ := h
    have hz (j : ι) (hji : j ≠ i) : f j = 0 := by
      by_contra hj
      exact hji (hunique j i hj hi)
    have hf : ∑ j, f j = f i :=
      Finset.sum_eq_single i (fun j _ hji ↦ hz j hji)
        (fun hnot ↦ False.elim (hnot (Finset.mem_univ i)))
    have he : (∑ j, AdmissibleTests.energy μ K (f j)) = AdmissibleTests.energy μ K (f i) :=
      Finset.sum_eq_single i (fun j _ hji ↦ by rw [hz j hji, AdmissibleTests.energy_zero])
        (fun hnot ↦ False.elim (hnot (Finset.mem_univ i)))
    rw [hf, he]
  · have hz (i : ι) : f i = 0 := by
      by_contra hi
      exact h ⟨i, hi⟩
    simp_rw [hz]
    simp [AdmissibleTests.energy_zero]

end BCCK.JointCovarianceTests

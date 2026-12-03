module

public import BCCK.JointCovarianceTests
public import BCCK.FiniteFactorKernel
public import BCCK.PositiveTimePiL2Equivalence

/-! # Original finite-slot covariance averages and exact energy normalization

Actual finite time and spatial Pi permutations preserve the product factor.
The literal 1/n! scalar average is a genuine full joint test. When at most one
permuted time section is nonzero, its full absolute energy is exactly 1/n!
times the original energy, proved before any stochastic normalization.
-/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.FiniteJointCovariance
open JointCovarianceTests
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  {K : X → X → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
local notation "TM" => PositiveTimePiL2Equivalence.realMeasure
local notation "PX" => FiniteProductL2Tensor.tupleMeasure μ
local notation "FK" => FiniteFactorKernel.kernel (K := K)

theorem kernel_permutation (n : ℕ) (p : Equiv.Perm (Fin n)) (x y : Fin n → X) :
    FK n (FiniteProductL2Tensor.coordinatePermutation p x)
      (FiniteProductL2Tensor.coordinatePermutation p y) = FK n x y := by
  simp_rw [FiniteFactorKernel.kernel_product, FiniteProductL2Tensor.coordinatePermutation_apply,
    Function.comp_apply]
  exact Equiv.prod_comp p.symm (fun i ↦ K (x i) (y i))

def slotPermute {n : ℕ} (p : Equiv.Perm (Fin n))
    (Φ : (Fin n → ℝ) × (Fin n → X) → ℝ)
    (q : (Fin n → ℝ) × (Fin n → X)) : ℝ := Φ (q.1 ∘ p, q.2 ∘ p)

include hK in
theorem energy_slotPermute {n : ℕ} (p : Equiv.Perm (Fin n))
    {Φ : (Fin n → ℝ) × (Fin n → X) → ℝ} (hΦ : Measurable Φ) :
    AdmissibleJointFields.energy (TM n) (PX n) (K := FK n) (slotPermute p Φ) =
      AdmissibleJointFields.energy (TM n) (PX n) (K := FK n) Φ := by
  change AdmissibleJointFields.energy (TM n) (PX n) (K := FK n)
    (fun q ↦ Φ (q.1 ∘ p, q.2 ∘ p)) = _
  have he := joint_energy_transport (TM n) (PX n) (FiniteFactorKernel.measurable_kernel hK n)
    (FiniteProductL2Tensor.coordinatePermutation p.symm)
    (FiniteProductL2Tensor.measurePreserving_permutation TemporalNoise.timeMeasure p.symm)
    (FiniteProductL2Tensor.coordinatePermutation p.symm)
    (FiniteProductL2Tensor.measurePreserving_permutation μ p.symm)
    (kernel_permutation n p.symm) hΦ
  simpa only [Function.comp_def, FiniteProductL2Tensor.coordinatePermutation_apply,
    Equiv.symm_symm] using he

include hK in
theorem slotPermute_mem {n : ℕ} (p : Equiv.Perm (Fin n))
    {Φ : (Fin n → ℝ) × (Fin n → X) → ℝ}
    (hΦ : Φ ∈ space (TM n) (PX n) (FiniteFactorKernel.measurable_kernel hK n)) :
    slotPermute p Φ ∈ space (TM n) (PX n) (FiniteFactorKernel.measurable_kernel hK n) := by
  constructor
  · change Measurable (fun q : (Fin n → ℝ) × (Fin n → X) ↦ Φ (q.1 ∘ p, q.2 ∘ p))
    have hm := hΦ.1.comp
      (((FiniteProductL2Tensor.coordinatePermutation (X := ℝ) p.symm).measurable.comp
        measurable_fst).prodMk
        ((FiniteProductL2Tensor.coordinatePermutation (X := X) p.symm).measurable.comp
          measurable_snd))
    simpa only [Function.comp_def, FiniteProductL2Tensor.coordinatePermutation_apply,
      Equiv.symm_symm] using hm
  · rw [energy_slotPermute μ hK p hΦ.1]
    exact hΦ.2

def scalarAverage (n : ℕ) (Φ : (Fin n → ℝ) × (Fin n → X) → ℝ) :
    (Fin n → ℝ) × (Fin n → X) → ℝ :=
  (n.factorial : ℝ)⁻¹ • ∑ p : Equiv.Perm (Fin n), slotPermute p Φ

include hK in
theorem scalarAverage_mem (n : ℕ) {Φ : (Fin n → ℝ) × (Fin n → X) → ℝ}
    (hΦ : Φ ∈ space (TM n) (PX n) (FiniteFactorKernel.measurable_kernel hK n)) :
    scalarAverage n Φ ∈ space (TM n) (PX n) (FiniteFactorKernel.measurable_kernel hK n) := by
  classical
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro p _
  exact slotPermute_mem μ hK p hΦ


include hK in
theorem scalarAverage_energy (n : ℕ) {Φ : (Fin n → ℝ) × (Fin n → X) → ℝ}
    (hΦ : Φ ∈ space (TM n) (PX n) (FiniteFactorKernel.measurable_kernel hK n))
    (hunique : ∀ a, ∀ p q : Equiv.Perm (Fin n),
      (fun x ↦ slotPermute p Φ (a, x)) ≠ 0 →
      (fun x ↦ slotPermute q Φ (a, x)) ≠ 0 → p = q) :
    AdmissibleJointFields.energy (TM n) (PX n) (K := FK n) (scalarAverage n Φ) =
      ENNReal.ofReal ((n.factorial : ℝ)⁻¹) *
        AdmissibleJointFields.energy (TM n) (PX n) (K := FK n) Φ := by
  classical
  have hsum : AdmissibleJointFields.energy (TM n) (PX n) (K := FK n)
      (∑ p : Equiv.Perm (Fin n), slotPermute p Φ) =
        ∑ p : Equiv.Perm (Fin n),
          AdmissibleJointFields.energy (TM n) (PX n) (K := FK n) (slotPermute p Φ) := by
    unfold AdmissibleJointFields.energy
    have hp (a : Fin n → ℝ) :
        AdmissibleTests.energy (PX n) (FK n)
          (fun x ↦ (∑ p : Equiv.Perm (Fin n), slotPermute p Φ) (a, x)) =
          ∑ p : Equiv.Perm (Fin n), AdmissibleTests.energy (PX n) (FK n)
            (fun x ↦ slotPermute p Φ (a, x)) := by
      have he := energy_sum_unique (PX n) (K := FK n)
        (fun p : Equiv.Perm (Fin n) ↦ fun x ↦ slotPermute p Φ (a, x)) (hunique a)
      have hfun : (∑ p : Equiv.Perm (Fin n), fun x ↦ slotPermute p Φ (a, x)) =
          (fun x ↦ (∑ p : Equiv.Perm (Fin n), slotPermute p Φ) (a, x)) := by
        funext x
        simp only [Finset.sum_apply]
      rw [hfun] at he
      exact he
    simp_rw [hp]
    exact lintegral_finsetSum' _ (fun p _ ↦
      (JointCovarianceEnergy.measurable_section_energy (PX n)
        (FiniteFactorKernel.measurable_kernel hK n) (slotPermute_mem μ hK p hΦ).1).aemeasurable)
  have hcount : (∑ p : Equiv.Perm (Fin n),
      AdmissibleJointFields.energy (TM n) (PX n) (K := FK n) (slotPermute p Φ)) =
      (n.factorial : ℝ≥0∞) * AdmissibleJointFields.energy (TM n) (PX n) (K := FK n) Φ := by
    simp_rw [energy_slotPermute μ hK _ hΦ.1]
    simp [Fintype.card_perm, nsmul_eq_mul]
  change AdmissibleJointFields.energy (TM n) (PX n) (K := FK n)
    ((n.factorial : ℝ)⁻¹ • ∑ p : Equiv.Perm (Fin n), slotPermute p Φ) = _
  rw [joint_energy_smul, hsum, hcount, ← mul_assoc]
  congr 1
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [abs_of_pos (inv_pos.mpr hf), ← ENNReal.ofReal_pow (inv_pos.mpr hf).le,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  field_simp

end BCCK.FiniteJointCovariance

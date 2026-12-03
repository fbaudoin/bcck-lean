module

public import BCCK.GaussianOrderedFubini
public import BCCK.RieszTestHeatPairing

/-! # Absolute integrability and summation for the two original Gaussian tests -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace BCCK.SourceGaussianOrderedFubini

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
  (μ : Measure X) (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (Q : Measure A) [IsProbabilityMeasure Q] (x : X)
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (hlaw : ∀ t : ℝ≥0, 0 < t → ∀ E : Set X, MeasurableSet E →
    Q.real (B t ⁻¹' E) = ∫ y in E, p t x y ∂μ)
  (u : X → ℝ) (hu : Measurable u) (hu₀ : MemLp u ∞ μ)
  (T : ℝ≥0) (hT : 0 < T) (β : ℝ) (hβ : 0 ≤ β)

local notation "Simp" => GaussianOrderedFubini.simplex T

include k hB hlaw hu hu₀ hT hβ in
/-- These are the three integrability obligations for the original signed
coefficient: the joint Fubini inequality, the bound, and absolute summation. -/
theorem ordered_integrability (V Vabs : X → ℝ) (hV : Measurable V) (hb : MemLp Vabs ∞ μ)
    (hdom : ∀ᵐ y ∂μ, ‖V y‖ ≤ ‖Vabs y‖) :
    (∀ n : ℕ, Integrable (GaussianOrderedFubini.raw B u V T β n) (Q.prod (Simp n))) ∧
    (∀ n : ℕ, (∫ q, ‖GaussianOrderedFubini.raw B u V T β n q‖ ∂Q.prod (Simp n)) ≤
      lpNorm u ∞ μ * (β * (T : ℝ) * lpNorm Vabs ∞ μ) ^ (n + 1) / (n + 1).factorial) ∧
    Summable (fun n : ℕ ↦ ∫ q, ‖GaussianOrderedFubini.raw B u V T β n q‖ ∂Q.prod (Simp n)) := by
  exact ⟨GaussianOrderedFubini.integrable_raw μ p k Q x B hB hlaw u V Vabs hu hV hu₀ hb hdom T hT β hβ,
    GaussianOrderedFubini.absolute_integral_le μ p k Q x B hB hlaw u V Vabs hu hV hu₀ hb hdom T hT β hβ,
    GaussianOrderedFubini.summable_absolute μ p k Q x B hB hlaw u V Vabs hu hV hu₀ hb hdom T hT β hβ⟩

include k hB hlaw hu hu₀ hT hβ in
/-- The white source uses the actual function and the essential norm of
its absolute value. -/
theorem white (ψ : X → ℝ) (hψ : Measurable ψ) (M : ℝ) (hbψ : ∀ y, ‖ψ y‖ ≤ M) :
    (∀ n : ℕ, Integrable (GaussianOrderedFubini.raw B u ψ T β n) (Q.prod (Simp n))) ∧
    (∀ n : ℕ, (∫ q, ‖GaussianOrderedFubini.raw B u ψ T β n q‖ ∂Q.prod (Simp n)) ≤
      lpNorm u ∞ μ * (β * (T : ℝ) * lpNorm (fun y ↦ |ψ y|) ∞ μ) ^ (n + 1) / (n + 1).factorial) ∧
    Summable (fun n : ℕ ↦ ∫ q, ‖GaussianOrderedFubini.raw B u ψ T β n q‖ ∂Q.prod (Simp n)) :=
  ordered_integrability μ p k Q x B hB hlaw u hu hu₀ T hT β hβ ψ (fun y ↦ |ψ y|) hψ
    (memLp_top_of_bound hψ.norm.aestronglyMeasurable M (ae_of_all μ (fun y ↦ by
      rw [Real.norm_eq_abs, abs_abs, ← Real.norm_eq_abs]
      exact hbψ y)))
    (ae_of_all μ (fun y ↦ by simp only [Real.norm_eq_abs, abs_abs, le_refl]))

section Colored

variable [SigmaFinite μ]

variable (α : ℝ) (ψ : RieszSobolev.TestSpace μ α p k.measurable)
  (M : ℝ) (hM : 0 ≤ M)
  (hbψ : ∀ y, AdmissibleTests.absolutePotential μ (RieszKernel.kernel (2 * α) p)
    (ψ : X → ℝ) y ≤ ENNReal.ofReal M)

local notation "G" => RieszKernel.kernel (2 * α) p
local notation "Pot" => AdmissiblePotential.potential μ G (ψ : X → ℝ)
local notation "PotAbs" => fun y ↦ ENNReal.toReal (AdmissibleTests.absolutePotential μ G (ψ : X → ℝ) y)

include hM hbψ in
theorem absolute_memLp : MemLp PotAbs ∞ μ := by
  have hm : Measurable PotAbs :=
    (AdmissibleTests.measurable_absolutePotential μ
      (RieszKernel.measurable (2 * α) p k.measurable) ψ.property.1).ennreal_toReal
  refine memLp_top_of_bound hm.aestronglyMeasurable M (ae_of_all μ (fun y ↦ ?_))
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbψ y)).trans_eq (ENNReal.toReal_ofReal hM)

include hbψ in
theorem norm_potential_le (y : X) : ‖Pot y‖ ≤ ‖PotAbs y‖ := by
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have ht := ((hbψ y).trans_lt ENNReal.ofReal_lt_top).ne
  have h := ENNReal.toReal_mono ht (AdmissiblePotential.enorm_potential_le μ (K := G) (f := (ψ : X → ℝ)) y)
  simpa only [toReal_enorm] using h

include k hB hlaw hu hu₀ hT hβ hM hbψ in
/-- In positive color the bound uses the actual absolute covariance
potential for the original test. -/
theorem colored :
    (∀ n : ℕ, Integrable (GaussianOrderedFubini.raw B u Pot T β n) (Q.prod (Simp n))) ∧
    (∀ n : ℕ, (∫ q, ‖GaussianOrderedFubini.raw B u Pot T β n q‖ ∂Q.prod (Simp n)) ≤
      lpNorm u ∞ μ * (β * (T : ℝ) * lpNorm PotAbs ∞ μ) ^ (n + 1) / (n + 1).factorial) ∧
    Summable (fun n : ℕ ↦ ∫ q, ‖GaussianOrderedFubini.raw B u Pot T β n q‖ ∂Q.prod (Simp n)) :=
  ordered_integrability μ p k Q x B hB hlaw u hu hu₀ T hT β hβ Pot PotAbs
    (AdmissiblePotential.measurable_potential μ
      (RieszKernel.measurable (2 * α) p k.measurable) ψ.property.1)
    (absolute_memLp μ p k α ψ M hM hbψ)
    (ae_of_all μ (norm_potential_le μ p k α ψ M hbψ))

end Colored
end BCCK.SourceGaussianOrderedFubini

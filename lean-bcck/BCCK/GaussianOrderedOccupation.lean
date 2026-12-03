module

public import BCCK.GaussianOccupationMajorant
public import BCCK.GaussianOccupationSimplex
public import BCCK.FundamentalTimeReversal

/-! # The paper's ordered path product and exact occupation powers -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace BCCK.GaussianOrderedOccupation

variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
  (μ : Measure X) (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (Q : Measure A) [IsProbabilityMeasure Q] (x : X)
  (B : ℝ≥0 → A → X) (hB : Measurable (Function.uncurry B))
  (hlaw : ∀ t : ℝ≥0, 0 < t → ∀ E : Set X, MeasurableSet E →
    Q.real (B t ⁻¹' E) = ∫ y in E, p t x y ∂μ)
  (V Vabs : X → ℝ) (hV : Measurable V) (hVa : MemLp Vabs ∞ μ)
  (hdom : ∀ᵐ y ∂μ, ‖V y‖ ≤ ‖Vabs y‖)
  (T : ℝ≥0)

local notation "time" => volume.restrict (Ioo (0 : ℝ) (T : ℝ))
local notation "tuples" => FiniteProductL2Tensor.tupleMeasure (time)

/-- The actual chronological path integral uses (B_{T-s_j}) in each slot. -/
def ordered (n : ℕ) (a : A) : ℝ :=
  ∫ s in {s : Fin (n + 1) → ℝ | StrictMono s},
    (∏ i, V (B ((T : ℝ) - s i).toNNReal a)) ∂(tuples (n + 1))

include k hB hlaw hV hVa hdom in
/-- Strict ordering followed by time reversal gives the exact pathwise
occupation power, with the paper's factorial. -/
theorem ae_ordered_eq_power (n : ℕ) :
    ∀ᵐ a ∂Q, ((n + 1).factorial : ℝ) * ordered B V T n a =
      GaussianOccupationMajorant.occupation B V T a ^ (n + 1) := by
  let : IsFiniteMeasure (time) := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  filter_upwards [GaussianOccupationMajorant.ae_path_bound μ p k Q x B hB hlaw
    V Vabs hV hVa hdom T] with a ha
  let g : ℝ → ℝ := fun s ↦ V (B s.toNNReal a)
  have hg : Measurable g :=
    hV.comp (hB.comp (measurable_id.real_toNNReal.prodMk measurable_const))
  have hi : Integrable g (time) := Integrable.of_bound hg.aestronglyMeasurable _ ha
  have hmp := FundamentalTimeReversal.time_measurePreserving (T : ℝ)
  have hr : Integrable (fun s ↦ g ((T : ℝ) - s)) (time) :=
    hmp.integrable_comp_of_integrable hi
  have he : (∫ s, g ((T : ℝ) - s) ∂time) = GaussianOccupationMajorant.occupation B V T a := by
    change (∫ s in Ioo (0 : ℝ) T, g ((T : ℝ) - s)) = ∫ s in Ioo (0 : ℝ) T, g s
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le T.coe_nonneg, ← intervalIntegral.integral_of_le T.coe_nonneg]
    simpa only [sub_self, sub_zero] using intervalIntegral.integral_comp_sub_left g (T : ℝ)
      (a := 0) (b := (T : ℝ))
  exact (GaussianOccupationSimplex.pow_eq_ordered n T _ hr).symm.trans
    (congrArg (· ^ (n + 1)) he)

variable (u : X → ℝ) (hu : Measurable u) (hu₀ : MemLp u ∞ μ)
  (hT : 0 < T) (β : ℝ) (hβ : 0 ≤ β)

include k hB hlaw hV hVa hdom in
/-- The exact pathwise normalization also preserves the coupling power
and the original terminal value. -/
theorem ae_ordered_scaled (n : ℕ) :
    (fun a ↦ u (B T a) * β ^ (n + 1) * ordered B V T n a) =ᵐ[Q]
      GaussianOccupationMajorant.term B u V T β (n + 1) := by
  filter_upwards [ae_ordered_eq_power μ p k Q x B hB hlaw V Vabs hV hVa hdom T n] with a ha
  rw [GaussianOccupationMajorant.term, mul_pow, ← ha]
  have hf : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp

include k hB hlaw hV hVa hdom in
/-- The original Brownian ordered-product term equals the expectation of
the normalized occupation power at every positive order. -/
theorem expectation_eq (n : ℕ) :
    β ^ (n + 1) * (∫ a, u (B T a) * ordered B V T n a ∂Q) =
      ∫ a, GaussianOccupationMajorant.term B u V T β (n + 1) a ∂Q := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_ordered_scaled μ p k Q x B hB hlaw V Vabs hV hVa hdom T u β n]
    with a ha
  simpa only [mul_left_comm, mul_assoc] using ha

include k hB hlaw hV hVa hdom hu hu₀ hT hβ in
/-- The signed path integrand is integrable before taking expectation. -/
theorem integrable_scaled (n : ℕ) :
    Integrable (fun a ↦ u (B T a) * β ^ (n + 1) * ordered B V T n a) Q :=
  (GaussianOccupationMajorant.integrable_term μ p k Q x B hB hlaw u V Vabs hu hV
    hu₀ hVa hdom T hT β hβ (n + 1)).congr
    (ae_ordered_scaled μ p k Q x B hB hlaw V Vabs hV hVa hdom T u β n).symm

include k hB hlaw hV hVa hdom hu₀ hT hβ in
/-- The actual ordered path integral has the exact (L^\infty)-factorial majorant. -/
theorem integral_norm_le (n : ℕ) :
    (∫ a, ‖u (B T a) * β ^ (n + 1) * ordered B V T n a‖ ∂Q) ≤
      lpNorm u ∞ μ * (β * (T : ℝ) * lpNorm Vabs ∞ μ) ^ (n + 1) / (n + 1).factorial := by
  rw [integral_congr_ae ((ae_ordered_scaled μ p k Q x B hB hlaw V Vabs hV hVa hdom T u β n).mono
    (fun _ ha ↦ congrArg norm ha))]
  exact GaussianOccupationMajorant.integral_norm_le μ p k Q x B hB hlaw
    u V Vabs hV hu₀ hVa hdom T hT β hβ (n + 1)

end BCCK.GaussianOrderedOccupation

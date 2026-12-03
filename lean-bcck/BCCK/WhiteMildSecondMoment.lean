module
public import BCCK.WhiteMildChaosCoefficients

/-! # Exact second moments of original white mild solutions -/

@[expose] public section
open MeasureTheory Filter
open scoped NNReal ENNReal
noncomputable section
namespace BCCK.WhiteMildSecondMoment
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [SigmaFinite μ]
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

variable (u : WhiteMildCompetitor.Solution μ p hp D basis u₀ β)

local notation "K" => WhiteSourceChaosSum.kernels μ p hp hn hmass hsym hCK r C hu hr hC β u₀ h₀ hb
local notation "N" => WhiteMildCompetitor.noiseValue μ p hp D basis u₀ β u

/-- The exact original factorial energy series sums to the solution's second moment. -/
theorem hasSum_secondMoment (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X) :
    HasSum (fun n : ℕ ↦ (n.factorial : ℝ) * ‖K (T : ℝ) hT x n‖ ^ 2)
      (∫ ω, u.value ((T,x),ω) ^ 2 ∂P) := by
  have hs := WhiteSourceChaosSum.hasSum_value μ p hp hn hmass hsym hCK r C hu hr hC
    β u₀ h₀ hb D basis (T : ℝ) hT x
  have he := HilbertWienerTransport.hasSum_energy D basis (K (T : ℝ) hT x) _ hs
  have hclass := WhiteMildChaosCoefficients.noiseValue_eq μ p hp hn hmass hsym hCK r C hu hr hC
    β u₀ h₀ hb D basis u T hT x
  have hnorm : ‖(N T x).val‖ ^ 2 = ∫ ω, (N T x).val ω ^ 2 ∂P := by
    rw [← real_inner_self_eq_norm_sq, PAM.L2Pairing.inner_eq_integral_mul]
    simp only [pow_two]
  have hrep := WhiteMildCompetitor.noiseValue_ae μ p hp D basis u₀ β u T x
  have heq := hnorm.trans (integral_congr_ae (hrep.mono (fun _ h ↦ congrArg (fun a : ℝ ↦ a ^ 2) h)))
  exact heq ▸ (hclass.symm ▸ he)

/-- The exact second moment separates the deterministic mean from positive chaos orders. -/
theorem secondMoment_eq (T : ℝ≥0) (hT : 0 < (T : ℝ)) (x : X) :
    (∫ ω, u.value ((T,x),ω) ^ 2 ∂P) =
      (HeatInitialProfile.value μ p u₀ (T : ℝ) x) ^ 2 +
        ∑' n : ℕ, ((n+1).factorial : ℝ) * ‖K (T : ℝ) hT x (n+1)‖ ^ 2 := by
  have h := hasSum_secondMoment μ p hp hn hmass hsym hCK r C hu hr hC
    β u₀ h₀ hb D basis u T hT x
  have hz : (Nat.factorial 0 : ℝ) * ‖K (T : ℝ) hT x 0‖ ^ 2 =
      (HeatInitialProfile.value μ p u₀ (T : ℝ) x) ^ 2 := by
    rw [← HilbertWienerTransport.norm_integral_sq D basis 0, WhiteSourceChaosSum.kernels,
      HilbertWienerTransport.integral_zero, LinearIsometry.norm_map, Real.norm_eq_abs, sq_abs]
  exact h.tsum_eq.symm.trans (h.summable.tsum_eq_zero_add.trans
    (congrArg (fun a : ℝ ↦ a + ∑' n : ℕ, ((n+1).factorial : ℝ) *
      ‖K (T : ℝ) hT x (n+1)‖ ^ 2) hz))

end BCCK.WhiteMildSecondMoment

module

public import BCCK.ReverseHeatChainIntegral
public import BCCK.WhiteHeatChainRecursion

/-! # Original ordered Wick path coefficients are literal smoothed heat chains -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal BigOperators BoundedContinuousFunction
noncomputable section
namespace BCCK.OrderedWickExpectation

open HeatCylinderMarkov HeatCylinderTerminal ReverseHeatObservations
variable {X : Type*} [MetricSpace X] (p : ℝ → X → X → ℝ)

theorem terminalGap_pos {n : ℕ} (s : Fin n → ℝ≥0) (T : ℝ≥0) (hT : 0 < T)
    (hs : ∀ i, 0 < s i) : 0 < terminalGap s T := by
  cases n with
  | zero => exact hT
  | succ n => exact hs 0

theorem scaled_raw (initial : ℝ → X → ℝ) (β : ℝ) (g : X →ᵇ ℝ)
    {n : ℕ} (s : Fin n → ℝ≥0) (T : ℝ≥0) (f : Fin n → (X →ᵇ ℝ))
    (hg : ∀ z, g z = initial (terminalGap s T) z) (hmono : StrictMono s)
    (hs : ∀ i, 0 < s i) (hT : ∀ i, s i < T) (x : X) (z : Fin n → X) :
    β ^ n * ReverseHeatChainIntegral.raw p g s T f x z =
      (∏ i, f i (z i)) *
        WhiteHeatChainRecursion.chain p initial β n (fun i ↦ ((s i : ℝ), z i)) T x := by
  induction n generalizing T x with
  | zero => simpa only [ReverseHeatChainIntegral.raw, pow_zero, one_mul,
      Finset.univ_eq_empty, Finset.prod_empty, WhiteHeatChainRecursion.chain, terminalGap] using hg x
  | succ n ih =>
    have hlast := hT (Fin.last n)
    have hcut : 0 < (s (Fin.last n) : ℝ) ∧ (s (Fin.last n) : ℝ) < T :=
      ⟨NNReal.coe_pos.mpr (hs _), NNReal.coe_lt_coe.mpr hlast⟩
    have hGap : terminalGap (fun i : Fin n ↦ s i.castSucc) (s (Fin.last n)) =
        terminalGap s T := by cases n <;> rfl
    have hsub := ih (fun i ↦ s i.castSucc) (s (Fin.last n)) (fun i ↦ f i.castSucc)
      (fun z ↦ by rw [hGap]; exact hg z)
      (fun _ _ h ↦ hmono (Fin.castSucc_lt_castSucc_iff.mpr h))
      (fun i ↦ hs i.castSucc) (fun i ↦ hmono (Fin.castSucc_lt_last i))
      (z (Fin.last n)) (fun i ↦ z i.castSucc)
    simp only [ReverseHeatChainIntegral.raw, WhiteHeatChainRecursion.chain, ite_eq_left hcut,
      Fin.prod_univ_castSucc, NNReal.coe_sub hlast.le, pow_succ]
    calc
      _ = β * p ((T : ℝ) - s (Fin.last n)) x (z (Fin.last n)) *
          f (Fin.last n) (z (Fin.last n)) *
            (β ^ n * ReverseHeatChainIntegral.raw p g (fun i : Fin n ↦ s i.castSucc)
              (s (Fin.last n)) (fun i ↦ f i.castSucc) (z (Fin.last n)) (fun i ↦ z i.castSucc)) := by
        ring
      _ = _ := by rw [hsub]; ring

variable {Ω : Type*} [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [mΩ : MeasurableSpace Ω]
  (μ : Measure X) [SigmaFinite μ]
  (k : SourceHeatKernelProperties.Properties μ p)
  (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
  (B : ℝ≥0 → Ω → X) (hB : ∀ s, Measurable (B s))
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ x, ∀ A : Set X, MeasurableSet A →
    (P x).real (B s ⁻¹' A) = ∫ v in A, p s x v ∂μ)
  (ℱ : Filtration ℝ≥0 mΩ) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
  (u₀ : X → ℝ) (h₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (h₀n : 0 ≤ᵐ[μ] u₀)
  (β : ℝ)

local notation "M" => FiniteProductL2Tensor.tupleMeasure μ
local notation "I" => HeatInitialProfile.value μ p u₀

include k hB hp hlaw hadapt hsmp h₀ hb h₀n in
theorem expectation_eq_chain {n : ℕ} (s : Fin n → ℝ≥0) (T : ℝ≥0) (hT : 0 < T)
    (f : Fin n → (X →ᵇ ℝ)) (hf : ∀ i y, 0 ≤ f i y)
    (hmono : StrictMono s) (hs : ∀ i, 0 < s i) (hst : ∀ i, s i < T)
    (x : X) (hstart : ∀ᵐ ω ∂P x, B 0 ω = x) :
    β ^ n * (∫ ω, (∏ i, f i (B (T - s i) ω)) * u₀ (B T ω) ∂P x) =
      ∫ z, (∏ i, f i (z i)) *
        WhiteHeatChainRecursion.chain p I β n (fun i ↦ ((s i : ℝ),z i)) T x ∂M n := by
  let δ := terminalGap s T
  have hδ : 0 < δ := terminalGap_pos s T hT hs
  let g := essentialAverage μ p P B hB hp k.nonneg hlaw u₀ h₀ δ hδ
  have hg (y : X) : g y = I δ y :=
    essentialAverage_apply μ p P B hB hp k.nonneg hlaw u₀ h₀ hb δ hδ y
  have hgn (y : X) : 0 ≤ g y := by
    rw [hg, HeatInitialProfile.value, ite_eq_left (NNReal.coe_pos.mpr hδ), HeatSpatialSmoothing.average]
    exact integral_nonneg_of_ae (h₀n.mono (fun z hz ↦ mul_nonneg (k.nonneg δ hδ y z) hz))
  have hsamp := terminal_expectation μ p P B hB hp k.nonneg hlaw ℱ hadapt hsmp u₀ h₀ hb
    (steps s T f) δ hδ x hstart
  simp only [sample_steps B s T f hmono hst, zero_add] at hsamp
  have htime : duration (steps s T f) + δ = T := duration_add_gap s T f hmono hst
  rw [htime] at hsamp
  have hraw := ReverseHeatChainIntegral.integrable_and_integral p g k.measurable k.nonneg
    μ P B hB hp hlaw hgn s T f hf hmono hst x
  rw [hsamp, ← hraw.2, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (scaled_raw p I β g s T f hg hmono hs hst x)

end BCCK.OrderedWickExpectation

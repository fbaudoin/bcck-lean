module
public import BCCK.WhiteSourceChaosSum
public import BCCK.ColoredSourceChaosSum
public import BCCK.ColoredHeatDamping

/-! # The actual spatial supremum of each canonical Picard second moment -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.SourcePicardMomentSupremum

variable {X Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

def sampleSecond (v : Lp ℝ 2 P) : ℝ := ∫ ω, |v ω|^2 ∂P

def moment (v : X → Lp ℝ 2 P) : ℝ := ⨆ x, sampleSecond (v x)

theorem sampleSecond_eq (v : Lp ℝ 2 P) : sampleSecond v = ‖v‖^2 := by
  calc
    _ = ∫ ω, (v ω)^2 ∂P := integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ sq_abs (v ω))
    _ = _ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [RCLike.inner_apply, conj_trivial, pow_two]

theorem moment_le [Nonempty X] (v : X → Lp ℝ 2 P) (B : ℝ)
    (h : ∀ x, ‖v x‖^2 ≤ B) : moment v ≤ B :=
  ciSup_le fun x ↦ (sampleSecond_eq (v x)).trans_le (h x)

theorem sampleSecond_le (v : X → Lp ℝ 2 P) (B : ℝ)
    (h : ∀ x, ‖v x‖^2 ≤ B) (x : X) : sampleSecond (v x) ≤ moment v :=
  le_ciSup ⟨B, fun _ hy ↦ by
    obtain ⟨y,rfl⟩ := hy
    exact (sampleSecond_eq (v y)).trans_le (h y)⟩ x

variable [MeasurableSpace X] [Nonempty X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (heat : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hC : 0 ≤ C)
  (u₀ : X → ℝ) (hu₀ : Measurable u₀) (hb : MemLp u₀ ∞ μ) (β : ℝ)
  [P.IsComplete] {ι : Type*}

section White

variable (hu : ∀ t > 0, ∀ x, p t x x ≤ C*t^(-r)) (hr : r < 1)
  (D : IsonormalData.Data (Lp ℝ 2 μ) Ω P)
  (basis : HilbertBasis ι ℝ (WhiteNoiseSpace.Space μ))

local notation "FK" => WhiteSourceChaosSum.kernels μ p heat.measurable heat.nonneg heat.mass
  heat.symmetric heat.chapman r C hu hr hC β u₀ hu₀ hb

/-- Exact factorial identity and spatial-supremum bound for the original white iterates. -/
theorem white (ρ : ℝ) (hρ : 0 < ρ) (k : ℕ) (t : ℝ) (ht : 0 < t) :
    let v := fun x ↦ HilbertWienerTransport.integral D basis k (FK t ht x k)
    let Cα := (C * 2^(-r)) * Real.Gamma (1-r)
    (∀ x, (k.factorial : ℝ) * ‖FK t ht x k‖^2 = sampleSecond (v x) ∧
      sampleSecond (v x) ≤ moment v) ∧
    moment v ≤ (lpNorm u₀ ∞ μ)^2 * Real.exp (ρ*t) *
      (Cα * β^2 * ρ^(r-1))^k := by
  dsimp only
  let v := fun x ↦ HilbertWienerTransport.integral D basis k (FK t ht x k)
  have hh (x : X) := WhiteSourceChaosSum.norm_integral_sq_le μ p heat.measurable heat.nonneg
    heat.mass heat.symmetric heat.chapman r C hu hr hC β u₀ hu₀ hb D basis ρ hρ t ht x k
  have hlag : β^2 * WhiteHeatChainEnergy.lagConstant r C ρ =
      ((C * 2 ^ (-r)) * Real.Gamma (1-r)) * β^2 * ρ^(r-1) := by
    unfold WhiteHeatChainEnergy.lagConstant
    rw [one_div, Real.inv_rpow hρ.le, ← Real.rpow_neg hρ.le,
      show -r+1 = 1-r by ring, show -(1-r) = r-1 by ring]
    ring
  refine ⟨fun x ↦ ⟨?_, sampleSecond_le v _ hh x⟩, ?_⟩
  · rw [sampleSecond_eq, HilbertWienerTransport.norm_integral_sq]
  · have hs := moment_le v _ hh
    rw [hlag] at hs
    rwa [mul_right_comm] at hs

end White

section Colored

variable (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  (α : ℝ) (hα : 0 < α) (hαr : 2*α < r) (hD : 0 < 1+2*α-r)
  (D : IsonormalData.Data (RieszSobolev.Sobolev μ α p heat.measurable) Ω P)
  (basis : HilbertBasis ι ℝ (TemporalNoise.Space (RieszSobolev.Sobolev μ α p heat.measurable)))

local notation "FK" => ColoredSourceChaosSum.kernels μ p heat r C hu α hα hαr hC hD u₀ hu₀ hb β

/-- Exact factorial identity and spatial-supremum bound for the original positive-color iterates. -/
theorem colored (ρ : ℝ) (hρ : 0 < ρ) (k : ℕ) (t : ℝ) (ht : 0 < t) :
    let v := fun x ↦ HilbertWienerTransport.integral D basis k (FK t ht x k)
    let Cα := HeatExponentialEnergy.coefficient α r C * Real.Gamma (1+2*α-r)
    (∀ x, (k.factorial : ℝ) * ‖FK t ht x k‖^2 = sampleSecond (v x) ∧
      sampleSecond (v x) ≤ moment v) ∧
    moment v ≤ (lpNorm u₀ ∞ μ)^2 * Real.exp (ρ*t) *
      (Cα * β^2 * ρ^(r-1-2*α))^k := by
  dsimp only
  let v := fun x ↦ HilbertWienerTransport.integral D basis k (FK t ht x k)
  have hh (x : X) := ColoredSourceChaosSum.norm_integral_sq_le μ p heat r C hu α hα hαr hC hD
    u₀ hu₀ hb β D basis ρ hρ t ht x k
  have hlag : ColoredHeatChainEnergy.lagConstant α r C ρ β =
      (HeatExponentialEnergy.coefficient α r C * Real.Gamma (1+2*α-r)) *
        β^2 * ρ^(r-1-2*α) := by
    rw [ColoredHeatDamping.lag_eq α r C ρ β hρ,
      show 2*α-r+1 = 1+2*α-r by ring, show -(1+2*α-r) = r-1-2*α by ring]
    ring
  refine ⟨fun x ↦ ⟨?_, sampleSecond_le v _ hh x⟩, ?_⟩
  · rw [sampleSecond_eq, HilbertWienerTransport.norm_integral_sq]
  · have hs := moment_le v _ hh
    rw [hlag] at hs
    rwa [mul_right_comm] at hs

end Colored

end BCCK.SourcePicardMomentSupremum

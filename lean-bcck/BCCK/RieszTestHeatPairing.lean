module
public import BCCK.RieszHeatRows
public import BCCK.HeatInitialProfile

/-! # Exact positive-order covariance pairing with an original smoothed heat row -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace BCCK.RieszTestHeatPairing

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  (γ : ℝ) (hγ : 0 < γ) (hγr : 2*γ < r)
  (ψ : RieszSobolev.TestSpace μ γ p k.measurable)

local notation "G" => RieszKernel.kernel (2*γ) p
local notation "V" => AdmissiblePotential.potential μ G (ψ : X → ℝ)
local notation "Emb" => RieszSobolev.embed μ γ p k.measurable
local notation "R" => RieszHeatRows.row μ p k.measurable k.nonneg k.mass k.symmetric k.chapman
  r C hu γ hγ hγr

/-- The actual source signed potential of the original test is Borel. -/
theorem measurable_potential : Measurable V :=
  AdmissiblePotential.measurable_potential μ (RieszKernel.measurable (2*γ) p k.measurable)
    ψ.property.1

/-- A pointwise bound for the absolute potential gives both absolute convergence and the
same bound for the real signed source potential at every spatial point. -/
theorem potential_bounds (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ x, AdmissibleTests.absolutePotential μ G (ψ : X → ℝ) x ≤ ENNReal.ofReal M) (x : X) :
    Integrable (fun y ↦ (G x y).toReal * (ψ : X → ℝ) y) μ ∧ ‖V x‖ ≤ M := by
  have hk := RieszKernel.measurable (2*γ) p k.measurable
  refine ⟨AdmissiblePotential.integrable_row μ hk ψ.property.1
    ((hb x).trans_lt ENNReal.ofReal_lt_top),?_⟩
  have he := (AdmissiblePotential.enorm_potential_le μ (K := G) (f := (ψ : X → ℝ)) x).trans (hb x)
  exact (ENNReal.ofReal_le_ofReal_iff hM).mp (by simpa only [ofReal_norm] using he)

include hγ hγr in
/-- The actual original completed-test pairing with the actual regularized heat row is
the literal heat evolution of the signed source G_(2γ) potential. -/
theorem inner_row (t : ℝ) (ht : 0 < t) (x : X) :
    inner ℝ (Emb ψ) (R t ht x) = HeatInitialProfile.value μ p V t x := by
  calc
    _ = inner ℝ (R t ht x) (Emb ψ) := real_inner_comm (R t ht x) (Emb ψ)
    _ = _ := by
      rw [RieszHeatRows.row, RieszSobolev.inner_embed μ γ p k.measurable hγ k.nonneg k.symmetric k.chapman,
        HeatInitialProfile.value,ite_eq_left ht,HeatSpatialSmoothing.average]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro y
      change (∫ z, p t x y*(ψ : X → ℝ) z*(G y z).toReal ∂μ) = p t x y*V y
      rw [AdmissiblePotential.potential,← integral_const_mul]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro z
      ring
end BCCK.RieszTestHeatPairing

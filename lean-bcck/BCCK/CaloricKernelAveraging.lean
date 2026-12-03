module

public import BCCK.OscillationMinorization
public import BCCK.CaloricWindowBounds
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Central-set control from the literal nonnegative killed heat comparison -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace BCCK.CaloricKernelAveraging

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- A genuine killed row minorant bounds the integral on the common
central set using only the original restricted spatial data. -/
theorem lower {U E : Set X} (_hU : MeasurableSet U) (hE : MeasurableSet E) (hEU : E ⊆ U)
    (f K : X → ℝ) (ρ : Measure X) (hρ : ρ = μ.withDensity (fun y ↦ ENNReal.ofReal (K y)))
    (hKmeas : AEMeasurable K μ) (hKpos : ∀ y, 0 ≤ K y) (hKzero : ∀ y ∉ U, K y = 0)
    (a : ℝ) (hminor : ∀ᵐ y ∂μ.restrict E, a ≤ K y)
    (hf : ∀ᵐ y ∂μ.restrict U, 0 ≤ f y) (hfi : IntegrableOn f E μ)
    (hi : Integrable f ρ) : a*(∫ y in E, f y ∂μ) ≤ ∫ y, f y ∂ρ := by
  have hm := hKmeas.ennreal_ofReal
  have hfin : ∀ᵐ y ∂μ, ENNReal.ofReal (K y) < ∞ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have he (y : X) : (ENNReal.ofReal (K y)).toReal • f y = K y * f y := by
    rw [ENNReal.toReal_ofReal (hKpos y),smul_eq_mul]
  rw [hρ] at hi ⊢
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm hfin]
  have hkfi : Integrable (fun y ↦ K y * f y) μ :=
    ((integrable_withDensity_iff_integrable_smul₀' hm hfin).mp hi).congr (ae_of_all _ he)
  have hInt : (∫ y, (ENNReal.ofReal (K y)).toReal • f y ∂μ) =
      ∫ y in U, K y*f y ∂μ := by
    simp only [he]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [hKzero y hy,zero_mul]
  rw [hInt]
  have hme : (μ.restrict U).restrict E = μ.restrict E := Measure.restrict_restrict_of_subset hEU
  have hK : ∀ᵐ y ∂μ.restrict U, 0 ≤ K y := ae_of_all _ hKpos
  have hiE : IntegrableOn f E (μ.restrict U) := by simpa only [IntegrableOn,hme] using hfi
  have ha : ∀ᵐ y ∂(μ.restrict U).restrict E, a ≤ K y := by rwa [hme]
  have hbound := OscillationMinorization.lower_integral (μ.restrict U) hE hf hK ha
    hkfi.integrableOn hiE
  simpa only [hme] using hbound

variable {Y : Type*}

/-- The two shifted supermean lower bounds give the exact oscillation loss
through a common finite-mass earlier slice. -/
theorem oscillation {G : Filter Y} [NeBot G] {u : Y → ℝ} {E : Set X}
    (_hE : MeasurableSet E) (hfin : μ E < ∞) {f : X → ℝ} (hf : IntegrableOn f E μ)
    (m M a : ℝ)
    (hlo : ∀ᶠ z in G, a*(∫ y in E, f y-m ∂μ) ≤ u z-m)
    (hhi : ∀ᶠ z in G, a*(∫ y in E, M-f y ∂μ) ≤ M-u z) :
    CaloricWindowBounds.osc G u ≤ (1-a*(μ E).toReal)*(M-m) := by
  have hl : IntegrableOn (fun y ↦ f y-m) E μ := hf.sub (integrableOn_const hfin.ne)
  have hh : IntegrableOn (fun y ↦ M-f y) E μ := (integrableOn_const hfin.ne).sub hf
  have hsum : (∫ y in E, f y-m ∂μ) + (∫ y in E, M-f y ∂μ) = (μ E).toReal*(M-m) := by
    rw [← integral_add hl hh]
    calc
      _ = ∫ _ : X in E, (M-m) ∂μ := by
        apply integral_congr_ae
        exact ae_of_all _ fun _ ↦ by ring
      _ = _ := by rw [integral_const,measureReal_restrict_apply_univ,smul_eq_mul]; rfl
  have hab : ∀ᶠ z in G,
      m+a*(∫ y in E, f y-m ∂μ) ≤ u z ∧ u z ≤ M-a*(∫ y in E, M-f y ∂μ) := by
    filter_upwards [hlo,hhi] with z hz hw
    exact ⟨by linarith,by linarith⟩
  apply (CaloricWindowBounds.osc_le_of_interval hab).trans_eq
  have hx := congrArg (a*·) hsum
  linear_combination -hx

end BCCK.CaloricKernelAveraging

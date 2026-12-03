module

public import BCCK.GivenTimeVolterraPrefix

/-! # The original continuous time primitive integrates its literal physical coefficient -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
noncomputable section
set_option quotPrecheck false

namespace BCCK.GivenTimeVolterraPhysical

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data H Ω P)

local notation "τ" => PAM.HilbertStepEnergy.timeMeasure
local notation "ν" => (τ).prod P
local notation "Scalar" => lpMeas ℝ ℝ D.filtration.predictable 2 ν
local notation "Cl" => FiniteHorizonScalarProcessL2.clip

theorem process_ae_all (T : ℝ≥0) (u : Scalar) (f : ℝ≥0 → Ω → ℝ)
    (hu : GivenTimeVolterra.represent D u =ᵐ[ν] Cl T f) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, GivenTimeVolterra.process D u t ω =
      ∫ s in Ioc (0:ℝ) (t:ℝ), f s.toNNReal ω := by
  let _ : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have he := hu.filter_mono (ae_mono (Measure.prod_mono
    (Measure.restrict_le_self (μ := τ) (s := Ioc 0 T)) (le_refl P)))
  have hr := (GivenTimeVolterra.time_preserving (P := P) T).quasiMeasurePreserving.ae he
  let mu := volume.restrict (Ioc (0:ℝ) (T:ℝ))
  have hswap : MeasurePreserving Prod.swap (P.prod mu) (mu.prod P) :=
    Measure.measurePreserving_swap
  have hh := Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae hr)
  filter_upwards [hh, GivenTimeVolterra.process_ae_all D u] with ω hω hJ
  intro t ht
  rw [hJ t]
  apply integral_congr_ae
  have hsub : ae (volume.restrict (Ioc (0:ℝ) (t:ℝ))) ≤ ae mu :=
    ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right (show (t:ℝ) ≤ T from ht)) le_rfl)
  filter_upwards [hω.filter_mono hsub, ae_restrict_mem measurableSet_Ioc] with s hs hst
  have hm : (s.toNNReal,ω) ∈ Ioc 0 T ×ˢ (univ : Set Ω) :=
    ⟨⟨Real.toNNReal_pos.mpr hst.1, Real.toNNReal_le_iff_le_coe.mpr
      (hst.2.trans (show (t:ℝ) ≤ T from ht))⟩, mem_univ _⟩
  change GivenTimeVolterra.represent D u (s.toNNReal,ω) = Cl T f (s.toNNReal,ω) at hs
  rw [FiniteHorizonScalarProcessL2.clip, indicator_of_mem hm] at hs
  exact hs

end BCCK.GivenTimeVolterraPhysical

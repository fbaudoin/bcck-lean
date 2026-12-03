module

public import BCCK.GivenTimeVolterra

/-! # Causality of the original continuous drift process on a common event -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
noncomputable section
set_option quotPrecheck false

namespace BCCK.GivenTimeVolterraPrefix

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete] (D : IsonormalData.Data H Ω P)

local notation "τ" => PAM.HilbertStepEnergy.timeMeasure
local notation "ν" => (τ).prod P
local notation "Scalar" => lpMeas ℝ ℝ D.filtration.predictable 2 ν
local notation "window" t => Ioc (0:ℝ≥0) t ×ˢ (univ : Set Ω)
local notation "J" => GivenTimeVolterra.process D
local notation "r" => GivenTimeVolterra.represent D

/-- Two actual inputs that agree on a time prefix give the same drift path on
that prefix almost surely, simultaneously at every time in the interval. -/
theorem process_congr (u v : Scalar) (T : ℝ≥0)
    (he : u.val =ᵐ[(ν).restrict (window T)] v.val) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, J u t ω = J v t ω := by
  let _ : IsProbabilityMeasure P := D.gaussian.isProbabilityMeasure
  have hmono : ((τ).restrict (Ioc 0 T)).prod P ≤ ν :=
    Measure.prod_mono Measure.restrict_le_self le_rfl
  have he' : u.val =ᵐ[((τ).restrict (Ioc 0 T)).prod P] v.val := by
    rwa [Measure.restrict_prod_eq_prod_univ]
  have hEq : r u =ᵐ[((τ).restrict (Ioc 0 T)).prod P] r v :=
    ((GivenTimeVolterra.represent_ae D u).filter_mono (ae_mono hmono)).symm.trans
      (he'.trans ((GivenTimeVolterra.represent_ae D v).filter_mono (ae_mono hmono)))
  have hr := (GivenTimeVolterra.time_preserving (P := P) T).quasiMeasurePreserving.ae hEq
  let mu := volume.restrict (Ioc (0:ℝ) (T:ℝ))
  have hswap : MeasurePreserving Prod.swap (P.prod mu) (mu.prod P) :=
    Measure.measurePreserving_swap
  have hh := Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae hr)
  filter_upwards [hh, GivenTimeVolterra.process_ae_all D u,
    GivenTimeVolterra.process_ae_all D v] with ω hω hu hv
  intro t ht
  rw [hu t, hv t]
  exact integral_congr_ae (hω.filter_mono (ae_mono (Measure.restrict_mono
    (Ioc_subset_Ioc_right (show (t:ℝ) ≤ T from ht)) (le_refl volume))))

end BCCK.GivenTimeVolterraPrefix

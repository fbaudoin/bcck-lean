module

public import BCCK.BorelSurvivalMarkov
public import BCCK.BorelKilledExpectation
public import Mathlib.Probability.Kernel.Defs

/-! # The actual measurable killed transition kernel of the original paths

Bounded Borel terminal transport derives measurability of every actual killed-law
evaluation. The genuine measure-valued kernel is the same completed surviving-path
law, with uniformly bounded mass. No measurable starting-law family is assumed.
-/

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.BallKilledKernel
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) (p : ℝ → X → X → ℝ)
  (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
  (B : ℝ≥0 → Ω → X) (hB : ∀ u, Measurable (B u))
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (hn : ∀ s > 0, ∀ x y, 0 ≤ p s x y)
  (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ x, ∀ A : Set X, MeasurableSet A →
    (P x).real (B s ⁻¹' A) = ∫ v in A, p s x v ∂μ)
  (ℱ : Filtration ℝ≥0 mΩ) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
  (hc : ∀ x, ∀ᵐ ω ∂P x, Continuous (fun u : ℝ≥0 ↦ B u ω))
  (z : X) (R : ℝ) (h : ℝ≥0) (hh : 0 < h)

include hB hp hn hlaw hadapt hsmp hc hh in
theorem measurable_integral (f : X → ℝ) (hf : Measurable f) (C : ℝ)
    (hC : 0 ≤ C) (hb : ∀ y, ‖f y‖ ≤ C) :
    Measurable (fun x ↦ ∫ v, f v ∂BallKilledLaw.law (P x) B z R h) := by
  have hm := BorelSurvivalMarkov.measurable_targetAverage μ p P B hB hp hn hlaw
    ℱ hadapt hsmp z R h hh f hf C hC hb hc
  have he : BorelSurvivalMarkov.targetAverage P B z R h f =
      fun x ↦ ∫ v, f v ∂BallKilledLaw.law (P x) B z R h := by
    funext x
    exact BorelKilledExpectation.integral_target (P x) ℱ B hadapt (hc x) z R h hh f hf C hC hb
  rwa [he] at hm

include hB hp hn hlaw hadapt hsmp hc hh in
theorem measurable_eval (A : Set X) (hA : MeasurableSet A) :
    Measurable (fun x ↦ BallKilledLaw.law (P x) B z R h A) := by
  have hf : Measurable (A.indicator (fun _ ↦ (1 : ℝ))) := measurable_const.indicator hA
  have hb : ∀ y, ‖A.indicator (fun _ ↦ (1 : ℝ)) y‖ ≤ 1 := by
    intro y
    by_cases hy : y ∈ A <;> simp [hy]
  have hm := (measurable_integral μ p P B hB hp hn hlaw ℱ hadapt hsmp hc z R h hh
    _ hf 1 zero_le_one hb).ennreal_ofReal
  convert hm using 1
  funext x
  have hfin : BallKilledLaw.law (P x) B z R h A ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((measure_mono (subset_univ A)).trans
      (BallKilledLaw.mass_le_one (P x) ℱ B hadapt z R h))
  rw [integral_indicator_const _ hA]
  simp only [smul_eq_mul, mul_one, measureReal_def, ENNReal.ofReal_toReal hfin]

def kernel : Kernel X X where
  toFun x := BallKilledLaw.law (P x) B z R h
  measurable' := Measure.measurable_of_measurable_coe _
    (measurable_eval μ p P B hB hp hn hlaw ℱ hadapt hsmp hc z R h hh)

theorem kernel_apply (x : X) :
    kernel μ p P B hB hp hn hlaw ℱ hadapt hsmp hc z R h hh x =
      BallKilledLaw.law (P x) B z R h := rfl

instance finite : IsFiniteKernel (kernel μ p P B hB hp hn hlaw ℱ hadapt hsmp hc z R h hh) where
  exists_univ_le := ⟨1, ENNReal.one_lt_top, fun x ↦
    BallKilledLaw.mass_le_one (P x) ℱ B hadapt z R h⟩

end BCCK.BallKilledKernel

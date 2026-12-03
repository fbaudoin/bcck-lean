module

public import BCCK.BallKilledChapmanKolmogorov
public import BCCK.BallKilledZero

/-! # All nonnegative times of the actual killed transition semigroup

The actual killed path measures form a measurable finite kernel at every time,
including zero. Actual AE initial state supplies the restricted identity at zero;
proved original path transport gives CK at all nonnegative times. No killed
symmetry, L² operator construction or canonical Dirichlet form is assumed.
-/

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology NNReal ENNReal Classical BoundedContinuousFunction
noncomputable section
namespace BCCK.BallKilledSemigroup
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
  (hx : ∀ x, ∀ᵐ ω ∂P x, B 0 ω = x)
  (z : X) (R : ℝ)

include hB hp hn hlaw hadapt hsmp hc hx in
theorem measurable_law (t : ℝ≥0) : Measurable (fun x ↦ BallKilledLaw.law (P x) B z R t) := by
  by_cases ht : t = 0
  · subst t
    have he : (fun x ↦ BallKilledLaw.law (P x) B z R 0) =
        fun x ↦ if x ∈ Metric.ball z R then Measure.dirac x else 0 := by
      funext x
      exact BallKilledZero.law (P x) ℱ B hadapt (hc x) x (hx x) z R
    rw [he]
    exact Measure.measurable_dirac.ite Metric.isOpen_ball.measurableSet measurable_const
  · exact (BallKilledKernel.kernel μ p P B hB hp hn hlaw ℱ hadapt hsmp hc
      z R t (pos_iff_ne_zero.mpr ht)).measurable

def kernel (t : ℝ≥0) : Kernel X X where
  toFun x := BallKilledLaw.law (P x) B z R t
  measurable' := measurable_law μ p P B hB hp hn hlaw ℱ hadapt hsmp hc hx z R t

instance finite (t : ℝ≥0) :
    IsFiniteKernel (kernel μ p P B hB hp hn hlaw ℱ hadapt hsmp hc hx z R t) where
  exists_univ_le := ⟨1, ENNReal.one_lt_top, fun x ↦
    BallKilledLaw.mass_le_one (P x) ℱ B hadapt z R t⟩

theorem kernel_zero (x : X) :
    kernel μ p P B hB hp hn hlaw ℱ hadapt hsmp hc hx z R 0 x =
      if x ∈ Metric.ball z R then Measure.dirac x else 0 :=
  BallKilledZero.law (P x) ℱ B hadapt (hc x) x (hx x) z R

theorem kernel_comp (T h : ℝ≥0) :
    kernel μ p P B hB hp hn hlaw ℱ hadapt hsmp hc hx z R (T + h) =
      (kernel μ p P B hB hp hn hlaw ℱ hadapt hsmp hc hx z R h) ∘ₖ
        (kernel μ p P B hB hp hn hlaw ℱ hadapt hsmp hc hx z R T) := by
  apply Kernel.ext
  intro x
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let Kh := kernel μ p P B hB hp hn hlaw ℱ hadapt hsmp hc hx z R h
  let KT := kernel μ p P B hB hp hn hlaw ℱ hadapt hsmp hc hx z R T
  have hi : Integrable (fun y ↦ f y) ((Kh ∘ₖ KT) x) :=
    BoundedContinuousFunction.integrable ((Kh ∘ₖ KT) x) f
  rw [Kernel.integral_comp hi]
  by_cases hh : h = 0
  · subst h
    simp only [add_zero]
    change (∫ v, f v ∂BallKilledLaw.law (P x) B z R T) =
      ∫ v, (∫ w, f w ∂BallKilledLaw.law (P v) B z R 0)
        ∂BallKilledLaw.law (P x) B z R T
    apply integral_congr_ae
    have hAE : ∀ᵐ v ∂BallKilledLaw.law (P x) B z R T, v ∈ Metric.ball z R := by
      rw [ae_iff]
      exact BallKilledLaw.outside_eq_zero (P x) ℱ B hadapt z R T
    filter_upwards [hAE] with v hv
    rw [BallKilledZero.integral (P v) ℱ B hadapt (hc v) v (hx v) z R
      f f.continuous.measurable, ite_eq_left hv]
  · exact BallKilledChapmanKolmogorov.integral μ p P B hB hp hn hlaw ℱ hadapt hsmp hc
      z R h (pos_iff_ne_zero.mpr hh) f f.continuous.measurable ‖f‖ (norm_nonneg _)
      f.norm_coe_le_norm x T

end BCCK.BallKilledSemigroup

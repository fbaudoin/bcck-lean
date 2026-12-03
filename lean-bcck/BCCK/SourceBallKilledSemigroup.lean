module

public import BCCK.BallKilledSemigroup
public import BCCK.DiffusionInitialState
public import BCCK.SourceStrongMarkovData
public import BCCK.BallKilledDomination

/-! # Original heat and process data derive the actual all-time killed kernel

Nonnegativity and the AE initial state are derived from the original two-sided
heat bounds, transition laws and AE continuous paths. The same original laws,
process and filtration yield a measurable finite killed kernel at every time,
restricted identity at zero, actual CK, mass≤1 and original heat domination.
Second countability is explicit here and follows from source Ahlfors assumptions
in the standing package. No canonical part form, killed symmetry or L² C0 is claimed.
-/

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology NNReal ENNReal Classical
noncomputable section
namespace BCCK.SourceBallKilledSemigroup
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) (p : ℝ → X → X → ℝ)
  (P : X → Measure Ω) [∀ x, IsProbabilityMeasure (P x)]
  (ℱ : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → X) (hadapt : Adapted ℱ B)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState P ℱ B)
  (hc : ∀ x, ∀ᵐ ω ∂P x, Continuous (fun s : ℝ≥0 ↦ B s ω))
  (r dw c C : ℝ) (hdw : 1 < dw) (hcv : 0 < c) (hCv : 0 < C)
  (hlaw : ∀ s : ℝ≥0, 0 < s → ∀ x, ∀ A : Set X, MeasurableSet A →
    (P x).real (B s ⁻¹' A) = ∫ v in A, p s x v ∂μ)
  (hlower : ∀ s > 0, ∀ x y,
    c * s ^ (-r) * Real.exp (-(C * (dist x y ^ dw / s) ^ (1 / (dw - 1)))) ≤ p s x y)
  (hupper : ∀ s > 0, ∀ x y,
    p s x y ≤ C * s ^ (-r) * Real.exp (-(c * (dist x y ^ dw / s) ^ (1 / (dw - 1)))))
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})

include hcv hlower in
omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] mΩ in
theorem nonneg : ∀ s > 0, ∀ x y, 0 ≤ p s x y := by
  intro s hs x y
  exact (mul_nonneg (mul_nonneg hcv.le (Real.rpow_nonneg hs.le _))
    (Real.exp_pos _).le).trans (hlower s hs x y)

include hadapt hsmp hc hdw hcv hCv hlaw hlower hupper in
omit [SecondCountableTopology X] in
theorem startsAt : ∀ x, ∀ᵐ ω ∂P x, B 0 ω = x := by
  let d := SourceStrongMarkovData.transitionData μ p P ℱ B
    (fun s ↦ (hadapt s).mono (ℱ.le s) le_rfl) hlaw hsmp
  intro x
  exact DiffusionInitialState.startsAt_ae μ p d r dw c C hdw hcv hCv hlower hupper x (hc x)

def kernel (z : X) (R : ℝ) (t : ℝ≥0) : Kernel X X :=
  BallKilledSemigroup.kernel μ p P B (fun s ↦ (hadapt s).mono (ℱ.le s) le_rfl) hp
    (nonneg p r dw c C hcv hlower) hlaw ℱ hadapt hsmp hc
    (startsAt μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper) z R t

theorem kernel_apply (z : X) (R : ℝ) (t : ℝ≥0) (x : X) :
    kernel μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp z R t x =
      BallKilledLaw.law (P x) B z R t := rfl

theorem zero (z : X) (R : ℝ) (x : X) :
    kernel μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp z R 0 x =
      if x ∈ Metric.ball z R then Measure.dirac x else 0 :=
  BallKilledSemigroup.kernel_zero μ p P B (fun s ↦ (hadapt s).mono (ℱ.le s) le_rfl) hp
    (nonneg p r dw c C hcv hlower) hlaw ℱ hadapt hsmp hc
    (startsAt μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper) z R x

theorem chapman (z : X) (R : ℝ) (T h : ℝ≥0) :
    kernel μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp z R (T + h) =
      (kernel μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp z R h) ∘ₖ
        (kernel μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp z R T) :=
  BallKilledSemigroup.kernel_comp μ p P B (fun s ↦ (hadapt s).mono (ℱ.le s) le_rfl) hp
    (nonneg p r dw c C hcv hlower) hlaw ℱ hadapt hsmp hc
    (startsAt μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper) z R T h

instance finite (z : X) (R : ℝ) (t : ℝ≥0) :
    IsFiniteKernel
      (kernel μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp z R t) := by
  dsimp only [kernel]
  infer_instance

theorem mass_le_one (z : X) (R : ℝ) (t : ℝ≥0) (x : X) :
    kernel μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp z R t x univ ≤ 1 :=
  BallKilledLaw.mass_le_one (P x) ℱ B hadapt z R t

theorem domination (z : X) (R : ℝ) (t : ℝ≥0) (ht : 0 < t) (x : X) :
    kernel μ p P ℱ B hadapt hsmp hc r dw c C hdw hcv hCv hlaw hlower hupper hp z R t x ≤
      HeatL2Operator.rowMeasure μ (p t) x :=
  BallKilledDomination.law_le_heat μ p P B (fun s ↦ (hadapt s).mono (ℱ.le s) le_rfl)
    (nonneg p r dw c C hcv hlower) hlaw z R t ht x

end BCCK.SourceBallKilledSemigroup

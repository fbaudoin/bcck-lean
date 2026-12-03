module
public import BCCK.SourceBallKilledState
public import BCCK.L2NormalContractionSupport

/-! # Genuine finite-time normal contractions of the original killed operators

Actual original transition laws, domination and heat symmetry derive the
finite-time energy inequality, including on the same supported Hilbert state.
Normal contractions preserve that state by literal projection commutation.
No energy-completion membership, generator-domain stability or canonical
Dirichlet part-form assertion is assumed or concluded here.
-/

@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal NNReal Classical InnerProductSpace
noncomputable section
namespace BCCK.SourceBallKilledNormalContraction
variable {X Ω : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [mΩ : MeasurableSpace Ω]
  (μ : Measure X) [SFinite μ] (p : ℝ → X → X → ℝ)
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
  (hsym : ∀ t > 0, ∀ x y, p t x y = p t y x) (z : X) (R : ℝ)

local notation "κ" => SourceBallKilledSemigroup.kernel
  μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp z R
local notation "A" => SourceBallKilledL2.operator
  μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R
local notation "T" => SourceBallKilledState.evolution
  μ p P ℱ B hadapt hsmp hc r dw c C
  hdw hcv hCv hlaw hlower hupper hp hsym z R
local notation "S" => SourceBallKilledState.space μ z R

omit [SecondCountableTopology X] [SFinite μ] in
/-- Literal pointwise normal contraction on the SAME actual supported L² state. -/
def normalMap (φ : ℝ → ℝ) (hφ : LipschitzWith 1 φ) (hφ0 : φ 0 = 0) (u : S) : S :=
  ⟨DominatedKernelNormalContraction.normalMap μ φ hφ hφ0 u,
    L2NormalContractionSupport.mem_range μ (Metric.ball z R) measurableSet_ball φ hφ hφ0 u⟩

local notation "N" => DominatedKernelNormalContraction.normalMap μ
local notation "NS" => normalMap μ z R

/-- Actual positive-time kernel energy contraction, derived from original heat domination. -/
theorem ambient_energy_le (t : ℝ≥0) (ht : 0 < t)
    (φ : ℝ → ℝ) (hφ : LipschitzWith 1 φ) (hφ0 : φ 0 = 0) (f : Lp ℝ 2 μ) :
    inner ℝ (N φ hφ hφ0 f) (N φ hφ hφ0 f) -
      inner ℝ (N φ hφ hφ0 f) (A t ht (N φ hφ hφ0 f)) ≤
      inner ℝ f f - inner ℝ f (A t ht f) := by
  exact DominatedKernelNormalContraction.energy_normalMap_le μ (p t) (κ t)
    (C * (t : ℝ) ^ (-r))
    (SourceBallKilledL2.upper p r dw c C hcv hCv hupper t ht)
    (SourceBallKilledSemigroup.domination
      μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp z R t ht)
    (SourceBallKilledSemigroup.mass_le_one
      μ p P ℱ B hadapt hsmp hc r dw c C
      hdw hcv hCv hlaw hlower hupper hp z R t)
    (SourceBallKilledL2.measurable_slice p hp t ht)
    (SourceBallKilledSemigroup.nonneg p r dw c C hcv hlower t (NNReal.coe_pos.mpr ht))
    (SourceBallKilledL2.row_mass μ p P B hlaw t ht) (hsym t (NNReal.coe_pos.mpr ht)) φ hφ hφ0 f

/-- Finite-time Markov inequality on the actual supported state,
without a form-domain premise. -/
theorem state_energy_le (t : ℝ≥0) (ht : 0 < t)
    (φ : ℝ → ℝ) (hφ : LipschitzWith 1 φ) (hφ0 : φ 0 = 0) (u : S) :
    inner ℝ (NS φ hφ hφ0 u) (NS φ hφ hφ0 u) -
      inner ℝ (NS φ hφ hφ0 u) (T t (NS φ hφ hφ0 u)) ≤
      inner ℝ u u - inner ℝ u (T t u) := by
  change inner ℝ (N φ hφ hφ0 u) (N φ hφ hφ0 u) -
      inner ℝ (N φ hφ hφ0 u)
        (SourceBallKilledEvolution.evolution
          μ p P ℱ B hadapt hsmp hc r dw c C
          hdw hcv hCv hlaw hlower hupper hp hsym z R t (N φ hφ hφ0 u)) ≤
    inner ℝ (u : Lp ℝ 2 μ) (u : Lp ℝ 2 μ) -
      inner ℝ (u : Lp ℝ 2 μ) (SourceBallKilledEvolution.evolution
        μ p P ℱ B hadapt hsmp hc r dw c C
        hdw hcv hCv hlaw hlower hupper hp hsym z R t u)
  rw [SourceBallKilledEvolution.evolution_of_pos
    μ p P ℱ B hadapt hsmp hc r dw c C
    hdw hcv hCv hlaw hlower hupper hp hsym z R ht]
  exact ambient_energy_le μ p P ℱ B hadapt hsmp hc r dw c C
    hdw hcv hCv hlaw hlower hupper hp hsym z R t ht φ hφ hφ0 u
end BCCK.SourceBallKilledNormalContraction

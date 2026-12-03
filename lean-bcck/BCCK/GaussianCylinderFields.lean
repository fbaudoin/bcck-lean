module
public import BCCK.GivenGaussianStein
public import BCCK.GaussianPolynomialLp
public import BCCK.WienerVectorNoise

/-! # Actual original scalar cylinders and finite-direction vector fields

Polynomial growth gives genuine original scalar and vector-noise L² classes.
The literal finite-direction derivative formula is retained, but closed-gradient
membership requires the subsequent integration-by-parts argument.
-/

@[expose] public section
open MeasureTheory
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.GaussianCylinderFields
open FiniteWienerPolynomials
variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Ω] {P : Measure Ω} (D : IsonormalData.Data H Ω P)
local notation "T" => TemporalNoise.Space H
local instance sigma_fact : Fact (GivenNoiseSigma.sourceSigma D ≤ ‹MeasurableSpace Ω›) :=
  ⟨GivenNoiseSigma.sourceSigma_le D⟩

/-- The actual finite original given-W coordinate vector, including the empty family. -/
def coordinates (n : ℕ) (h : Fin n → T) (ω : Ω) : Fin n → ℝ := fun j ↦ D.W (h j) ω

/-- Finite ordinary derivative coordinates synthesize their ORIGINAL Hilbert directions. -/
def gradientMap (n : ℕ) (h : Fin n → T) : ((Fin n → ℝ) →L[ℝ] ℝ) →L[ℝ] T :=
  ∑ j, (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).smulRight (h j)

/-- The genuine bounded map retains the literal ordinary finite-cylinder derivative formula. -/
theorem gradientMap_apply (n : ℕ) (h : Fin n → T) (L : (Fin n → ℝ) →L[ℝ] ℝ) :
    gradientMap n h L = ∑ j, L (Pi.single j 1) • h j := by
  simp only [gradientMap, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.apply_apply]

/-- Every raw original W coordinate is measurable in the actual original source sigma algebra. -/
theorem measurable_coordinates (n : ℕ) (h : Fin n → T) :
    Measurable[GivenNoiseSigma.sourceSigma D] (coordinates D n h) := by
  let : MeasurableSpace Ω := GivenNoiseSigma.sourceSigma D
  apply measurable_pi_iff.mpr
  intro j
  exact Measurable.of_comap_le (le_iSup_of_le (h j) le_rfl)

/-- Genuine original scalar-cylinder L² membership follows from actual finite Gaussian laws. -/
theorem memLp_scalar (n : ℕ) (h : Fin n → T) (f : (Fin n → ℝ) → ℝ)
    (hf : Continuous f) (C : ℝ) (k : ℕ)
    (hb : ∀ z, ‖f z‖ ≤ C * (1 + ‖z‖) ^ k) :
    MemLp (fun ω ↦ f (coordinates D n h ω)) 2 P :=
  GaussianPolynomialLp.memLp_two_of_gaussianLaw _ (GivenGaussianStein.finite_gaussian D n h)
    f hf C k hb

/-- Actual finite-direction vector fields are original L² without a supplied
field-integrability premise. -/
theorem memLp_vector (n : ℕ) (h : Fin n → T)
    (L : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ) (hL : Continuous L)
    (C : ℝ) (k : ℕ) (hb : ∀ z, ‖L z‖ ≤ C * (1 + ‖z‖) ^ k) :
    MemLp (fun ω ↦ gradientMap n h (L (coordinates D n h ω))) 2 P := by
  apply GaussianPolynomialLp.memLp_two_of_gaussianLaw _
    (GivenGaussianStein.finite_gaussian D n h) _ ((gradientMap n h).continuous.comp hL)
    (‖gradientMap n h‖ * C) k
  intro z
  calc
    ‖gradientMap n h (L z)‖ ≤ ‖gradientMap n h‖ * ‖L z‖ := (gradientMap n h).le_opNorm _
    _ ≤ ‖gradientMap n h‖ * (C * (1 + ‖z‖) ^ k) :=
      mul_le_mul_of_nonneg_left (hb z) (norm_nonneg (gradientMap n h))
    _ = _ := by ring

/-- The actual scalar-cylinder L² class belongs to ORIGINAL all-W information. -/
def scalar (n : ℕ) (h : Fin n → T) (f : (Fin n → ℝ) → ℝ)
    (hf : Continuous f) (C : ℝ) (k : ℕ)
    (hb : ∀ z, ‖f z‖ ≤ C * (1 + ‖z‖) ^ k) : NoiseL2 D :=
  ⟨(memLp_scalar D n h f hf C k hb).toLp _, mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((hf.stronglyMeasurable.comp_measurable
      (measurable_coordinates D n h)).aestronglyMeasurable.congr
      (MemLp.coeFn_toLp (memLp_scalar D n h f hf C k hb)).symm)⟩

/-- The actual vector field belongs to original source-noise vector L²,
not unrelated ambient randomness. -/
def vector (n : ℕ) (h : Fin n → T)
    (L : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ) (hL : Continuous L)
    (C : ℝ) (k : ℕ) (hb : ∀ z, ‖L z‖ ≤ C * (1 + ‖z‖) ^ k) : WienerVectorNoise.Space D :=
  ⟨(memLp_vector D n h L hL C k hb).toLp _, mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((((gradientMap n h).continuous.comp hL).stronglyMeasurable.comp_measurable
      (measurable_coordinates D n h)).aestronglyMeasurable.congr
      (MemLp.coeFn_toLp (memLp_vector D n h L hL C k hb)).symm)⟩

/-- The original scalar class retains the literal given-W cylinder representative almost surely. -/
theorem scalar_ae (n : ℕ) (h : Fin n → T) (f : (Fin n → ℝ) → ℝ)
    (hf : Continuous f) (C : ℝ) (k : ℕ) (hb : ∀ z, ‖f z‖ ≤ C * (1 + ‖z‖) ^ k) :
    (scalar D n h f hf C k hb).val =ᵐ[P] (fun ω ↦ f (coordinates D n h ω)) :=
  MemLp.coeFn_toLp (memLp_scalar D n h f hf C k hb)

/-- The original vector class retains its literal finite derivative-direction representative. -/
theorem vector_ae (n : ℕ) (h : Fin n → T)
    (L : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ) (hL : Continuous L)
    (C : ℝ) (k : ℕ) (hb : ∀ z, ‖L z‖ ≤ C * (1 + ‖z‖) ^ k) :
    (vector D n h L hL C k hb).val =ᵐ[P]
      (fun ω ↦ ∑ j, L (coordinates D n h ω) (Pi.single j 1) • h j) := by
  exact (MemLp.coeFn_toLp (memLp_vector D n h L hL C k hb)).mono
    (fun ω hw ↦ hw.trans (gradientMap_apply n h _))

end BCCK.GaussianCylinderFields

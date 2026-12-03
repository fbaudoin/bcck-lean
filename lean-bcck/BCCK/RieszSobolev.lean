module

public import BCCK.RieszConvolution
public import BCCK.AhlforsSeparability
public import BCCK.CovariancePairing
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # The actual positive-order Riesz test space and Sobolev completion

The covariance-finite carrier is identified with the source's literal G_(2γ)
energy by the proved Riesz convolution. Its Riesz transform is an actual kernel
integral, and its Hilbert completion realizes that transform in real L².
Positive-order theorems do not identify order zero with white noise.
L¹∩L∞ inclusion, spectral agreement and heat action remain separate obligations.
-/

@[expose] public section
open MeasureTheory
open scoped ENNReal Topology
noncomputable section

namespace BCCK.RieszSobolev

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (γ : ℝ) (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun z : ℝ × (X × X) ↦ p z.1 z.2.1 z.2.2))

/-- Full measurable absolute-covariance-finite tests for the actual Riesz factor kernel. -/
abbrev TestSpace := AdmissibleTests.space μ (RieszKernel.measurable γ p hp)

/-- The actual signed Riesz integral as a linear L² map on the full test class. -/
def transform : TestSpace μ γ p hp →ₗ[ℝ] Lp ℝ 2 μ :=
  AdmissiblePotential.transform μ (RieszKernel.measurable γ p hp)

/-- The actual covariance-null separated Hilbert completion, with no point vectors. -/
abbrev Sobolev := SobolevCompletion.Hilbert (transform μ γ p hp)

/-- The canonical embedding of the full Riesz test space into its covariance completion. -/
def embed : TestSpace μ γ p hp →ₗ[ℝ] Sobolev μ γ p hp :=
  SobolevCompletion.embed (transform μ γ p hp)

/-- The completed Riesz transform is an actual L² linear isometry. -/
def realization : Sobolev μ γ p hp →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  SobolevCompletion.realization (transform μ γ p hp)

/-- Completed realization agrees with the actual original test transform. -/
theorem realization_embed (f : TestSpace μ γ p hp) :
    realization μ γ p hp (embed μ γ p hp f) = transform μ γ p hp f :=
  SobolevCompletion.realization_embed (transform μ γ p hp) f

/-- The actual transform is represented by the literal Riesz kernel integral. -/
theorem transform_ae_eq (f : TestSpace μ γ p hp) :
    (transform μ γ p hp f : X → ℝ) =ᵐ[μ]
      (fun x ↦ ∫ y, (RieszKernel.kernel γ p x y).toReal * (f : X → ℝ) y ∂μ) :=
  AdmissiblePotential.transform_ae_eq μ (RieszKernel.measurable γ p hp) f

/-- Original admissible tests have dense image in this actual Sobolev completion. -/
theorem denseRange_embed : DenseRange (embed μ γ p hp) :=
  SobolevCompletion.denseRange_embed (transform μ γ p hp)

/-- The realized Sobolev image is exactly the closed actual Riesz-transform image. -/
theorem range_realization :
    Set.range (realization μ γ p hp) = closure (Set.range (transform μ γ p hp)) :=
  SobolevCompletion.range_realization (transform μ γ p hp)

variable (hγ : 0 < γ)
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)

include hp hγ hn hsym hCK

/-- The carrier is exactly the source's full measurable finite G_(2γ)-energy class. -/
theorem mem_testSpace_iff (f : X → ℝ) :
    f ∈ TestSpace μ γ p hp ↔ Measurable f ∧
      (∫⁻ y, ∫⁻ z, ENNReal.ofReal |f y| * ENNReal.ofReal |f z| *
        RieszKernel.kernel (2 * γ) p y z ∂μ ∂μ) < ⊤ := by
  rw [AdmissibleTests.mem_space_iff]
  unfold AdmissibleTests.energy
  simp_rw [RieszConvolution.factor_covariance μ γ hγ p hp hn hsym hCK]

/-- Source absolute energy equals the squared absolute Riesz-potential integral. -/
theorem absolute_energy_eq (f : X → ℝ) (hf : Measurable f) :
    (∫⁻ y, ∫⁻ z, ENNReal.ofReal |f y| * ENNReal.ofReal |f z| *
      RieszKernel.kernel (2 * γ) p y z ∂μ ∂μ) =
      ∫⁻ x, (∫⁻ y, RieszKernel.kernel γ p x y * ENNReal.ofReal |f y| ∂μ) ^ 2 ∂μ := by
  have he := AdmissibleTests.energy_eq_square μ (RieszKernel.measurable γ p hp) hf
  unfold AdmissibleTests.energy AdmissibleTests.absolutePotential at he
  simpa only [RieszConvolution.factor_covariance μ γ hγ p hp hn hsym hCK] using he

/-- The literal signed G_(2γ)-covariance integral is absolutely convergent on the full class. -/
theorem integrable_covariance (f g : TestSpace μ γ p hp) :
    Integrable (fun q : X × X ↦ (f : X → ℝ) q.1 * (g : X → ℝ) q.2 *
      (RieszKernel.kernel (2 * γ) p q.1 q.2).toReal) (μ.prod μ) := by
  have hi := CovariancePairing.integrable_covarianceIntegrand μ
    (RieszKernel.measurable γ p hp) f.property g.property
  unfold CovariancePairing.covarianceIntegrand at hi
  simpa only [RieszConvolution.factor_covariance μ γ hγ p hp hn hsym hCK] using hi

/-- The actual Riesz L² transform has precisely the source's literal covariance pairing. -/
theorem inner_transform (f g : TestSpace μ γ p hp) :
    inner ℝ (transform μ γ p hp f) (transform μ γ p hp g) =
      ∫ y, ∫ z, (f : X → ℝ) y * (g : X → ℝ) z *
        (RieszKernel.kernel (2 * γ) p y z).toReal ∂μ ∂μ := by
  have he := CovariancePairing.inner_transform μ (RieszKernel.measurable γ p hp) f g
  simpa only [transform, RieszConvolution.factor_covariance μ γ hγ p hp hn hsym hCK] using he

/-- Positivity of the source covariance form is a consequence of the actual L² transform. -/
theorem covariance_self_nonneg (f : TestSpace μ γ p hp) :
    0 ≤ ∫ y, ∫ z, (f : X → ℝ) y * (f : X → ℝ) z *
      (RieszKernel.kernel (2 * γ) p y z).toReal ∂μ ∂μ := by
  rw [← inner_transform μ γ p hp hγ hn hsym hCK f f]
  exact real_inner_self_nonneg

/-- The canonical Sobolev embedding preserves exactly the literal G_(2γ) covariance form. -/
theorem inner_embed (f g : TestSpace μ γ p hp) :
    inner ℝ (embed μ γ p hp f) (embed μ γ p hp g) =
      ∫ y, ∫ z, (f : X → ℝ) y * (g : X → ℝ) z *
        (RieszKernel.kernel (2 * γ) p y z).toReal ∂μ ∂μ := by
  rw [embed, SobolevCompletion.inner_embed, inner_transform μ γ p hp hγ hn hsym hCK]

/-- Canonical Sobolev equality is exactly null source covariance energy of the difference. -/
theorem embed_eq_iff_covariance_null (f g : TestSpace μ γ p hp) :
    embed μ γ p hp f = embed μ γ p hp g ↔
      (∫ y, ∫ z, ((f - g : TestSpace μ γ p hp) : X → ℝ) y *
        ((f - g : TestSpace μ γ p hp) : X → ℝ) z *
        (RieszKernel.kernel (2 * γ) p y z).toReal ∂μ ∂μ) = 0 := by
  simp only [embed]
  rw [SobolevCompletion.embed_eq_embed_iff, ← real_inner_self_eq_norm_sq,
    inner_transform μ γ p hp hγ hn hsym hCK]

omit hγ hn hsym hCK in
/-- The actual full-class signed Riesz potential is genuinely in L². -/
theorem memLp_potential (f : TestSpace μ γ p hp) :
    MemLp (fun x ↦ ∫ y, (RieszKernel.kernel γ p x y).toReal *
      (f : X → ℝ) y ∂μ) 2 μ :=
  AdmissiblePotential.memLp_potential μ (RieszKernel.measurable γ p hp) f.property

omit hγ hn hsym hCK in
/-- The source Riesz potential converges absolutely for almost every row on the whole class. -/
theorem integrable_potential_row_ae (f : TestSpace μ γ p hp) :
    ∀ᵐ x ∂μ, Integrable (fun y ↦ (RieszKernel.kernel γ p x y).toReal *
      (f : X → ℝ) y) μ :=
  AdmissiblePotential.integrable_row_ae μ (RieszKernel.measurable γ p hp) f.property

omit hγ hn hsym hCK in
/-- Countably generated source measure geometry makes the actual Sobolev completion separable. -/
instance sobolevSeparable [MeasurableSpace.CountablyGenerated X] :
    TopologicalSpace.SeparableSpace (Sobolev μ γ p hp) := by
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have : SecondCountableTopology (Lp ℝ 2 μ) := inferInstance
  exact (realization μ γ p hp).isometry.isEmbedding.separableSpace

end BCCK.RieszSobolev

namespace BCCK.RieszSobolev

/-- Original Ahlfors/Borel geometry supplies all measure/topology assumptions for separability. -/
theorem separable_of_ahlfors {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (γ : ℝ) (p : ℝ → X → X → ℝ)
    (hp : Measurable (fun z : ℝ × (X × X) ↦ p z.1 z.2.1 z.2.2))
    (o : X) (dh c C : ℝ) (hc : 0 < c)
    (hlower : ∀ x : X, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (c * r ^ dh) ≤ μ (Metric.ball x r))
    (hupper : ∀ x : X, ∀ r : ℝ, 0 < r →
      μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ dh)) :
    let _ : SigmaFinite μ := AhlforsMeasure.sigmaFinite o dh C hupper
    TopologicalSpace.SeparableSpace (Sobolev μ γ p hp) := by
  let _ : SigmaFinite μ := AhlforsMeasure.sigmaFinite o dh C hupper
  have : SecondCountableTopology X :=
    AhlforsSeparability.secondCountable_of_ahlfors o dh c C hc hlower hupper
  exact sobolevSeparable μ γ p hp

end BCCK.RieszSobolev

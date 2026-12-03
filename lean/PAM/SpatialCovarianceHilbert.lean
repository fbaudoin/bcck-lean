module

public import PAM.Covariance
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Spatial covariance Hilbert space with physical masses

Finitely supported physical functions carry the manuscript's covariance form,
including both full vertex masses. Separation identifies precisely zero
covariance distance; completion supplies the spatial real Hilbert space.
Neither a covariance bound nor bounds on the masses are required.
-/

@[expose] public section

open scoped BigOperators Topology
open UniformSpace

namespace PAM.SpatialCovarianceHilbert

noncomputable section

/-- Spatial covariance data. The mass is the physical vertex mass, with no
normalization built into either the functions or the covariance kernel. The
construction works for arbitrary real masses, hence in particular for the
strictly positive full masses of the graph. -/
structure Geometry (V : Type*) where
  covariance : V → V → ℝ
  mass : V → ℝ
  symmetric : ∀ x y, covariance x y = covariance y x
  positive : Covariance.IsPositiveSemidefinite covariance

variable {V : Type*}

/-- A type copy of finitely supported physical real functions. -/
def Finite (_D : Geometry V) := V →₀ ℝ

instance finiteAddCommGroup (D : Geometry V) : AddCommGroup (Finite D) :=
  inferInstanceAs (AddCommGroup (V →₀ ℝ))

instance finiteModule (D : Geometry V) : Module ℝ (Finite D) :=
  inferInstanceAs (Module ℝ (V →₀ ℝ))

/-- Underlying physical function, before taking the covariance-null quotient. -/
def physical (D : Geometry V) (f : Finite D) : V →₀ ℝ := f

/-- Finite physical coordinate vector before covariance-null separation. -/
def single (D : Geometry V) (x : V) (a : ℝ) : Finite D := Finsupp.single x a

/-- The original covariance form, including a full physical mass at each index. -/
def pairing (D : Geometry V) (f g : Finite D) : ℝ :=
  (physical D f).sum fun x a ↦
    (physical D g).sum fun y b ↦ a * b * D.covariance x y * D.mass x * D.mass y

/-- Positivity follows from the manuscript's finite quadratic-form hypothesis
applied to the mass-weighted coefficients, without a bound on the masses. -/
theorem pairing_self_nonneg (D : Geometry V) (f : Finite D) : 0 ≤ pairing D f f := by
  classical
  have h := D.positive (physical D f).support (fun x ↦ physical D f x * D.mass x)
  convert h using 1
  simp only [pairing, Finsupp.sum]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  ring

/-- Symmetry of the original spatial form. -/
theorem pairing_symm (D : Geometry V) (f g : Finite D) : pairing D f g = pairing D g f := by
  classical
  unfold pairing
  rw [Finsupp.sum_comm]
  congr 1
  funext y b
  congr 1
  funext x a
  rw [D.symmetric]
  ring

/-- The semidefinite spatial form gives a genuine pre-inner product structure. -/
instance finitePreInnerProductCore (D : Geometry V) : PreInnerProductSpace.Core ℝ (Finite D) where
  inner := pairing D
  conj_inner_symm f g := by simpa using pairing_symm D g f
  re_inner_nonneg := pairing_self_nonneg D
  add_left f g h := by
    let B (x : V) (a : ℝ) :=
      (physical D h).sum fun y b ↦ a * b * D.covariance x y * D.mass x * D.mass y
    change (physical D f + physical D g).sum B = (physical D f).sum B + (physical D g).sum B
    rw [Finsupp.sum_add_index']
    · simp [B]
    · intro x a b
      simp only [B, add_mul, Finsupp.sum_add]
  smul_left f g r := by
    let B (x : V) (a : ℝ) :=
      (physical D g).sum fun y b ↦ a * b * D.covariance x y * D.mass x * D.mass y
    change (r • physical D f).sum B = r * (physical D f).sum B
    rw [Finsupp.sum_smul_index]
    · simp only [B, mul_assoc, Finsupp.mul_sum]
    · simp [B]

instance finiteSeminormedAddCommGroup (D : Geometry V) : SeminormedAddCommGroup (Finite D) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)

instance finiteInnerProductSpace (D : Geometry V) : InnerProductSpace ℝ (Finite D) :=
  .ofCore _

/-- The covariance-null separated quotient of finite physical functions. -/
abbrev NullQuotient (D : Geometry V) := SeparationQuotient (Finite D)

/-- The actual completion of the spatial covariance-null quotient. -/
abbrev Hilbert (D : Geometry V) := Completion (NullQuotient D)

/-- Canonical linear map from finite physical functions into the spatial Hilbert space. -/
def embed (D : Geometry V) : Finite D →ₗ[ℝ] Hilbert D :=
  (Completion.toComplL : NullQuotient D →L[ℝ] Hilbert D).toLinearMap.comp
    (SeparationQuotient.mkCLM ℝ (Finite D)).toLinearMap

/-- Both separation and completion preserve the original mass-weighted form. -/
theorem inner_embed (D : Geometry V) (f g : Finite D) :
    inner ℝ (embed D f) (embed D g) = pairing D f g := by
  change inner ℝ ((SeparationQuotient.mk f : NullQuotient D) : Hilbert D)
    ((SeparationQuotient.mk g : NullQuotient D) : Hilbert D) = _
  rw [Completion.inner_coe, SeparationQuotient.inner_mk_mk]
  rfl

/-- The embedded coordinate vectors retain both original physical masses. -/
theorem inner_embed_single (D : Geometry V) (x y : V) (a b : ℝ) :
    inner ℝ (embed D (single D x a)) (embed D (single D y b)) =
      a * b * D.covariance x y * D.mass x * D.mass y := by
  classical
  rw [inner_embed]
  simp [pairing, physical, single]

/-- Scalar coefficients may be placed before or after the spatial embedding. -/
theorem embed_single_smul (D : Geometry V) (x : V) (a : ℝ) :
    embed D (single D x a) = a • embed D (single D x 1) := by
  rw [← map_smul]
  congr 1
  change Finsupp.single x a = a • Finsupp.single x (1 : ℝ)
  simp

/-- The squared norm is precisely the finite physical covariance energy. -/
theorem norm_embed_sq (D : Geometry V) (f : Finite D) :
    ‖embed D f‖ ^ 2 = pairing D f f := by
  rw [← real_inner_self_eq_norm_sq, inner_embed]

/-- Covariance-null directions are exactly the kernel of the spatial embedding. -/
theorem embed_eq_zero_iff (D : Geometry V) (f : Finite D) :
    embed D f = 0 ↔ pairing D f f = 0 := by
  rw [← norm_embed_sq, sq_eq_zero_iff, norm_eq_zero]

/-- Two finite functions determine the same spatial vector precisely when their
difference has zero covariance energy. -/
theorem embed_eq_embed_iff (D : Geometry V) (f g : Finite D) :
    embed D f = embed D g ↔ pairing D (f - g) (f - g) = 0 := by
  rw [← embed_eq_zero_iff, map_sub, sub_eq_zero]

/-- Finite physical functions have dense image in the spatial Hilbert space. -/
theorem denseRange_embed (D : Geometry V) : DenseRange (embed D) :=
  Completion.denseRange_coe.comp SeparationQuotient.surjective_mk.denseRange
    (Completion.continuous_coe _)

/-- Each spatial Hilbert vector has an actual sequence of finite physical
approximations, obtained from density rather than supplied as a premise. -/
theorem exists_finite_approximation (D : Geometry V) (h : Hilbert D) :
    ∃ f : ℕ → Finite D, Filter.Tendsto (fun n ↦ embed D (f n)) Filter.atTop (𝓝 h) := by
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp (denseRange_embed D h)
  choose f hf using hu
  exact ⟨f, ht.congr' (Filter.Eventually.of_forall (fun n ↦ (hf n).symm))⟩

end

end PAM.SpatialCovarianceHilbert

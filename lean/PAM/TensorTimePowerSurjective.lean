module

public import PAM.TensorTimePower
public import PAM.TensorLpProductSurjective

/-!
# Onto deterministic time/spatial tensor powers

The literal time/spatial realization is an isometric equivalence at every
order. Surjectivity is proved by completion density and the actual product-L²
realization. No graph, covariance bound, spatial separability or stochastic
integral is involved.
-/

@[expose] public section

open MeasureTheory UniformSpace Set
open scoped TensorProduct NNReal ENNReal

noncomputable section

namespace PAM.TensorTimePower

section Completion

variable {E A B : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]

/-- Completing a tensor map whose right factor extends onto a complete factor
is onto. The completed-factor approximation is proved inside the closed image. -/
theorem surjective_completedRight (R : Completion A →ₗᵢ[ℝ] B)
    (hR : Function.Surjective R) :
    Function.Surjective
      (TensorProduct.mapIsometry (LinearIsometry.id : E →ₗᵢ[ℝ] E)
        (R.comp (Completion.toComplₗᵢ : A →ₗᵢ[ℝ] Completion A))).completion := by
  let M := (TensorProduct.mapIsometry (LinearIsometry.id : E →ₗᵢ[ℝ] E)
    (R.comp (Completion.toComplₗᵢ : A →ₗᵢ[ℝ] Completion A))).completion
  let Q := LinearMap.range M.toLinearMap
  have hQ : IsClosed (Q : Set (Completion (E ⊗[ℝ] B))) :=
    M.isometry.isUniformInducing.isComplete_range.isClosed
  have htmul (e : E) (b : B) :
      (((e ⊗ₜ[ℝ] b : E ⊗[ℝ] B)) : Completion (E ⊗[ℝ] B)) ∈ Q := by
    obtain ⟨a, rfl⟩ := hR b
    have hc : Continuous (fun a : Completion A ↦
        (((e ⊗ₜ[ℝ] R a : E ⊗[ℝ] B)) : Completion (E ⊗[ℝ] B))) :=
      (Completion.continuous_coe _).comp
        (TensorProduct.continuous_tmul.comp (continuous_const.prodMk R.continuous))
    refine Completion.induction_on a (hQ.preimage hc) ?_
    intro a
    refine ⟨(((e ⊗ₜ[ℝ] a : E ⊗[ℝ] A)) : Completion (E ⊗[ℝ] A)), ?_⟩
    change M _ = _
    dsimp only [M]
    rw [LinearIsometry.completion_apply_coe]
    rfl
  intro z
  change z ∈ Q
  refine Completion.induction_on z hQ ?_
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul e b => exact htmul e b
  | add z w hz hw =>
    rw [Completion.coe_add]
    exact Q.add_mem hz hw

end Completion

section Lp

variable {X Y E F : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A Hilbert equivalence acts onto actual vector-valued L² by pointwise
composition; the inverse is the actual inverse value map. -/
theorem surjective_mapLp (ν : Measure X) (L : E ≃ₗᵢ[ℝ] F) :
    Function.Surjective (TensorCompletion.mapLp ν L.toLinearIsometry) := by
  intro f
  refine ⟨TensorCompletion.mapLp ν L.symm.toLinearIsometry f, ?_⟩
  apply Lp.ext
  filter_upwards [TensorCompletion.mapLp_ae_eq ν L.toLinearIsometry
      (TensorCompletion.mapLp ν L.symm.toLinearIsometry f),
    TensorCompletion.mapLp_ae_eq ν L.symm.toLinearIsometry f] with x hx hy
  rw [hx, hy]
  exact L.apply_symm_apply (f x)

/-- Pullback along a measure-preserving measurable equivalence is onto L². -/
theorem surjective_pullback (ν : Measure X) (μ : Measure Y) (e : X ≃ᵐ Y)
    (he : MeasurePreserving e ν μ) :
    Function.Surjective (Lp.compMeasurePreservingₗᵢ ℝ e he : Lp E 2 μ →ₗᵢ[ℝ] Lp E 2 ν) := by
  intro f
  refine ⟨Lp.compMeasurePreserving e.symm (he.symm e) f, ?_⟩
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreserving e.symm (he.symm e) f) he,
    he.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving f (he.symm e))] with x hx hy
  simp only [Function.comp_apply, e.symm_apply_apply] at hy
  exact hx.trans hy

end Lp

universe u
variable (S : Type u) [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- The zero-fold product has one actual time tuple, so every L² class is
constant. This proof also covers the zero spatial Hilbert space. -/
theorem surjective_zero : Function.Surjective (zero S) := by
  intro f
  refine ⟨f Fin.elim0, ?_⟩
  apply Lp.ext
  filter_upwards [realize_zero_ae_eq S (f Fin.elim0)] with s hs
  exact hs.trans (congrArg f (Subsingleton.elim Fin.elim0 s))

/-- Each recursive tensor-time step is onto when its already constructed tail
is onto. Both measure and value transports use their proved inverses. -/
theorem surjective_step (n : ℕ)
    (R : OrderedWienerTensor.HilbertPower (TimeSpace S) n →ₗᵢ[ℝ]
      Lp (OrderedWienerTensor.HilbertPower S n) 2 (timePi n))
    (hR : Function.Surjective R) : Function.Surjective (step S n R) := by
  exact (surjective_pullback (timePi (n + 1))
    (HilbertStepEnergy.timeMeasure.prod (timePi n)) (split n) (measurePreserving_split n)).comp
      ((surjective_mapLp (HilbertStepEnergy.timeMeasure.prod (timePi n)) (collapse S n)).comp
        ((TensorLpProduct.surjective_realize_time (S := S)
          (A := OrderedWienerTensor.HilbertPower S n) (timePi n)).comp
          (surjective_completedRight R hR)))

/-- The literal deterministic time/spatial tensor realization is onto at every
order, proved from finite product-L² and completion rather than supplied as a premise. -/
theorem surjective_realize (n : ℕ) : Function.Surjective (realize S n) := by
  induction n with
  | zero => exact surjective_zero S
  | succ n ih => exact surjective_step S n (realize S n) ih

/-- The original Hilbert tensor power and actual spatial-tensor-valued
finite-product time L² are canonically isometrically equivalent. -/
def equivalence (n : ℕ) : OrderedWienerTensor.HilbertPower (TimeSpace S) n ≃ₗᵢ[ℝ]
    Lp (OrderedWienerTensor.HilbertPower S n) 2 (timePi n) :=
  LinearIsometryEquiv.ofSurjective (realize S n) (surjective_realize S n)

/-- The equivalence retains the original literal tensor-time realization. -/
theorem equivalence_apply (n : ℕ) (h : OrderedWienerTensor.HilbertPower (TimeSpace S) n) :
    equivalence S n h = realize S n h := rfl

/-- Every genuine deterministic L² kernel is realized exactly by its constructed
tensor preimage. -/
theorem realize_equivalence_symm (n : ℕ)
    (f : Lp (OrderedWienerTensor.HilbertPower S n) 2 (timePi n)) :
    realize S n ((equivalence S n).symm f) = f :=
  (equivalence S n).apply_symm_apply f

end PAM.TensorTimePower

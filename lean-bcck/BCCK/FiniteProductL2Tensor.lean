module

public import BCCK.ProductL2Tensor
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Actual finite product-L² realization of all scalar Hilbert tensor powers

Finite tuples carry the original product measure, including its probability
zero-fold product. Every completed tensor power is identified onto this L²
space, with literal products on pure tensors and no spatial point vectors.
-/

@[expose] public section
open MeasureTheory UniformSpace Set
open scoped TensorProduct ENNReal
noncomputable section
namespace BCCK.FiniteProductL2Tensor
open PAM.OrderedWienerTensor
universe u
variable {X : Type u} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

/-- The original measure on a finite tuple, with no finite total mass assumption. -/
def tupleMeasure (n : ℕ) : Measure (Fin n → X) := Measure.pi (fun _ ↦ μ)

instance tupleMeasure_sigmaFinite (n : ℕ) : SigmaFinite (tupleMeasure μ n) := by
  unfold tupleMeasure
  infer_instance

instance tupleMeasure_zero_probability : IsProbabilityMeasure (tupleMeasure μ 0) where
  measure_univ := by simp [tupleMeasure]

/-- Literal first-coordinate/tail splitting, preserving the original product measure. -/
def split (n : ℕ) : (Fin (n + 1) → X) ≃ᵐ X × (Fin n → X) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ X) 0

/-- Actual finite-product measure identity for first-coordinate splitting. -/
theorem measurePreserving_split (n : ℕ) :
    MeasurePreserving (split (X := X) n) (tupleMeasure μ (n + 1)) (μ.prod (tupleMeasure μ n)) :=
  measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0

/-- Onto original L² pullback through any genuinely measure-preserving measurable equivalence. -/
def pullback {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (ν : Measure A) (η : Measure B) (e : A ≃ᵐ B) (he : MeasurePreserving e ν η) :
    Lp ℝ 2 η ≃ₗᵢ[ℝ] Lp ℝ 2 ν :=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℝ e he) (fun f ↦ by
    refine ⟨Lp.compMeasurePreserving e.symm (he.symm e) f, ?_⟩
    change Lp.compMeasurePreserving e he (Lp.compMeasurePreserving e.symm (he.symm e) f) = f
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving e.symm (he.symm e) f) he,
      he.quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving f (he.symm e))] with x hx hy
    simpa only [Function.comp_apply, e.symm_apply_apply] using hx.trans hy)

/-- The genuine scalar zeroth tensor becomes its constant on the actual zero-fold product. -/
def zero : HilbertPower (Lp ℝ 2 μ) 0 →ₗᵢ[ℝ] Lp ℝ 2 (tupleMeasure μ 0) where
  toLinearMap := (Lp.constₗ 2 (tupleMeasure μ 0) ℝ).comp
    (PAM.OrderedWienerFull.scalar (Lp ℝ 2 μ)).toLinearMap
  norm_map' h := by
    change ‖Lp.const 2 (tupleMeasure μ 0) (PAM.OrderedWienerFull.scalar (Lp ℝ 2 μ) h)‖ = ‖h‖
    rw [Lp.norm_const' (μ := tupleMeasure μ 0)
      (c := PAM.OrderedWienerFull.scalar (Lp ℝ 2 μ) h)
      (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)]
    simp

omit [SigmaFinite μ] in
/-- Order zero is onto even for the zero measure or an empty original carrier. -/
theorem surjective_zero : Function.Surjective (zero μ) := by
  intro f
  refine ⟨PAM.OrderedWienerFull.embedScalar (Lp ℝ 2 μ) (f Fin.elim0), ?_⟩
  apply Lp.ext
  have hz := Lp.coeFn_const 2 (tupleMeasure μ 0) (f Fin.elim0)
  filter_upwards [hz] with x hx
  change Lp.const 2 (tupleMeasure μ 0)
    (PAM.OrderedWienerFull.scalar (Lp ℝ 2 μ)
      (PAM.OrderedWienerFull.embedScalar (Lp ℝ 2 μ) (f Fin.elim0))) x = f x
  rw [PAM.OrderedWienerFull.scalar_coe, hx]
  exact congrArg f (Subsingleton.elim _ _)

/-- One actual recursive onto tensor/product step. -/
def step (n : ℕ) (R : HilbertPower (Lp ℝ 2 μ) n ≃ₗᵢ[ℝ] Lp ℝ 2 (tupleMeasure μ n)) :
    HilbertPower (Lp ℝ 2 μ) (n + 1) ≃ₗᵢ[ℝ] Lp ℝ 2 (tupleMeasure μ (n + 1)) :=
  (((PAM.TensorCompletion.right (E := Lp ℝ 2 μ) (F := Power (Lp ℝ 2 μ) n)).trans
    (GivenChronologicalRows.completionEquivalence
      (TensorProduct.congrIsometry (LinearIsometryEquiv.refl ℝ (Lp ℝ 2 μ)) R))).trans
        (ProductL2Tensor.equivalence μ (tupleMeasure μ n))).trans
          (pullback (tupleMeasure μ (n + 1)) (μ.prod (tupleMeasure μ n))
            (split n) (measurePreserving_split μ n))

/-- Genuine onto identification at every finite order, on the original finite product measures. -/
def equivalence : (n : ℕ) → HilbertPower (Lp ℝ 2 μ) n ≃ₗᵢ[ℝ] Lp ℝ 2 (tupleMeasure μ n)
  | 0 => LinearIsometryEquiv.ofSurjective (zero μ) (surjective_zero μ)
  | n + 1 => step μ n (equivalence n)

/-- Every recursive tensor step retains its literal first-factor/tail product. -/
theorem step_tmul (n : ℕ)
    (R : HilbertPower (Lp ℝ 2 μ) n ≃ₗᵢ[ℝ] Lp ℝ 2 (tupleMeasure μ n))
    (f : Lp ℝ 2 μ) (g : Power (Lp ℝ 2 μ) n) :
    step μ n R ((f ⊗ₜ[ℝ] g : Lp ℝ 2 μ ⊗[ℝ] Power (Lp ℝ 2 μ) n) :
      Completion (Lp ℝ 2 μ ⊗[ℝ] Power (Lp ℝ 2 μ) n)) =
      pullback (tupleMeasure μ (n + 1)) (μ.prod (tupleMeasure μ n))
        (split n) (measurePreserving_split μ n)
        (PAM.L2Fubini.row μ (tupleMeasure μ n) (R (g : HilbertPower (Lp ℝ 2 μ) n)) f) := by
  change pullback _ _ _ _ (ProductL2Tensor.equivalence μ (tupleMeasure μ n)
    (GivenChronologicalRows.completionEquivalence
      (TensorProduct.congrIsometry (LinearIsometryEquiv.refl ℝ (Lp ℝ 2 μ)) R)
      (PAM.TensorCompletion.rightMap _))) = _
  rw [PAM.TensorCompletion.rightMap_tmul, GivenChronologicalRows.completionEquivalence_coe]
  change pullback _ _ _ _ (ProductL2Tensor.equivalence μ (tupleMeasure μ n)
    ((f ⊗ₜ[ℝ] R (g : HilbertPower (Lp ℝ 2 μ) n) : _ ⊗[ℝ] _) : _)) = _
  rw [ProductL2Tensor.equivalence_tmul]

/-- The actual recursive representative is the first scalar factor times the realized tail. -/
theorem step_tmul_ae (n : ℕ)
    (R : HilbertPower (Lp ℝ 2 μ) n ≃ₗᵢ[ℝ] Lp ℝ 2 (tupleMeasure μ n))
    (f : Lp ℝ 2 μ) (g : Power (Lp ℝ 2 μ) n) :
    step μ n R ((f ⊗ₜ[ℝ] g : Lp ℝ 2 μ ⊗[ℝ] Power (Lp ℝ 2 μ) n) :
      Completion (Lp ℝ 2 μ ⊗[ℝ] Power (Lp ℝ 2 μ) n)) =ᵐ[tupleMeasure μ (n + 1)]
      (fun x ↦ f (x 0) * R (g : HilbertPower (Lp ℝ 2 μ) n) (fun i ↦ x i.succ)) := by
  rw [step_tmul]
  have hm := measurePreserving_split μ n
  filter_upwards [Lp.coeFn_compMeasurePreserving
      (PAM.L2Fubini.row μ (tupleMeasure μ n) (R (g : HilbertPower (Lp ℝ 2 μ) n)) f) hm,
    hm.quasiMeasurePreserving.ae_eq_comp
      (PAM.L2Fubini.row_ae_eq μ (tupleMeasure μ n) (R (g : HilbertPower (Lp ℝ 2 μ) n)) f)]
    with x hx hy
  exact hx.trans hy

/-- Every pure original tensor has precisely the literal product representative on original tuples. -/
theorem equivalence_pure_ae (n : ℕ) (f : Fin n → Lp ℝ 2 μ) :
    equivalence μ n (pureHilbert (Lp ℝ 2 μ) f) =ᵐ[tupleMeasure μ n]
      (fun x ↦ ∏ i, f i (x i)) := by
  induction n with
  | zero =>
    change Lp.const 2 (tupleMeasure μ 0)
      (PAM.OrderedWienerFull.scalar (Lp ℝ 2 μ) (pureHilbert (Lp ℝ 2 μ) f)) =ᵐ[tupleMeasure μ 0] _
    rw [show pureHilbert (Lp ℝ 2 μ) f = PAM.OrderedWienerFull.embedScalar (Lp ℝ 2 μ) 1 from rfl,
      PAM.OrderedWienerFull.scalar_coe]
    filter_upwards [Lp.coeFn_const 2 (tupleMeasure μ 0) (1 : ℝ)] with x hx
    convert hx using 1
    simp
  | succ n ih =>
    have hs := step_tmul_ae μ n (equivalence μ n) (f 0)
      (pure (Lp ℝ 2 μ) (fun i ↦ f i.succ))
    have ht := (measurePreserving_split μ n).quasiMeasurePreserving.ae_eq_comp
      ((Measure.quasiMeasurePreserving_snd (μ := μ) (ν := tupleMeasure μ n)).ae_eq_comp
        (ih (fun i ↦ f i.succ)))
    filter_upwards [hs, ht] with x hx ht
    change equivalence μ n (pureHilbert (Lp ℝ 2 μ) (fun i ↦ f i.succ))
      (fun i ↦ x i.succ) = ∏ i : Fin n, f i.succ (x i.succ) at ht
    change step μ n (equivalence μ n)
      ((f 0 ⊗ₜ[ℝ] pure (Lp ℝ 2 μ) (fun i ↦ f i.succ) :
        Lp ℝ 2 μ ⊗[ℝ] Power (Lp ℝ 2 μ) n) :
          Completion (Lp ℝ 2 μ ⊗[ℝ] Power (Lp ℝ 2 μ) n)) x = _
    erw [hx, ht, Fin.prod_univ_succ]

/-- Actual inverse coordinate action on original finite tuples. -/
def coordinatePermutation {n : ℕ} (p : Equiv.Perm (Fin n)) : (Fin n → X) ≃ᵐ (Fin n → X) :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ X) p

/-- Coordinate permutations preserve the original product measure at every order. -/
theorem measurePreserving_permutation {n : ℕ} (p : Equiv.Perm (Fin n)) :
    MeasurePreserving (coordinatePermutation (X := X) p) (tupleMeasure μ n) (tupleMeasure μ n) :=
  measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) p

/-- The literal inverse action is retained by the measurable coordinate equivalence. -/
theorem coordinatePermutation_apply {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n → X) :
    coordinatePermutation p x = x ∘ p.symm := by
  funext i
  change (Equiv.piCongrLeft (fun _ : Fin n ↦ X) p x) i = _
  simp [Equiv.piCongrLeft_apply]

/-- The actual product-L² permutation is the original measure-preserving coordinate pullback. -/
def permutation {n : ℕ} (p : Equiv.Perm (Fin n)) :
    Lp ℝ 2 (tupleMeasure μ n) →ₗᵢ[ℝ] Lp ℝ 2 (tupleMeasure μ n) :=
  Lp.compMeasurePreservingₗᵢ ℝ (coordinatePermutation p) (measurePreserving_permutation μ p)

/-- Slot permutation intertwines the literal scalar product on every pure original tensor. -/
theorem equivalence_permute_pure {n : ℕ} (p : Equiv.Perm (Fin n)) (f : Fin n → Lp ℝ 2 μ) :
    equivalence μ n (permute (Lp ℝ 2 μ) p (pureHilbert (Lp ℝ 2 μ) f)) =
      permutation μ p (equivalence μ n (pureHilbert (Lp ℝ 2 μ) f)) := by
  rw [permute_pureHilbert]
  apply Lp.ext
  filter_upwards [equivalence_pure_ae μ n (f ∘ p),
    Lp.coeFn_compMeasurePreserving (equivalence μ n (pureHilbert (Lp ℝ 2 μ) f))
      (measurePreserving_permutation μ p),
    (measurePreserving_permutation μ p).quasiMeasurePreserving.ae_eq_comp
      (equivalence_pure_ae μ n f)] with x hx hp ht
  change equivalence μ n (pureHilbert (Lp ℝ 2 μ) (f ∘ p)) x = _ at hx
  change permutation μ p (equivalence μ n (pureHilbert (Lp ℝ 2 μ) f)) x = _ at hp
  rw [hx, hp, ht]
  simp only [Function.comp_apply, coordinatePermutation_apply]
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
    Equiv.prod_comp p (fun i ↦ f i (x (p.symm i)))

/-- All completed original tensor permutations agree with the original product coordinate action. -/
theorem equivalence_permute {n : ℕ} (p : Equiv.Perm (Fin n))
    (f : HilbertPower (Lp ℝ 2 μ) n) :
    equivalence μ n (permute (Lp ℝ 2 μ) p f) = permutation μ p (equivalence μ n f) := by
  have he := continuousLinearMap_ext_pure (Lp ℝ 2 μ)
    ((equivalence μ n).toLinearIsometry.toContinuousLinearMap.comp
      (permute (Lp ℝ 2 μ) p).toContinuousLinearMap)
    ((permutation μ p).toContinuousLinearMap.comp
      (equivalence μ n).toLinearIsometry.toContinuousLinearMap)
    (equivalence_permute_pure μ p)
  exact congrArg (fun C ↦ C f) he

end BCCK.FiniteProductL2Tensor

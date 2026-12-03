module

public import PAM.GaussianSquarefree
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Probability.ProductMeasure

/-!
# Finite signed squarefree expansions on arbitrary coordinate sets

Disjoint coordinate choices turn products of linear forms into literal squarefree sums. The sharp
estimate acts on the entire signed sum and therefore preserves cancellations.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal
noncomputable section
namespace PAM.SquarefreeExpansion

variable {J : Type*}

/-- Evaluation of a finite signed family of squarefree monomials. -/
def evaluation : ((Finset J) →₀ ℝ) →ₗ[ℝ] ((J → ℝ) → ℝ) :=
  Finsupp.linearCombination ℝ (fun s z ↦ ∏ j ∈ s, z j)

/-- The actual finite squarefree function space; no topological density is asserted. -/
def space (J : Type*) : Submodule ℝ ((J → ℝ) → ℝ) := (evaluation (J := J)).range

/-- Every scalar constant has its separate empty-monomial representation. -/
theorem const_mem (a : ℝ) : (fun _ : J → ℝ ↦ a) ∈ space J := by
  refine ⟨Finsupp.single ∅ a, ?_⟩
  ext z
  simp [evaluation]

/-- Squarefree evaluation is genuinely measurable on a finite coordinate space. -/
theorem measurable_evaluation (P : (Finset J) →₀ ℝ) : Measurable (evaluation P) := by
  classical
  simp only [evaluation, Finsupp.linearCombination_apply, Finsupp.sum]
  have h := Finset.measurable_sum P.support (fun s _ ↦
    (measurable_const (a := P s)).mul
      (Finset.measurable_prod s (fun j _ ↦ measurable_pi_apply j)))
  convert h using 1
  ext z
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply]

/-- Products of linear forms are squarefree when every chosen coordinate is distinct. -/
theorem prod_linear_mem {I L : Type*} [Fintype I] [Fintype L]
    (v : I → L → J) (B : I → L → ℝ)
    (hv : ∀ d : I → L, Function.Injective (fun i ↦ v i (d i))) :
    (fun z : J → ℝ ↦ ∏ i, ∑ j, B i j * z (v i j)) ∈ space J := by
  classical
  refine ⟨∑ d : I → L, Finsupp.single (Finset.univ.image (fun i ↦ v i (d i)))
    (∏ i, B i (d i)), ?_⟩
  ext z
  simp only [map_sum, evaluation, Finsupp.linearCombination_single, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.prod_image (hv d).injOn]
  exact (Finset.prod_mul_distrib).symm

/-- Indicator products on an enumeration recover the original finite monomial exactly. -/
theorem prod_enumeration [Fintype J] {n : ℕ} (e : J ≃ Fin n)
    (s : Finset J) (z : Fin n → ℝ) :
    (∏ j : Fin n, if (j : ℕ) ∈ s.image (fun k ↦ (e k).val) then z j else 1) =
      ∏ k ∈ s, z (e k) := by
  classical
  rw [← e.prod_comp]
  have hm (k : J) : (e k).val ∈ s.image (fun l ↦ (e l).val) ↔ k ∈ s := by
    constructor
    · rintro h
      obtain ⟨l, hl, he⟩ := Finset.mem_image.mp h
      have : l = k := e.injective (Fin.ext he)
      simpa only [this] using hl
    · intro h
      exact Finset.mem_image.mpr ⟨k, h, rfl⟩
  simp only [hm]
  simpa only [Finset.filter_univ_mem] using
    (Finset.prod_filter (s := Finset.univ) (fun k ↦ k ∈ s) (fun k ↦ z (e k))).symm

/-- The sharp estimate transfers to any finite signed expansion on finite coordinates. -/
theorem eLpNorm_evaluation_scaled_le [Fintype J] (P : (Finset J) →₀ ℝ)
    (p : ℝ) (hp : 2 ≤ p) (c : ℝ) (hc : (p - 1) * c ^ 2 ≤ 1) :
    eLpNorm (fun z : J → ℝ ↦ evaluation P (fun j ↦ c * z j)) (ENNReal.ofReal p)
        (Measure.pi (fun _ : J ↦ gaussianReal 0 1)) ≤
      eLpNorm (evaluation P) 2 (Measure.pi (fun _ : J ↦ gaussianReal 0 1)) := by
  classical
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  have h := GaussianSquarefree.eLpNorm_scaled_le
    (fun s : P.support ↦ s.val.image (fun j ↦ (e j).val)) (Fintype.card J)
    (fun s : P.support ↦ P s.val) p hp c hc
  have he (z : Fin (Fintype.card J) → ℝ) :
      (∑ s : P.support, P s.val * ∏ j : Fin (Fintype.card J),
        if (j : ℕ) ∈ s.val.image (fun k ↦ (e k).val) then z j else 1) =
      evaluation P (fun j ↦ z (e j)) := by
    simp only [prod_enumeration e, evaluation, Finsupp.linearCombination_apply,
      Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_coe_sort P.support (fun s ↦ P s * ∏ k ∈ s, z (e k))
  simp_rw [he] at h
  have hmp := measurePreserving_piCongrLeft
    (α := fun _ : J ↦ ℝ) (fun _ : J ↦ gaussianReal 0 1) e.symm
  have hmp' : MeasurePreserving (fun z : Fin (Fintype.card J) → ℝ ↦ fun j ↦ z (e j))
      (Measure.pi (fun _ : Fin (Fintype.card J) ↦ gaussianReal 0 1))
      (Measure.pi (fun _ : J ↦ gaussianReal 0 1)) := by
    convert hmp using 1
    funext z j
    simpa only [e.symm_apply_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : J ↦ ℝ) e.symm z (e j)).symm
  have hscaled : Measurable (fun z : J → ℝ ↦ evaluation P (fun j ↦ c * z j)) :=
    (measurable_evaluation P).comp (by fun_prop)
  have h₁ := eLpNorm_comp_measurePreserving hscaled.aestronglyMeasurable hmp'
    (p := ENNReal.ofReal p)
  have h₂ := eLpNorm_comp_measurePreserving
    (measurable_evaluation P).aestronglyMeasurable hmp' (p := 2)
  simp only [Function.comp_def] at h₁ h₂
  rwa [h₁, h₂] at h

/-- The sharp bound is intrinsic to the represented function, including all cancellations. -/
theorem eLpNorm_scaled_le [Fintype J] {f : (J → ℝ) → ℝ} (hf : f ∈ space J)
    (p : ℝ) (hp : 2 ≤ p) (c : ℝ) (hc : (p - 1) * c ^ 2 ≤ 1) :
    eLpNorm (fun z : J → ℝ ↦ f (fun j ↦ c * z j)) (ENNReal.ofReal p)
        (Measure.pi (fun _ : J ↦ gaussianReal 0 1)) ≤
      eLpNorm f 2 (Measure.pi (fun _ : J ↦ gaussianReal 0 1)) := by
  obtain ⟨P, rfl⟩ := hf
  exact eLpNorm_evaluation_scaled_le P p hp c hc

/-- Flattening finite independent arrays preserves their actual product law. -/
theorem measurePreserving_curry {I L : Type*} [Fintype I] [Fintype L] :
    MeasurePreserving (fun z : I × L → ℝ ↦ fun i j ↦ z (i, j))
      (Measure.pi (fun _ : I × L ↦ gaussianReal 0 1))
      (Measure.pi (fun _ : I ↦ Measure.pi (fun _ : L ↦ gaussianReal 0 1))) := by
  refine ⟨by fun_prop, ?_⟩
  have h := Measure.infinitePi_map_curry (fun (_ : I) (_ : L) ↦ gaussianReal 0 1)
  simp only [Measure.infinitePi_eq_pi] at h
  convert h using 1
  congr 1

end PAM.SquarefreeExpansion

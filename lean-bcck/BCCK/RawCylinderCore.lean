module
public import BCCK.ConventionalCylinderCore
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # The literal conventional cylinder graph has the actual closed gradient as closure

Ordinary mixed coordinate derivatives preserve finite sums of actual normalized
Wick coordinate polynomials. Every finite Wick graph combination is therefore
ONE literal original smooth cylinder with all-orders polynomial partial growth.
The actual scalar representatives and proved graph uniqueness give its ordinary
vector derivative. This puts the already proved Wick polynomial graph INSIDE
the raw cylinder-pair set, and proves its literal set closure equals closed D.

No raw-pair linearity or span replacement is a premise. The conventional class
is the explicit companion Definition 5.1 class, not an invented arXiv atom or
a claim of byte identity with the paper's separately cited Nualart book.
-/

@[expose] public section
open MeasureTheory
open scoped ContDiff BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.RawCylinderCore
open CylinderPolynomialGrowth ConventionalCylinderCore

/-- Ordinary coordinate differentiation preserves genuine smoothness. -/
theorem contDiff_partial {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (i : Fin n) :
    ContDiff ℝ ∞ (fun z ↦ lineDeriv ℝ f z (Pi.single i 1)) := by
  have he : (fun z ↦ lineDeriv ℝ f z (Pi.single i 1)) =
      fun z ↦ fderiv ℝ f z (Pi.single i 1) := by
    funext z
    exact ((hf.differentiable (by simp) z).hasFDerivAt.hasLineDerivAt _).lineDeriv
  rw [he]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

/-- Actual partial-word differentiation is additive on ordinary smooth functions. -/
theorem partialWord_add {n : ℕ} (w : List (Fin n)) (f g : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    partialWord w (fun z ↦ f z + g z) = fun z ↦ partialWord w f z + partialWord w g z := by
  induction w generalizing f g with
  | nil => rfl
  | cons i w ih =>
    change partialWord w (fun z ↦ lineDeriv ℝ (fun x ↦ f x + g x) z (Pi.single i 1)) = _
    have he : (fun z ↦ lineDeriv ℝ (fun x ↦ f x + g x) z (Pi.single i 1)) =
        fun z ↦ lineDeriv ℝ f z (Pi.single i 1) + lineDeriv ℝ g z (Pi.single i 1) := by
      funext z
      have hf' := (hf.differentiable (by simp) z).hasFDerivAt
      have hg' := (hg.differentiable (by simp) z).hasFDerivAt
      change lineDeriv ℝ (f + g) z (Pi.single i 1) = _
      rw [(hf'.add hg').hasLineDerivAt (Pi.single i 1) |>.lineDeriv,
        hf'.hasLineDerivAt (Pi.single i 1) |>.lineDeriv,
        hg'.hasLineDerivAt (Pi.single i 1) |>.lineDeriv]
      rfl
    rw [he, ih _ _ (contDiff_partial hf i) (contDiff_partial hg i)]
    rfl

/-- Actual partial-word differentiation commutes with real scalar coefficients. -/
theorem partialWord_smul {n : ℕ} (w : List (Fin n)) (c : ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) :
    partialWord w (fun z ↦ c * f z) = fun z ↦ c * partialWord w f z := by
  induction w generalizing f with
  | nil => rfl
  | cons i w ih =>
    change partialWord w (fun z ↦ lineDeriv ℝ (fun x ↦ c * f x) z (Pi.single i 1)) = _
    have he : (fun z ↦ lineDeriv ℝ (fun x ↦ c * f x) z (Pi.single i 1)) =
        fun z ↦ c * lineDeriv ℝ f z (Pi.single i 1) := by
      funext z
      have hf' := (hf.differentiable (by simp) z).hasFDerivAt
      rw [(hf'.const_mul c).hasLineDerivAt (Pi.single i 1) |>.lineDeriv,
        hf'.hasLineDerivAt (Pi.single i 1) |>.lineDeriv]
      rfl
    rw [he, ih _ (contDiff_partial hf i)]
    rfl

/-- Smooth all-orders cylinder growth is additive. -/
theorem smooth_add {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (hf : Smooth n f) (hg : Smooth n g) :
    Smooth n (fun z ↦ f z + g z) := by
  refine ⟨hf.1.add hg.1, fun w ↦ ?_⟩
  rw [partialWord_add w f g hf.1 hg.1]
  exact (hf.2 w).add (hg.2 w)

/-- Smooth all-orders cylinder growth retains every real coefficient. -/
theorem smooth_smul {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : Smooth n f) (c : ℝ) :
    Smooth n (fun z ↦ c * f z) := by
  refine ⟨contDiff_const.mul hf.1, fun w ↦ ?_⟩
  rw [partialWord_smul w c f hf.1]
  exact (constant c).mul (hf.2 w)

/-- A literal Wick polynomial in any selected finite coordinate. -/
def coordinateWick {n : ℕ} (i : Fin n) (v : ℝ) (m : ℕ) (z : Fin n → ℝ) : ℝ :=
  PAM.WickPolynomial.coefficient (z i) v m

/-- The ordinary coordinate partial is the lower Wick degree in its own slot and zero elsewhere. -/
theorem lineDeriv_coordinateWick {n : ℕ} (i j : Fin n) (v : ℝ) (m : ℕ) (z : Fin n → ℝ) :
    lineDeriv ℝ (coordinateWick i v m) z (Pi.single j 1) =
      if i = j then WickCylinderCalculus.derivativeCoefficient v m (z i) else 0 := by
  let p : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have he := ((WickCylinderCalculus.hasFDerivAt_linear v m p z).hasLineDerivAt
    (Pi.single j 1)).lineDeriv
  change lineDeriv ℝ (fun x ↦ PAM.WickPolynomial.coefficient (x i) v m) z (Pi.single j 1) = _
  by_cases hij : i = j
  · subst j
    simpa only [p, smul_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same,
      smul_eq_mul, mul_one, ite_true] using he
  · simpa only [p, smul_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_of_ne hij,
      smul_eq_mul, mul_zero, ite_eq_right hij] using he

/-- Selected-coordinate Wick polynomials retain growth of EVERY ordinary mixed partial word. -/
theorem coordinateWick_growth {n : ℕ} (i : Fin n) (v : ℝ) (m : ℕ) (w : List (Fin n)) :
    Growth (partialWord w (coordinateWick i v m)) := by
  induction m generalizing w with
  | zero =>
    cases w with
    | nil =>
      exact WickCylinderCalculus.growth_linear v 0
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)
    | cons j w =>
      change Growth (partialWord w (fun z ↦ lineDeriv ℝ (coordinateWick i v 0) z (Pi.single j 1)))
      have he : (fun z ↦ lineDeriv ℝ (coordinateWick i v 0) z (Pi.single j 1)) = fun _ ↦ 0 := by
        funext z
        simp only [lineDeriv_coordinateWick, WickCylinderCalculus.derivativeCoefficient,
          ite_self]
      rw [he, partialWord_zero]
      exact constant 0
  | succ m ih =>
    cases w with
    | nil =>
      exact WickCylinderCalculus.growth_linear v (m + 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)
    | cons j w =>
      change Growth (partialWord w
        (fun z ↦ lineDeriv ℝ (coordinateWick i v (m + 1)) z (Pi.single j 1)))
      by_cases hij : i = j
      · have he : (fun z ↦ lineDeriv ℝ (coordinateWick i v (m + 1)) z (Pi.single j 1)) =
            coordinateWick i v m := by
          funext z
          simp only [lineDeriv_coordinateWick, ite_eq_left hij,
            WickCylinderCalculus.derivativeCoefficient, coordinateWick]
        rw [he]
        exact ih w
      · have he : (fun z ↦ lineDeriv ℝ (coordinateWick i v (m + 1)) z (Pi.single j 1)) =
            fun _ ↦ 0 := by
          funext z
          simp only [lineDeriv_coordinateWick, ite_eq_right hij]
        rw [he, partialWord_zero]
        exact constant 0

/-- Every coordinate Wick polynomial is a conventional all-orders smooth cylinder function. -/
theorem smooth_coordinateWick {n : ℕ} (i : Fin n) (v : ℝ) (m : ℕ) :
    Smooth n (coordinateWick i v m) := by
  exact ⟨(WickPolynomialGrowth.contDiff_coefficient v m).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff,
    coordinateWick_growth i v m⟩

/-- Finite ordinary sums preserve the entire conventional mixed-partial growth class. -/
theorem smooth_sum {n : ℕ} {I : Type*} (s : Finset I) (f : I → (Fin n → ℝ) → ℝ)
    (hf : ∀ i ∈ s, Smooth n (f i)) : Smooth n (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨contDiff_const, fun w ↦ ?_⟩
    simp only [Finset.sum_empty, partialWord_zero]
    exact constant 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact smooth_add (hf i (Finset.mem_insert_self _ _))
      (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "T" => TemporalNoise.Space H
local notation "V" => Lp T 2 P
open FiniteWienerPolynomials

/-- A genuine finite Wick graph combination is ONE literal conventional multivariate cylinder. -/
theorem finite_wick_pairs (n : ℕ) (a : Fin n → T) (d : Fin n → ℕ) (c : Fin n → ℝ) :
    (∑ i, c i • WickPolynomialCore.gradePair D basis (d i)
      (WickCylinderGradient.kernel (d i) (a i))) ∈
      ConventionalCylinderCore.pairs D := by
  let f : (Fin n → ℝ) → ℝ := fun z ↦ ∑ i, c i * coordinateWick i (‖a i‖ ^ 2) (d i) z
  have hf : Smooth n f := smooth_sum Finset.univ _
    (fun i _ ↦ smooth_smul (smooth_coordinateWick i (‖a i‖ ^ 2) (d i)) (c i))
  let q := ∑ i, c i • WickPolynomialCore.gradePair D basis (d i)
    (WickCylinderGradient.kernel (d i) (a i))
  have hq : q ∈ (GaussianDivergence.closedGradient D basis).graph := by
    rw [← WickPolynomialCore.closure_polynomialGraph D basis]
    apply (WickPolynomialCore.polynomialGraph D basis).le_topologicalClosure
    apply (WickPolynomialCore.polynomialGraph D basis).sum_mem
    intro i hi
    exact (WickPolynomialCore.polynomialGraph D basis).smul_mem (c i)
      (Submodule.subset_span ⟨(d i,a i),rfl⟩)
  have hscalar : q.1.val =ᵐ[P]
      (fun sample ↦ f (GaussianCylinderFields.coordinates D n a sample)) := by
    simp only [q, Prod.fst_sum, Prod.smul_fst, WickPolynomialCore.gradePair,
      ContinuousLinearMap.prod_apply, Submodule.coe_sum, Submodule.coe_smul]
    change (∑ i, c i • (WickCylinderGradient.value D basis (d i) (a i)).val : Lp ℝ 2 P) =ᵐ[P] _
    have hs := Lp.coeFn_fun_finsetSum Finset.univ
      (fun i ↦ c i • (WickCylinderGradient.value D basis (d i) (a i)).val)
    apply hs.trans
    have hi (i : Fin n) :
        (c i • (WickCylinderGradient.value D basis (d i) (a i)).val : Lp ℝ 2 P) =ᵐ[P]
        fun sample ↦ c i * PAM.WickPolynomial.coefficient (D.W (a i) sample) (‖a i‖ ^ 2) (d i) := by
      filter_upwards [Lp.coeFn_smul (c i) (WickCylinderGradient.value D basis (d i) (a i)).val,
        WickCylinderGradient.value_ae D basis (d i) (a i)] with sample hc hv
      rw [hc]
      change c i * (WickCylinderGradient.value D basis (d i) (a i)).val sample = _
      rw [hv]
    filter_upwards [ae_all_iff.mpr hi] with sample hs
    change (∑ i, (c i • (WickCylinderGradient.value D basis (d i) (a i)).val : Lp ℝ 2 P) sample) = _
    apply Finset.sum_congr rfl
    intro i hi
    exact hs i
  obtain ⟨F,hF,hG⟩ := GaussianCylinderGradient.smooth_cylinder D basis n a f hf.1
    (hf.2 []) (first_growth hf)
  have hfirst : q.1 = F.val := Subtype.ext (Lp.ext (hscalar.trans hF.symm))
  have hsecond : q.2 = GaussianDivergence.closedGradient D basis F :=
    (GaussianDivergence.closedGradient D basis).mem_graph_snd_inj hq
      ((GaussianDivergence.closedGradient D basis).mem_graph F) hfirst
  refine ⟨n,a,f,hf,hscalar,?_⟩
  rw [hsecond]
  exact hG

/-- Every finite actual Wick graph combination is already ONE literal ordinary smooth cylinder. -/
theorem polynomial_subset_pairs : (WickPolynomialCore.polynomialGraph D basis :
    Set (NoiseL2 D × V)) ⊆ ConventionalCylinderCore.pairs D := by
  classical
  intro q hq
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hq
  let N := Fintype.card c.support
  let e : Fin N ≃ c.support := (Fintype.equivFin c.support).symm
  let a : Fin N → T := fun i ↦ (e i).val.2
  let d : Fin N → ℕ := fun i ↦ (e i).val.1
  let cc : Fin N → ℝ := fun i ↦ c (e i).val
  have he : (∑ i, cc i • WickPolynomialCore.gradePair D basis (d i)
      (WickCylinderGradient.kernel (d i) (a i))) = q := by
    rw [← hc]
    unfold Finsupp.sum
    exact (Equiv.sum_comp e (fun x : c.support ↦ c x.val •
      WickPolynomialCore.gradePair D basis x.val.1
        (WickCylinderGradient.kernel x.val.1 x.val.2))).trans
      (Finset.sum_coe_sort c.support (fun x : ℕ × T ↦ c x •
        WickPolynomialCore.gradePair D basis x.1 (WickCylinderGradient.kernel x.1 x.2)))
  rw [← he]
  exact finite_wick_pairs D basis N a d cc

/-- The actual closure of the LITERAL conventional cylinder graph set is the closed derivative. -/
theorem closure_pairs : closure (ConventionalCylinderCore.pairs D) =
    ((GaussianDivergence.closedGradient D basis).graph : Set (NoiseL2 D × V)) := by
  apply le_antisymm
  · exact closure_minimal (ConventionalCylinderCore.pairs_subset D basis)
      (GaussianDivergence.isClosed D basis)
  · rw [← WickPolynomialCore.closure_polynomialGraph D basis]
    exact closure_mono (polynomial_subset_pairs D basis)

end BCCK.RawCylinderCore

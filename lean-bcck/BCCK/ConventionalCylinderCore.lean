module
public import BCCK.GaussianCylinderGradient
public import BCCK.WickPolynomialCore

/-! # Conventional companion smooth cylinders and the original closed derivative

The conventional companion class consists of ordinary smooth finite Gaussian
cylinders whose every finite word of coordinate partials has polynomial growth.
This is an explicit companion/cited-foundation definition, not an arXiv atom:
the supplied BCCK stochastic-integral paragraph cites Malliavin calculus but
does not itself define the smooth class. No book-byte attribution is made.

Actual ordinary derivative recursion puts normalized Wick cylinders in this
ALL-orders class. Their proved polynomial graph core and actual full smooth
cylinder membership sandwich the closure of the LINEAR SPAN of literal smooth
graph pairs. No literal-pair set linearity or new target core premise is assumed.
-/

@[expose] public section
open MeasureTheory
open scoped ContDiff BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.ConventionalCylinderCore
open CylinderPolynomialGrowth

/-- Ordinary ordered coordinate partial derivatives, with the empty word the function itself. -/
def partialWord {n : ℕ} : List (Fin n) → ((Fin n → ℝ) → ℝ) → (Fin n → ℝ) → ℝ
  | [], f => f
  | i :: is, f => partialWord is (fun z ↦ lineDeriv ℝ f z (Pi.single i 1))

/-- The conventional companion smooth class: every finite ordinary coordinate partial has growth. -/
def Smooth (n : ℕ) (f : (Fin n → ℝ) → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ w : List (Fin n), Growth (partialWord w f)

/-- Conventional all-orders growth includes the actual ordinary first-coordinate growth. -/
theorem first_growth {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : Smooth n f) (i : Fin n) :
    ∃ (C : ℝ) (k : ℕ), ∀ z, ‖lineDeriv ℝ f z (Pi.single i 1)‖ ≤ C * (1 + ‖z‖) ^ k := by
  obtain ⟨C, _, k, hb⟩ := hf.2 [i]
  exact ⟨C,k,hb⟩

/-- Every ordinary positive coordinate derivative of a constant is literally zero. -/
theorem partialWord_zero {n : ℕ} (w : List (Fin n)) :
    partialWord w (fun _ : Fin n → ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change partialWord w (fun z ↦ lineDeriv ℝ (fun _ : Fin n → ℝ ↦ (0 : ℝ)) z
      (Pi.single i 1)) = _
    have he : (fun z ↦ lineDeriv ℝ (fun _ : Fin n → ℝ ↦ (0 : ℝ)) z (Pi.single i 1)) =
        (fun _ ↦ 0) := by
      funext z
      exact ((hasFDerivAt_const (0 : ℝ) z).hasLineDerivAt (Pi.single i 1)).lineDeriv
    rw [he, ih]

/-- The literal one-coordinate normalized Wick cylinder. -/
def wick (v : ℝ) (m : ℕ) (z : Fin 1 → ℝ) : ℝ := PAM.WickPolynomial.coefficient (z 0) v m

/-- Actual ordinary coordinate differentiation lowers the normalized Wick degree. -/
theorem lineDeriv_wick (v : ℝ) (m : ℕ) (z : Fin 1 → ℝ) (i : Fin 1) :
    lineDeriv ℝ (wick v m) z (Pi.single i 1) =
      WickCylinderCalculus.derivativeCoefficient v m (z 0) := by
  let p : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have he := ((WickCylinderCalculus.hasFDerivAt_linear v m p z).hasLineDerivAt
    (Pi.single i 1)).lineDeriv
  change lineDeriv ℝ (fun z : Fin 1 → ℝ ↦ PAM.WickPolynomial.coefficient (z 0) v m)
    z (Pi.single i 1) = _
  simpa only [wick, p, smul_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same,
    Fin.fin_one_eq_zero i, smul_eq_mul, mul_one] using he

/-- Every ordinary coordinate derivative of every actual Wick degree has polynomial growth. -/
theorem partialWord_wick_growth (v : ℝ) (m : ℕ) (w : List (Fin 1)) :
    Growth (partialWord w (wick v m)) := by
  induction m generalizing w with
  | zero =>
    cases w with
    | nil =>
      exact WickCylinderCalculus.growth_linear v 0
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0)
    | cons i w =>
      change Growth (partialWord w (fun z ↦ lineDeriv ℝ (wick v 0) z (Pi.single i 1)))
      have he : (fun z ↦ lineDeriv ℝ (wick v 0) z (Pi.single i 1)) = fun _ ↦ 0 := by
        funext z
        exact lineDeriv_wick v 0 z i
      rw [he, partialWord_zero]
      exact constant 0
  | succ m ih =>
    cases w with
    | nil =>
      exact WickCylinderCalculus.growth_linear v (m + 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0)
    | cons i w =>
      change Growth (partialWord w (fun z ↦ lineDeriv ℝ (wick v (m + 1)) z (Pi.single i 1)))
      have he : (fun z ↦ lineDeriv ℝ (wick v (m + 1)) z (Pi.single i 1)) = wick v m := by
        funext z
        exact lineDeriv_wick v (m + 1) z i
      rw [he]
      exact ih w

/-- Normalized Wick cylinders belong to the genuine all-orders companion smooth class. -/
theorem smooth_wick (v : ℝ) (m : ℕ) : Smooth 1 (wick v m) := by
  refine ⟨(WickPolynomialGrowth.contDiff_coefficient v m).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff, ?_⟩
  exact partialWord_wick_growth v m

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "T" => TemporalNoise.Space H
local notation "V" => Lp T 2 P
open FiniteWienerPolynomials

/-- Literal conventional companion cylinder graph pairs on the ORIGINAL probability space. -/
def pairs : Set (NoiseL2 D × V) := {q | ∃ (n : ℕ) (a : Fin n → T) (f : (Fin n → ℝ) → ℝ),
  Smooth n f ∧ q.1.val =ᵐ[P] (fun sample ↦ f (GaussianCylinderFields.coordinates D n a sample)) ∧
    q.2 =ᵐ[P] (fun sample ↦ ∑ i, lineDeriv ℝ f
      (GaussianCylinderFields.coordinates D n a sample) (Pi.single i 1) • a i)}

/-- Finite ordinary companion-cylinder graph combinations. -/
def graph : Submodule ℝ (NoiseL2 D × V) := Submodule.span ℝ (pairs D)

/-- Every actual conventional companion cylinder has its ordinary derivative in the true graph. -/
theorem pairs_subset : pairs D ⊆ (GaussianDivergence.closedGradient D basis).graph := by
  rintro q ⟨n,a,f,hf,hF,hU⟩
  obtain ⟨F,hf',hg'⟩ := GaussianCylinderGradient.smooth_cylinder D basis n a f hf.1
    (hf.2 []) (first_growth hf)
  have hscalar : q.1 = F.val := Subtype.ext (Lp.ext (hF.trans hf'.symm))
  have hvector : q.2 = GaussianDivergence.closedGradient D basis F := Lp.ext (hU.trans hg'.symm)
  exact (LinearPMap.mem_graph_iff _).mpr ⟨F,hscalar.symm,hvector.symm⟩

/-- All finite conventional cylinder combinations lie in the actual closed gradient graph. -/
theorem graph_le : graph D ≤ (GaussianDivergence.closedGradient D basis).graph :=
  Submodule.span_le.mpr (pairs_subset D basis)

/-- Every original normalized Wick graph generator is an actual all-orders smooth cylinder. -/
theorem wick_pair (n : ℕ) (h : T) :
    WickPolynomialCore.gradePair D basis n (WickCylinderGradient.kernel n h) ∈ pairs D := by
  refine ⟨1, (fun _ ↦ h), wick (‖h‖ ^ 2) n, smooth_wick _ _, ?_, ?_⟩
  · simpa only [wick, GaussianCylinderFields.coordinates, WickPolynomialCore.gradePair,
      ContinuousLinearMap.prod_apply, WickCylinderGradient.value] using
      WickCylinderGradient.value_ae D basis n h
  · change gradeGradient D basis n (WickCylinderGradient.kernel n h) =ᵐ[P] _
    simp only [Fin.sum_univ_one, lineDeriv_wick]
    cases n with
    | zero =>
      change (0 : Lp T 2 P) =ᵐ[P] _
      filter_upwards [Lp.coeFn_zero T 2 P] with sample hs
      simpa only [WickCylinderCalculus.derivativeCoefficient, zero_smul, Pi.zero_apply] using hs
    | succ n =>
      rw [GaussianCylinderGradient.grade_kernel]
      filter_upwards [PAM.ScalarTensorLp.row_ae_eq P h (WickCylinderGradient.value D basis n h).val,
        WickCylinderGradient.value_ae D basis n h] with sample hr hv
      rw [hr,hv]
      rfl

/-- The actual proved Wick polynomial graph is contained in the conventional companion graph. -/
theorem polynomial_le : WickPolynomialCore.polynomialGraph D basis ≤ graph D := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨n,h⟩,rfl⟩
  exact Submodule.subset_span (wick_pair D basis n h)

/-- The SPAN of companion all-orders cylinder graph pairs closes to the actual derivative. -/
theorem closure_graph : (graph D).topologicalClosure =
    (GaussianDivergence.closedGradient D basis).graph := by
  apply le_antisymm
  · exact Submodule.topologicalClosure_minimal _ (graph_le D basis)
      (GaussianDivergence.isClosed D basis)
  · rw [← WickPolynomialCore.closure_polynomialGraph D basis]
    exact Submodule.topologicalClosure_mono (polynomial_le D basis)

end BCCK.ConventionalCylinderCore

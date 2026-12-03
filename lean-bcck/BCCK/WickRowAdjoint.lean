module
public import BCCK.GaussianProductStein
public import BCCK.WickCylinderCalculus
public import BCCK.GaussianCylinderFields
public import BCCK.WickCylinderGradient
public import BCCK.WickDiagonalDensity
public import BCCK.WienerDivergenceCreation

@[expose] public section
/-! # Literal original Wick-row adjoint formula

The actual original Gaussian product integration-by-parts identity and genuine
Wick totality identify the actual completed creation/adjoint row with its
literal original-W polynomial. No row-adjoint identity is assumed.
-/

open MeasureTheory
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.WickRowAdjoint
open CylinderPolynomialGrowth FiniteWienerPolynomials
variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Ω] {P : Measure Ω} (D : IsonormalData.Data H Ω P)
local notation "T" => TemporalNoise.Space H

/-- Genuine original source-noise L² membership constructs the literal finite-cylinder class. -/
theorem exists_class (n : ℕ) (h : Fin n → T) (f : (Fin n → ℝ) → ℝ)
    (hf : Continuous f) (hg : Growth f) :
    ∃ F : NoiseL2 D, F.val =ᵐ[P] (fun ω ↦ f (GaussianCylinderFields.coordinates D n h ω)) := by
  obtain ⟨C, _, k, hb⟩ := hg
  exact ⟨GaussianCylinderFields.scalar D n h f hf C k hb,
    GaussianCylinderFields.scalar_ae D n h f hf C k hb⟩

/-- An actual original source-noise class, constructed from proved Gaussian cylinder membership. -/
def literalClass (n : ℕ) (h : Fin n → T) (f : (Fin n → ℝ) → ℝ)
    (hf : Continuous f) (hg : Growth f) : NoiseL2 D :=
  (exists_class D n h f hf hg).choose

/-- The constructed original class retains its literal finite given-W representative. -/
theorem literalClass_ae (n : ℕ) (h : Fin n → T) (f : (Fin n → ℝ) → ℝ)
    (hf : Continuous f) (hg : Growth f) :
    (literalClass D n h f hf hg).val =ᵐ[P]
      (fun ω ↦ f (GaussianCylinderFields.coordinates D n h ω)) :=
  (exists_class D n h f hf hg).choose_spec

/-- The literal two-coordinate Gaussian-times-normalized-Wick polynomial. -/
def productFunction (v : ℝ) (n : ℕ) (z : Fin 2 → ℝ) : ℝ :=
  z 0 * PAM.WickPolynomial.coefficient (z 1) v n

/-- The literal formal-adjoint polynomial, before its actual adjoint identity is proved. -/
def deltaFunction (v : ℝ) (n : ℕ) (κ : ℝ) (z : Fin 2 → ℝ) : ℝ :=
  productFunction v n z + (-κ) * WickCylinderCalculus.derivativeCoefficient v n (z 1)

/-- Actual coefficient growth gives genuine Gaussian-product polynomial growth. -/
theorem growth_product (v : ℝ) (n : ℕ) : Growth (productFunction v n) := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have h0 := (identity (E := ℝ)).comp_linear p0
  have h1 := WickCylinderCalculus.growth_linear v n p1
  have he : productFunction v n =
      (fun z ↦ p0 z * PAM.WickPolynomial.coefficient (p1 z) v n) := by
    funext z
    rfl
  rw [he]
  exact h0.mul h1

/-- Actual product/derivative growth gives the literal formal-adjoint polynomial growth. -/
theorem growth_delta (v : ℝ) (n : ℕ) (κ : ℝ) : Growth (deltaFunction v n κ) := by
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have h1 := (WickCylinderCalculus.growth_derivativeCoefficient v n).comp_linear p1
  have h2 := (constant (E := Fin 2 → ℝ) (-κ)).mul h1
  have he : deltaFunction v n κ =
      (fun z ↦ productFunction v n z + (-κ) *
        WickCylinderCalculus.derivativeCoefficient v n (p1 z)) := by
    funext z
    rfl
  rw [he]
  exact (growth_product v n).add h2

/-- The exact literal Gaussian-times-Wick polynomial is continuous. -/
theorem continuous_product (v : ℝ) (n : ℕ) : Continuous (productFunction v n) :=
  (continuous_apply 0).mul ((WickPolynomialGrowth.contDiff_coefficient v n).continuous.comp
    (continuous_apply 1))

/-- The exact literal formal-adjoint polynomial is continuous. -/
theorem continuous_delta (v : ℝ) (n : ℕ) (κ : ℝ) : Continuous (deltaFunction v n κ) :=
  (continuous_product v n).add (continuous_const.mul
    ((WickCylinderCalculus.continuous_derivativeCoefficient v n).comp (continuous_apply 1)))

/-- The unchanged original finite direction pair, allowing repeated and zero directions. -/
def pair (h k : T) : Fin 2 → T := Fin.cons h (fun _ ↦ k)

/-- The actual original source-noise class of the literal formal-adjoint polynomial. -/
def value (h k : T) (n : ℕ) : NoiseL2 D :=
  literalClass D 2 (pair h k) (deltaFunction (‖k‖ ^ 2) n (inner ℝ h k))
    (continuous_delta _ _ _) (growth_delta _ _ _)

/-- The constructed class retains its literal original polynomial representative,
including degree zero. -/
theorem value_ae (h k : T) (n : ℕ) :
    (value D h k n).val =ᵐ[P] (fun ω ↦ D.W h ω *
      PAM.WickPolynomial.coefficient (D.W k ω) (‖k‖ ^ 2) n -
      inner ℝ h k * WickCylinderCalculus.derivativeCoefficient (‖k‖ ^ 2) n (D.W k ω)) := by
  have he := literalClass_ae D 2 (pair h k)
    (deltaFunction (‖k‖ ^ 2) n (inner ℝ h k)) (continuous_delta _ _ _) (growth_delta _ _ _)
  simpa only [value, GaussianCylinderFields.coordinates, pair, Fin.cons_zero, Fin.cons_one,
    deltaFunction, productFunction, neg_mul, sub_eq_add_neg] using he

/-- Actual Gaussian laws derive original L² from genuine finite-coordinate polynomial growth. -/
theorem memLp_from_growth (n : ℕ) (h : Fin n → T) (f : (Fin n → ℝ) → ℝ)
    (hf : Continuous f) (hg : Growth f) :
    MemLp (fun ω ↦ f (GaussianCylinderFields.coordinates D n h ω)) 2 P := by
  obtain ⟨C, _, k, hb⟩ := hg
  exact GaussianCylinderFields.memLp_scalar D n h f hf C k hb

/-- Every literal normalized Wick coefficient of ORIGINAL W genuinely belongs to original L². -/
theorem memLp_coefficient (k : T) (n : ℕ) :
    MemLp (fun ω ↦ PAM.WickPolynomial.coefficient (D.W k ω) (‖k‖ ^ 2) n) 2 P :=
  GaussianPolynomialLp.memLp_two_of_gaussianLaw _ (D.gaussian.hasGaussianLaw_eval k)
    _ (WickPolynomialGrowth.contDiff_coefficient _ _).continuous
    (WickPolynomialGrowth.constant (‖k‖ ^ 2) n) n
    (fun x ↦ WickPolynomialGrowth.norm_coefficient_le _ x _)

/-- Every literal ordinary Wick derivative of ORIGINAL W genuinely belongs to original L². -/
theorem memLp_derivative (k : T) (n : ℕ) :
    MemLp (fun ω ↦ WickCylinderCalculus.derivativeCoefficient (‖k‖ ^ 2) n (D.W k ω)) 2 P := by
  obtain ⟨C, _, j, hb⟩ := WickCylinderCalculus.growth_derivativeCoefficient (‖k‖ ^ 2) n
  exact GaussianPolynomialLp.memLp_two_of_gaussianLaw _ (D.gaussian.hasGaussianLaw_eval k)
    _ (WickCylinderCalculus.continuous_derivativeCoefficient _ _) C j hb

/-- The actual ORIGINAL Gaussian-times-Wick product genuinely belongs to L². -/
theorem memLp_noise_coefficient (h k : T) (n : ℕ) :
    MemLp (fun ω ↦ D.W h ω * PAM.WickPolynomial.coefficient (D.W k ω) (‖k‖ ^ 2) n) 2 P := by
  have he := memLp_from_growth D 2 (pair h k) (productFunction (‖k‖ ^ 2) n)
    (continuous_product _ _) (growth_product _ _)
  simpa only [productFunction, GaussianCylinderFields.coordinates, pair,
    Fin.cons_zero, Fin.cons_one] using he

/-- The actual three-direction family used for the original Gaussian product test. -/
def triple (h k l : T) : Fin 3 → T := Fin.cons h (Fin.cons k (fun _ ↦ l))
omit [InnerProductSpace ℝ H] in
/-- Literal finite original direction coordinate. -/
@[simp] theorem triple_zero (h k l : T) : triple h k l 0 = h := rfl
omit [InnerProductSpace ℝ H] in
/-- Literal finite original direction coordinate. -/
@[simp] theorem triple_one (h k l : T) : triple h k l 1 = k := rfl
omit [InnerProductSpace ℝ H] in
/-- Literal finite original direction coordinate. -/
@[simp] theorem triple_two (h k l : T) : triple h k l 2 = l := rfl

/-- Genuine original product integration by parts for ALL row/test directions and EVERY degree. -/
theorem product_stein (h k l : T) (n m : ℕ) :
    (∫ ω, D.W h ω * (PAM.WickPolynomial.coefficient (D.W l ω) (‖l‖ ^ 2) m *
      PAM.WickPolynomial.coefficient (D.W k ω) (‖k‖ ^ 2) n) ∂P) =
      ∫ ω, PAM.WickPolynomial.coefficient (D.W k ω) (‖k‖ ^ 2) n *
          (WickCylinderCalculus.derivativeCoefficient (‖l‖ ^ 2) m (D.W l ω) * inner ℝ l h) +
        PAM.WickPolynomial.coefficient (D.W l ω) (‖l‖ ^ 2) m *
          (WickCylinderCalculus.derivativeCoefficient (‖k‖ ^ 2) n (D.W k ω) * inner ℝ k h) ∂P := by
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  let f := fun z ↦ PAM.WickPolynomial.coefficient (p2 z) (‖l‖ ^ 2) m
  let g := fun z ↦ PAM.WickPolynomial.coefficient (p1 z) (‖k‖ ^ 2) n
  let Lf := fun z ↦ WickCylinderCalculus.derivativeCoefficient (‖l‖ ^ 2) m (p2 z) • p2
  let Lg := fun z ↦ WickCylinderCalculus.derivativeCoefficient (‖k‖ ^ 2) n (p1 z) • p1
  have he := GaussianProductStein.integral_noise_mul_product D 2 (triple h k l) f g Lf Lg
    (WickCylinderCalculus.hasFDerivAt_linear _ _ _) (WickCylinderCalculus.hasFDerivAt_linear _ _ _)
    (WickCylinderCalculus.continuous_derivative_linear _ _ _)
    (WickCylinderCalculus.continuous_derivative_linear _ _ _)
    (WickCylinderCalculus.growth_linear _ _ _) (WickCylinderCalculus.growth_linear _ _ _)
    (WickCylinderCalculus.growth_derivative_linear _ _ _)
    (WickCylinderCalculus.growth_derivative_linear _ _ _) (0 : Fin 3)
  simpa only [f, g, Lf, Lg, p1, p2, ContinuousLinearMap.proj_apply, smul_apply, smul_eq_mul,
    triple_zero, triple_one, triple_two] using he

/-- Actual L² integrabilities justify every subtraction and sum in the literal row pairing. -/
theorem raw_pairing (h k l : T) (n m : ℕ) :
    (∫ ω, (D.W h ω * PAM.WickPolynomial.coefficient (D.W k ω) (‖k‖ ^ 2) n -
      inner ℝ h k * WickCylinderCalculus.derivativeCoefficient (‖k‖ ^ 2) n (D.W k ω)) *
        PAM.WickPolynomial.coefficient (D.W l ω) (‖l‖ ^ 2) m ∂P) =
      ∫ ω, PAM.WickPolynomial.coefficient (D.W k ω) (‖k‖ ^ 2) n *
        WickCylinderCalculus.derivativeCoefficient (‖l‖ ^ 2) m (D.W l ω) * inner ℝ h l ∂P := by
  let F := fun ω ↦ PAM.WickPolynomial.coefficient (D.W l ω) (‖l‖ ^ 2) m
  let G := fun ω ↦ PAM.WickPolynomial.coefficient (D.W k ω) (‖k‖ ^ 2) n
  let dF := fun ω ↦ WickCylinderCalculus.derivativeCoefficient (‖l‖ ^ 2) m (D.W l ω)
  let dG := fun ω ↦ WickCylinderCalculus.derivativeCoefficient (‖k‖ ^ 2) n (D.W k ω)
  let A := fun ω ↦ (D.W h ω * G ω) * F ω
  let B := fun ω ↦ (inner ℝ h k * dG ω) * F ω
  let C := fun ω ↦ G ω * dF ω * inner ℝ h l
  have hA : Integrable A P := (memLp_noise_coefficient D h k n).integrable_mul
    (memLp_coefficient D l m)
  have hB : Integrable B P := ((memLp_derivative D k n).const_mul (inner ℝ h k)).integrable_mul
    (memLp_coefficient D l m)
  have hC : Integrable C P := ((memLp_coefficient D k n).integrable_mul
    (memLp_derivative D l m)).mul_const (inner ℝ h l)
  have hs := product_stein D h k l n m
  have hlhs : (fun ω ↦ D.W h ω * (F ω * G ω)) = A := by funext ω; dsimp [A]; ring
  have hrhs : (fun ω ↦ G ω * (dF ω * inner ℝ l h) +
      F ω * (dG ω * inner ℝ k h)) = (fun ω ↦ C ω + B ω) := by
    funext ω
    dsimp [B, C]
    rw [real_inner_comm l h, real_inner_comm k h]
    ring
  change (∫ ω, D.W h ω * (F ω * G ω) ∂P) =
    ∫ ω, G ω * (dF ω * inner ℝ l h) + F ω * (dG ω * inner ℝ k h) ∂P at hs
  rw [hlhs, hrhs, integral_add hC hB] at hs
  calc
    _ = ∫ ω, A ω - B ω ∂P := by
      apply integral_congr_ae
      filter_upwards [] with ω
      dsimp [A, B, F, G, dG]
      ring
    _ = (∫ ω, A ω ∂P) - ∫ ω, B ω ∂P := integral_sub hA hB
    _ = ∫ ω, C ω ∂P := by rw [hs]; ring

variable [CompleteSpace H] [P.IsComplete]
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

/-- The actual closed gradient of every original normalized Wick class is its
ordinary derivative. -/
theorem gradient_value_all_ae (m : ℕ) (l : T) :
    GaussianDivergence.closedGradient D basis
      ⟨WickCylinderGradient.value D basis m l, WickCylinderGradient.mem_domain D basis m l⟩ =ᵐ[P]
        (fun ω ↦ WickCylinderCalculus.derivativeCoefficient (‖l‖ ^ 2) m (D.W l ω) • l) := by
  cases m with
  | zero =>
    rw [WickCylinderGradient.gradient_value_zero]
    filter_upwards [Lp.coeFn_zero T 2 P] with ω hω
    simpa only [WickCylinderCalculus.derivativeCoefficient, zero_smul, Pi.zero_apply] using hω
  | succ m =>
    simpa only [WickCylinderCalculus.derivativeCoefficient,
      WickPolynomialDerivative.deriv_coefficient] using
      WickCylinderGradient.gradient_value_ae D basis m l

/-- The literal formal-adjoint class has its genuinely derived original Wick test pairings. -/
theorem inner_value_wick (h k l : T) (n m : ℕ) :
    inner ℝ (value D h k n) (WickCylinderGradient.value D basis m l) =
      ∫ ω, PAM.WickPolynomial.coefficient (D.W k ω) (‖k‖ ^ 2) n *
        WickCylinderCalculus.derivativeCoefficient (‖l‖ ^ 2) m (D.W l ω) * inner ℝ h l ∂P := by
  change inner ℝ (value D h k n).val (WickCylinderGradient.value D basis m l).val = _
  rw [PAM.L2Pairing.inner_eq_integral_mul]
  exact (integral_congr_ae ((value_ae D h k n).mul
    (WickCylinderGradient.value_ae D basis m l))).trans (raw_pairing D h k l n m)

/-- The actual Hilbert row/closed-gradient inner product retains the literal
original polynomial pairing. -/
theorem inner_row_gradient_wick (h k l : T) (n m : ℕ) :
    inner ℝ (PAM.ScalarTensorLp.row P h (WickCylinderGradient.value D basis n k).val)
      (GaussianDivergence.closedGradient D basis
        ⟨WickCylinderGradient.value D basis m l, WickCylinderGradient.mem_domain D basis m l⟩) =
      ∫ ω, PAM.WickPolynomial.coefficient (D.W k ω) (‖k‖ ^ 2) n *
        WickCylinderCalculus.derivativeCoefficient (‖l‖ ^ 2) m (D.W l ω) * inner ℝ h l ∂P := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [PAM.ScalarTensorLp.row_ae_eq P h (WickCylinderGradient.value D basis n k).val,
    WickCylinderGradient.value_ae D basis n k, gradient_value_all_ae D basis m l] with ω hr hg hf
  rw [hr, hg, hf, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Actual adjoint duality gives the SAME pairing for genuine completed original creation. -/
theorem inner_creation_wick (h k l : T) (n m : ℕ) :
    inner ℝ (WienerDivergenceCreation.creation D basis n h (WickCylinderGradient.kernel n k))
      (WickCylinderGradient.value D basis m l) =
      ∫ ω, PAM.WickPolynomial.coefficient (D.W k ω) (‖k‖ ^ 2) n *
        WickCylinderCalculus.derivativeCoefficient (‖l‖ ^ 2) m (D.W l ω) * inner ℝ h l ∂P := by
  obtain ⟨hu, he⟩ := WienerDivergenceCreation.divergence_row D basis n h
    (WickCylinderGradient.kernel n k)
  have hd := GaussianDivergence.duality D basis ⟨_, hu⟩
    ⟨WickCylinderGradient.value D basis m l, WickCylinderGradient.mem_domain D basis m l⟩
  rw [he] at hd
  exact hd.trans (inner_row_gradient_wick D basis h k l n m)

/-- Original Wick totality proves equality with ACTUAL completed creation,
without a target identity premise. -/
theorem value_eq_creation (h k : T) (n : ℕ) :
    value D h k n =
      WienerDivergenceCreation.creation D basis n h (WickCylinderGradient.kernel n k) := by
  apply sub_eq_zero.mp
  apply WickDiagonalDensity.eq_zero_of_inner_values D basis
  intro m l
  rw [inner_sub_left, inner_value_wick D basis h k l n m,
    inner_creation_wick D basis h k l n m, sub_self]

/-- ACTUAL original creation retains the literal Gaussian product minus ordinary derivative term. -/
theorem creation_ae (h k : T) (n : ℕ) :
    (WienerDivergenceCreation.creation D basis n h (WickCylinderGradient.kernel n k)).val =ᵐ[P]
      (fun ω ↦ D.W h ω * PAM.WickPolynomial.coefficient (D.W k ω) (‖k‖ ^ 2) n -
        inner ℝ h k * WickCylinderCalculus.derivativeCoefficient (‖k‖ ^ 2) n (D.W k ω)) := by
  rw [← value_eq_creation]
  exact value_ae D h k n

/-- The ACTUAL constructed original adjoint on every normalized Wick row has the literal
ordinary Gaussian integration-by-parts representative, including constant degree zero. -/
theorem divergence_row_ae (h k : T) (n : ℕ) :
    ∃ hu : PAM.ScalarTensorLp.row P h (WickCylinderGradient.value D basis n k).val ∈
        (GaussianDivergence.divergence D basis).domain,
      GaussianDivergence.divergence D basis
        ⟨PAM.ScalarTensorLp.row P h (WickCylinderGradient.value D basis n k).val, hu⟩ =ᵐ[P]
          (fun ω ↦ D.W h ω * PAM.WickPolynomial.coefficient (D.W k ω) (‖k‖ ^ 2) n -
            inner ℝ h k * WickCylinderCalculus.derivativeCoefficient (‖k‖ ^ 2) n (D.W k ω)) := by
  let q := PAM.ScalarTensorLp.row P h
    (HilbertWienerTransport.integral D basis n (WickCylinderGradient.kernel n k))
  change ∃ hu : q ∈ (GaussianDivergence.divergence D basis).domain,
    (GaussianDivergence.divergence D basis ⟨q, hu⟩).val =ᵐ[P] _
  obtain ⟨hu, he⟩ := WienerDivergenceCreation.divergence_row D basis n h
    (WickCylinderGradient.kernel n k)
  refine ⟨hu, ?_⟩
  rw [he]
  exact creation_ae D basis h k n

end BCCK.WickRowAdjoint

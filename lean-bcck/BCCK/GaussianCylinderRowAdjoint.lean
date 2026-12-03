module
public import BCCK.WickRowAdjoint

/-! # Ordinary original cylinders against every genuine Wick row

Ordinary Fréchet calculus and actual original Gaussian product Stein prove
literal cylinder pairings against all row directions and Wick orders. The
already proved actual row-adjoint identity then gives true creation pairings.
No closed-gradient membership or target pairing is an input. These pairings
are groundwork for, not a substitute for, the full smooth-cylinder bridge.
-/

@[expose] public section
open MeasureTheory
open scoped BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.GaussianCylinderRowAdjoint
open CylinderPolynomialGrowth
variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace Ω] {P : Measure Ω} (D : IsonormalData.Data H Ω P)
local notation "T" => TemporalNoise.Space H

/-- The ordinary finite derivative pairing, including the empty coordinate family. -/
theorem gradientMap_inner (n : ℕ) (a : Fin n → T) (L : (Fin n → ℝ) →L[ℝ] ℝ) (h : T) :
    inner ℝ (GaussianCylinderFields.gradientMap n a L) h =
      L (fun j ↦ inner ℝ (a j) h) := by
  rw [GaussianCylinderFields.gradientMap_apply, sum_inner]
  simp only [real_inner_smul_left]
  conv_rhs => rw [pi_eq_sum_univ' (fun j ↦ inner ℝ (a j) h)]
  simp only [map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Forget the two literal row coordinates before applying an ordinary source cylinder. -/
def tail (n : ℕ) : (Fin (n + 2) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi (fun j ↦ ContinuousLinearMap.proj j.succ.succ)

/-- The unchanged original finite family, with both arbitrary row directions prepended. -/
def directions (n : ℕ) (h k : T) (a : Fin n → T) : Fin (n + 2) → T :=
  Fin.cons h (Fin.cons k a)

/-- Product Stein applied to the ordinary cylinder and an arbitrary Wick row. -/
theorem product_stein (n : ℕ) (a : Fin n → T) (h k : T) (m : ℕ)
    (f : (Fin n → ℝ) → ℝ) (L : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ)
    (hf : ∀ z, HasFDerivAt f (L z) z) (hL : Continuous L)
    (hfb : Growth f) (hLb : Growth L) :
    (∫ ω, D.W h ω * (f (GaussianCylinderFields.coordinates D n a ω) *
      PAM.WickPolynomial.coefficient (D.W k ω) (‖k‖ ^ 2) m) ∂P) =
      ∫ ω, PAM.WickPolynomial.coefficient (D.W k ω) (‖k‖ ^ 2) m *
        L (GaussianCylinderFields.coordinates D n a ω) (fun j ↦ inner ℝ (a j) h) +
        f (GaussianCylinderFields.coordinates D n a ω) *
          (WickCylinderCalculus.derivativeCoefficient (‖k‖ ^ 2) m (D.W k ω) *
            inner ℝ k h) ∂P := by
  let p : (Fin (n + 2) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let ff := fun z ↦ f (tail n z)
  let LL := fun z ↦ (L (tail n z)).comp (tail n)
  let g := fun z ↦ PAM.WickPolynomial.coefficient (p z) (‖k‖ ^ 2) m
  let M := fun z ↦ WickCylinderCalculus.derivativeCoefficient (‖k‖ ^ 2) m (p z) • p
  have hd z : HasFDerivAt ff (LL z) z := (hf _).comp z (tail n).hasFDerivAt
  have hLL : Continuous LL :=
    (hL.comp (tail n).continuous).clm_comp continuous_const
  have hgLL : Growth LL := ((hLb.comp_linear (tail n)).map
    ((ContinuousLinearMap.compL ℝ (Fin (n + 2) → ℝ) (Fin n → ℝ) ℝ).flip (tail n)))
  have he := GaussianProductStein.integral_noise_mul_product D (n + 1)
    (directions n h k a) ff g LL M hd
    (WickCylinderCalculus.hasFDerivAt_linear _ _ _) hLL
    (WickCylinderCalculus.continuous_derivative_linear _ _ _) (hfb.comp_linear (tail n))
    (WickCylinderCalculus.growth_linear _ _ _) hgLL
    (WickCylinderCalculus.growth_derivative_linear _ _ _) (0 : Fin (n + 2))
  change (∫ ω, D.W h ω * (f (fun j ↦ D.W (a j) ω) *
    PAM.WickPolynomial.coefficient (D.W k ω) (‖k‖ ^ 2) m) ∂P) =
    ∫ ω, PAM.WickPolynomial.coefficient (D.W k ω) (‖k‖ ^ 2) m *
      L (fun j ↦ D.W (a j) ω) (fun j ↦ inner ℝ (a j) h) +
      f (fun j ↦ D.W (a j) ω) *
        (WickCylinderCalculus.derivativeCoefficient (‖k‖ ^ 2) m (D.W k ω) * inner ℝ k h) ∂P
  simpa only [ff, LL, g, M, p, tail, directions, ContinuousLinearMap.pi_apply,
    ContinuousLinearMap.coe_pi',
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply,
    Fin.cons_zero, Fin.cons_one, Fin.cons_succ, smul_apply, smul_eq_mul,
    GaussianCylinderFields.coordinates] using he

/-- Every ordinary derivative pairing with an arbitrary fixed direction is genuinely L². -/
theorem memLp_derivative_pairing (n : ℕ) (a : Fin n → T) (h : T)
    (L : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ)
    (hL : Continuous L) (hLb : Growth L) :
    MemLp (fun ω ↦ L (GaussianCylinderFields.coordinates D n a ω)
      (fun j ↦ inner ℝ (a j) h)) 2 P := by
  let p := ContinuousLinearMap.apply ℝ ℝ (fun j ↦ inner ℝ (a j) h)
  exact WickRowAdjoint.memLp_from_growth D n a (fun z ↦ p (L z))
    (p.continuous.comp hL) (hLb.map p)

/-- Actual L² integrability justifies the literal ordinary-cylinder row adjoint pairing. -/
theorem raw_pairing (n : ℕ) (a : Fin n → T) (h k : T) (m : ℕ)
    (f : (Fin n → ℝ) → ℝ) (L : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ)
    (hf : ∀ z, HasFDerivAt f (L z) z) (hL : Continuous L)
    (hfb : Growth f) (hLb : Growth L) :
    (∫ ω, (D.W h ω * PAM.WickPolynomial.coefficient (D.W k ω) (‖k‖ ^ 2) m -
      inner ℝ h k * WickCylinderCalculus.derivativeCoefficient (‖k‖ ^ 2) m (D.W k ω)) *
        f (GaussianCylinderFields.coordinates D n a ω) ∂P) =
      ∫ ω, PAM.WickPolynomial.coefficient (D.W k ω) (‖k‖ ^ 2) m *
        inner ℝ (GaussianCylinderFields.gradientMap n a
          (L (GaussianCylinderFields.coordinates D n a ω))) h ∂P := by
  let F := fun ω ↦ f (GaussianCylinderFields.coordinates D n a ω)
  let G := fun ω ↦ PAM.WickPolynomial.coefficient (D.W k ω) (‖k‖ ^ 2) m
  let dF := fun ω ↦ L (GaussianCylinderFields.coordinates D n a ω)
    (fun j ↦ inner ℝ (a j) h)
  let dG := fun ω ↦ WickCylinderCalculus.derivativeCoefficient (‖k‖ ^ 2) m (D.W k ω)
  let A := fun ω ↦ (D.W h ω * G ω) * F ω
  let B := fun ω ↦ (inner ℝ h k * dG ω) * F ω
  let C := fun ω ↦ G ω * dF ω
  have hfc : Continuous f := continuous_iff_continuousAt.mpr (fun z ↦ (hf z).continuousAt)
  have hF : MemLp F 2 P := WickRowAdjoint.memLp_from_growth D n a f hfc hfb
  have hA : Integrable A P := (WickRowAdjoint.memLp_noise_coefficient D h k m).integrable_mul hF
  have hB : Integrable B P :=
    ((WickRowAdjoint.memLp_derivative D k m).const_mul (inner ℝ h k)).integrable_mul hF
  have hC : Integrable C P := (WickRowAdjoint.memLp_coefficient D k m).integrable_mul
    (memLp_derivative_pairing D n a h L hL hLb)
  have hs := product_stein D n a h k m f L hf hL hfb hLb
  have hlhs : (fun ω ↦ D.W h ω * (F ω * G ω)) = A := by funext ω; dsimp [A]; ring
  have hrhs : (fun ω ↦ G ω * dF ω + F ω * (dG ω * inner ℝ k h)) =
      (fun ω ↦ C ω + B ω) := by
    funext ω
    dsimp [B, C]
    rw [real_inner_comm k h]
    ring
  change (∫ ω, D.W h ω * (F ω * G ω) ∂P) =
    ∫ ω, G ω * dF ω + F ω * (dG ω * inner ℝ k h) ∂P at hs
  rw [hlhs, hrhs, integral_add hC hB] at hs
  calc
    _ = ∫ ω, A ω - B ω ∂P := by
      apply integral_congr_ae
      filter_upwards [] with ω
      dsimp [A, B, F, G, dG]
      ring
    _ = (∫ ω, A ω ∂P) - ∫ ω, B ω ∂P := integral_sub hA hB
    _ = ∫ ω, C ω ∂P := by rw [hs]; ring
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with ω
      rw [gradientMap_inner]

variable [CompleteSpace H] [P.IsComplete]
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

/-- Genuine ordinary cylinder calculus pairs with the ACTUAL row creation on original Ω/P. -/
theorem inner_creation_cylinder (n : ℕ) (a : Fin n → T) (h k : T) (m : ℕ)
    (f : (Fin n → ℝ) → ℝ) (L : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ)
    (hf : ∀ z, HasFDerivAt f (L z) z) (hL : Continuous L)
    (hfb : Growth f) (hLb : Growth L)
    (F : FiniteWienerPolynomials.NoiseL2 D) (U : Lp T 2 P)
    (hF : F.val =ᵐ[P] (fun ω ↦ f (GaussianCylinderFields.coordinates D n a ω)))
    (hU : U =ᵐ[P] (fun ω ↦ GaussianCylinderFields.gradientMap n a
      (L (GaussianCylinderFields.coordinates D n a ω)))) :
    inner ℝ (WienerDivergenceCreation.creation D basis m h (WickCylinderGradient.kernel m k)) F =
      inner ℝ (PAM.ScalarTensorLp.row P h (WickCylinderGradient.value D basis m k).val) U := by
  change inner ℝ (WienerDivergenceCreation.creation D basis m h
    (WickCylinderGradient.kernel m k)).val F.val = _
  rw [PAM.L2Pairing.inner_eq_integral_mul, L2.inner_def]
  calc
    _ = ∫ ω, (D.W h ω * PAM.WickPolynomial.coefficient (D.W k ω) (‖k‖ ^ 2) m -
        inner ℝ h k * WickCylinderCalculus.derivativeCoefficient (‖k‖ ^ 2) m (D.W k ω)) *
          f (GaussianCylinderFields.coordinates D n a ω) ∂P :=
      integral_congr_ae ((WickRowAdjoint.creation_ae D basis h k m).mul hF)
    _ = ∫ ω, PAM.WickPolynomial.coefficient (D.W k ω) (‖k‖ ^ 2) m *
        inner ℝ (GaussianCylinderFields.gradientMap n a
          (L (GaussianCylinderFields.coordinates D n a ω))) h ∂P :=
      raw_pairing D n a h k m f L hf hL hfb hLb
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [PAM.ScalarTensorLp.row_ae_eq P h
        (WickCylinderGradient.value D basis m k).val,
        WickCylinderGradient.value_ae D basis m k, hU] with ω hr hg hu
      rw [hr, hg, hu, real_inner_smul_left, real_inner_comm h]

/-- The actual original cylinder and constructed derivative field satisfy ALL Wick-row tests. -/
theorem inner_source_fields (n : ℕ) (a : Fin n → T) (h k : T) (m : ℕ)
    (f : (Fin n → ℝ) → ℝ) (L : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ)
    (hf : ∀ z, HasFDerivAt f (L z) z) (hL : Continuous L)
    (C C' : ℝ) (j j' : ℕ)
    (hb : ∀ z, ‖f z‖ ≤ C * (1 + ‖z‖) ^ j)
    (hb' : ∀ z, ‖L z‖ ≤ C' * (1 + ‖z‖) ^ j') :
    inner ℝ (WienerDivergenceCreation.creation D basis m h (WickCylinderGradient.kernel m k))
      (GaussianCylinderFields.scalar D n a f
        (continuous_iff_continuousAt.mpr (fun z ↦ (hf z).continuousAt)) C j hb) =
      inner ℝ (PAM.ScalarTensorLp.row P h (WickCylinderGradient.value D basis m k).val)
        (GaussianCylinderFields.vector D n a L hL C' j' hb').val := by
  apply inner_creation_cylinder D basis n a h k m f L hf hL
    (of_bound f C j hb) (of_bound L C' j' hb')
  · exact GaussianCylinderFields.scalar_ae D n a f _ C j hb
  · exact (GaussianCylinderFields.vector_ae D n a L hL C' j' hb').mono
      (fun ω he ↦ he.trans (GaussianCylinderFields.gradientMap_apply n a _).symm)

end BCCK.GaussianCylinderRowAdjoint

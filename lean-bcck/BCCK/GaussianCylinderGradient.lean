module
public import BCCK.GaussianCylinderRowAdjoint
public import BCCK.GaussianGradientDomain
public import BCCK.GaussianGradientNoiseMeasurability
public import BCCK.WienerCreationSymmetry
public import BCCK.GaussianCylinderGrowth

/-! # Ordinary smooth cylinders have the genuine closed original gradient

Actual Wick-row integration by parts, diagonal tensor density, coefficient
covariance and finite Bessel bounds derive the weighted domain criterion.
ALL row tests and genuine source-vector totality then identify the full
ordinary derivative, rather than only its projection onto gradient images.
No derivative-domain, source-noise completeness or target pairing is assumed.
The separate full conventional smooth-cylinder GRAPH CORE join remains open.
-/

@[expose] public section
open MeasureTheory UniformSpace Set
open scoped Topology BigOperators TensorProduct ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace BCCK.GaussianCylinderGradient
open FiniteWienerPolynomials
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))
local notation "T" => TemporalNoise.Space H
local notation "c" => GaussianChaosCoefficients.coefficient D basis
local notation "A" => gradeGradient D basis
local instance noise_fact : Fact (GivenNoiseSigma.sourceSigma D ≤ ‹MeasurableSpace Ω›) :=
  ⟨GivenNoiseSigma.sourceSigma_le D⟩

/-- Every original scalar coefficient retains its actual covariance pairing. -/
theorem inner_coefficient (F : NoiseL2 D) (n : ℕ) (g : HilbertWienerTransport.Kernel H n) :
    inner ℝ F (gradeIntegral D basis n g) =
      (n.factorial : ℝ) * inner ℝ (c n F) g := by
  classical
  have hs := (innerSL ℝ (gradeIntegral D basis n g)).hasSum
    (GaussianGradientDomain.hasSum_noise D basis F)
  have he : (∑' m, inner ℝ (gradeIntegral D basis n g)
      (gradeIntegral D basis m (c m F))) =
        inner ℝ (gradeIntegral D basis n g) (gradeIntegral D basis n (c n F)) := by
    apply tsum_eq_single n
    intro m hmn
    exact HilbertWienerTransport.inner_integral_of_ne D basis n m (Ne.symm hmn) g (c m F)
  have hh := hs.tsum_eq.symm.trans he
  change inner ℝ (gradeIntegral D basis n g) F = _ at hh
  rw [real_inner_comm] at hh
  rw [hh]
  exact (HilbertWienerTransport.inner_integral D basis n g (c n F)).trans
    (congrArg (fun z ↦ (n.factorial : ℝ) * z) (real_inner_comm _ _))

/-- The actual normalized diagonal row creation raises degree with exactly its source factor. -/
theorem creation_diagonal (n : ℕ) (h : T) :
    WienerDivergenceCreation.creation D basis n h (WickCylinderGradient.kernel n h) =
      (n + 1 : ℝ) • WickCylinderGradient.value D basis (n + 1) h := by
  let diag := PAM.WienerDiagonalTensor.diagonal T
  have hp : WienerDivergenceCreation.prepend (H := H) n h (diag n h).val =
      (diag (n + 1) h).val := by
    rw [PAM.WienerDiagonalTensor.val_diagonal, PAM.WienerDiagonalTensor.val_diagonal,
      WienerCreationSymmetry.prepend_pure]
    congr 1
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  have hs : WienerDivergenceCreation.prepend (H := H) n h
      ((WickCylinderGradient.kernel n h).val) =
        (n.factorial : ℝ)⁻¹ • (diag (n + 1) h).val := by
    change (WienerTailSymmetry.split T n).symm
      (↑(h ⊗ₜ[ℝ] ((n.factorial : ℝ)⁻¹ • (diag n h).val))) = _
    rw [TensorProduct.tmul_smul, Completion.coe_smul, map_smul]
    exact congrArg ((n.factorial : ℝ)⁻¹ • ·) hp
  change gradeIntegral D basis (n + 1)
    (HilbertSymmetrization.projection T (n + 1) _) = _
  rw [hs, map_smul]
  have hd : HilbertSymmetrization.projection T (n + 1) (diag (n + 1) h).val =
      diag (n + 1) h := HilbertSymmetrization.projection_symmetric T _ _
  rw [hd, map_smul]
  change (n.factorial : ℝ)⁻¹ • gradeIntegral D basis (n + 1) (diag (n + 1) h) =
    (n + 1 : ℝ) • gradeIntegral D basis (n + 1)
      (((n + 1).factorial : ℝ)⁻¹ • diag (n + 1) h)
  rw [map_smul, smul_smul]
  congr 1
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

/-- The actual normalized positive-degree gradient is its genuine preceding Wick row. -/
theorem grade_kernel (n : ℕ) (h : T) :
    A (n + 1) (WickCylinderGradient.kernel (n + 1) h) =
      PAM.ScalarTensorLp.row P h (WickCylinderGradient.value D basis n h).val := by
  let a := DirectSum.lof ℝ ℕ (fun j ↦ ↥(HilbertWienerTransport.Kernel H j)) (n + 1)
    (WickCylinderGradient.kernel (n + 1) h)
  have he := GaussianDivergence.closedGradient_integral D basis a
  have hv : integral D basis a = WickCylinderGradient.value D basis (n + 1) h :=
    integral_lof D basis _ _
  have hg : gradient D basis a = A (n + 1) (WickCylinderGradient.kernel (n + 1) h) := by
    simp only [a, gradient, DirectSum.toModule_lof]
    rfl
  have he' : GaussianDivergence.closedGradient D basis
      ⟨WickCylinderGradient.value D basis (n + 1) h,
        WickCylinderGradient.mem_domain D basis _ h⟩ =
      A (n + 1) (WickCylinderGradient.kernel (n + 1) h) := by
    calc
      _ = GaussianDivergence.closedGradient D basis
          ⟨integral D basis a, GaussianDivergence.integral_mem_domain D basis a⟩ := by
        congr 1
        exact Subtype.ext hv.symm
      _ = _ := he.trans hg
  exact he'.symm.trans (WickCylinderGradient.gradient_value D basis n h)

/-- ALL actual Wick-row tests imply the actual graded Gaussian integration-by-parts relation. -/
theorem inner_grade_of_row_tests (F : NoiseL2 D) (U : Lp T 2 P)
    (ht : ∀ (h k : T) (m : ℕ),
      inner ℝ (WienerDivergenceCreation.creation D basis m h
        (WickCylinderGradient.kernel m k)) F =
      inner ℝ (PAM.ScalarTensorLp.row P h (WickCylinderGradient.value D basis m k).val) U)
    (n : ℕ) (g : HilbertWienerTransport.Kernel H n) :
    inner ℝ U (A n g) = (n : ℝ) * inner ℝ F (gradeIntegral D basis n g) := by
  let M : Submodule ℝ (HilbertWienerTransport.Kernel H n) :=
    LinearMap.ker (((innerSL ℝ U).comp (A n)) -
      (n : ℝ) • ((innerSL ℝ F).comp (gradeIntegral D basis n))).toLinearMap
  have hM : IsClosed (M : Set (HilbertWienerTransport.Kernel H n)) :=
    (isClosed_singleton : IsClosed ({0} : Set ℝ)).preimage
      ((((innerSL ℝ U).comp (A n)) -
        (n : ℝ) • ((innerSL ℝ F).comp (gradeIntegral D basis n))).continuous)
  have hd (h : T) : PAM.WienerDiagonalTensor.diagonal T n h ∈ M := by
    have hk : WickCylinderGradient.kernel n h ∈ M := by
      change inner ℝ U (A n (WickCylinderGradient.kernel n h)) -
        (n : ℝ) * inner ℝ F (gradeIntegral D basis n (WickCylinderGradient.kernel n h)) = 0
      apply sub_eq_zero.mpr
      cases n with
      | zero => simp only [gradeGradient, zero_apply, inner_zero_right, Nat.cast_zero, zero_mul]
      | succ m =>
        rw [grade_kernel]
        have he := ht h h m
        rw [creation_diagonal] at he
        change inner ℝ ((m + 1 : ℝ) • (WickCylinderGradient.value D basis (m + 1) h).val)
          F.val = _ at he
        rw [real_inner_smul_left, real_inner_comm] at he
        rw [real_inner_comm _ U]
        change inner ℝ (PAM.ScalarTensorLp.row P h
          (WickCylinderGradient.value D basis m h).val) U =
            ((m + 1 : ℕ) : ℝ) * inner ℝ F.val
              (gradeIntegral D basis (m + 1) (WickCylinderGradient.kernel (m + 1) h)).val
        simpa only [Nat.cast_add, Nat.cast_one, WickCylinderGradient.value] using he.symm
    have hs := M.smul_mem (n.factorial : ℝ) hk
    have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simpa only [WickCylinderGradient.kernel, smul_smul,
      mul_inv_cancel₀ hf, one_smul] using hs
  have hspan : Submodule.span ℝ (range (PAM.WienerDiagonalTensor.diagonal T n)) ≤ M :=
    Submodule.span_le.mpr (by rintro _ ⟨h, rfl⟩; exact hd h)
  have hc : closure (↑(Submodule.span ℝ (range (PAM.WienerDiagonalTensor.diagonal T n))) :
      Set (HilbertWienerTransport.Kernel H n)) ⊆ M := closure_minimal hspan hM
  have hm : g ∈ M := hc ((WickDiagonalDensity.diagonal_span_dense D basis n).closure_eq ▸
    Set.mem_univ g)
  change inner ℝ U (A n g) - (n : ℝ) * inner ℝ F (gradeIntegral D basis n g) = 0 at hm
  exact sub_eq_zero.mp hm

/-- Actual graded row tests force finite weighted-energy Bessel bounds
and genuine domain membership. -/
theorem mem_domain_of_row_tests (F : NoiseL2 D) (U : Lp T 2 P)
    (ht : ∀ (h k : T) (m : ℕ),
      inner ℝ (WienerDivergenceCreation.creation D basis m h
        (WickCylinderGradient.kernel m k)) F =
      inner ℝ (PAM.ScalarTensorLp.row P h (WickCylinderGradient.value D basis m k).val) U) :
    F ∈ (GaussianDivergence.closedGradient D basis).domain := by
  have hp (n : ℕ) (g : HilbertWienerTransport.Kernel H n) :
      inner ℝ U (A n g) = inner ℝ (A n (c n F)) (A n g) := by
    rw [inner_grade_of_row_tests D basis F U ht, inner_coefficient]
    have he := PAM.OrderedWienerMultiple.inner_of_norm_sq (A n)
      ((n : ℝ) * (n.factorial : ℝ)) (FiniteWienerGradientEnergy.norm_grade_sq D basis n)
      (c n F) g
    rw [he]
    ring
  have hb (s : Finset ℕ) :
      ∑ n ∈ s, (n : ℝ) * (n.factorial : ℝ) * ‖c n F‖ ^ 2 ≤ ‖U‖ ^ 2 := by
    let S : Lp T 2 P := ∑ n ∈ s, A n (c n F)
    have hi : inner ℝ U S = ∑ n ∈ s, (n : ℝ) * (n.factorial : ℝ) * ‖c n F‖ ^ 2 := by
      dsimp only [S]
      rw [inner_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [hp, real_inner_self_eq_norm_sq, FiniteWienerGradientEnergy.norm_grade_sq]
    have hn := GaussianGradientBessel.norm_sum_grade_sq D basis (fun n ↦ c n F) s
    change ‖S‖ ^ 2 = _ at hn
    have he := norm_sub_sq_real U S
    nlinarith [sq_nonneg ‖U - S‖]
  apply (GaussianGradientDomain.mem_domain_iff D basis F).mpr
  exact summable_of_sum_le (fun n ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (Nat.cast_nonneg _)) (sq_nonneg _)) hb

/-- Actual scalar Wick values span densely inside original scalar-noise information. -/
theorem wick_span_dense : Dense
    (↑(Submodule.span ℝ (range (fun q : ℕ × T ↦
      WickCylinderGradient.value D basis q.1 q.2))) : Set (NoiseL2 D)) := by
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply Submodule.topologicalClosure_eq_top_iff.mpr
  apply (Submodule.eq_bot_iff _).mpr
  intro F hF
  apply WickDiagonalDensity.eq_zero_of_inner_values D basis F
  intro n h
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal _ F).mp hF _ (Submodule.subset_span ⟨(n,h), rfl⟩)

/-- ALL actual Wick rows separate every ORIGINAL source-noise vector class. -/
theorem eq_zero_of_inner_rows (Q : WienerVectorNoise.Space D)
    (hq : ∀ (h k : T) (m : ℕ),
      inner ℝ Q.val (PAM.ScalarTensorLp.row P h
        (WickCylinderGradient.value D basis m k).val) = 0) : Q = 0 := by
  have hp (h : T) (F : NoiseL2 D) :
      inner ℝ Q.val (PAM.ScalarTensorLp.row P h F.val) = 0 := by
    let J : NoiseL2 D →L[ℝ] ℝ := (innerSL ℝ Q.val).comp
      ((PAM.ScalarTensorLp.row P h).comp (NoiseL2 D).subtypeL)
    have hc : IsClosed (J.toLinearMap.ker : Set (NoiseL2 D)) :=
      (isClosed_singleton : IsClosed ({0} : Set ℝ)).preimage J.continuous
    have hs : Submodule.span ℝ (range (fun q : ℕ × T ↦
        WickCylinderGradient.value D basis q.1 q.2)) ≤ J.toLinearMap.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨m,k⟩, rfl⟩
      exact hq h k m
    have hclosure := closure_minimal hs hc
    exact hclosure ((wick_span_dense D basis).closure_eq ▸ Set.mem_univ F)
  have hall (z : Completion (T ⊗[ℝ] NoiseL2 D)) :
      inner ℝ Q.val (WienerVectorNoise.realization D z).val = 0 := by
    refine Completion.induction_on z
      (isClosed_eq (continuous_const.inner
        ((WienerVectorNoise.Space D).subtypeL.continuous.comp
          (WienerVectorNoise.realization D).continuous)) continuous_const) ?_
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul h F =>
      change inner ℝ Q.val
        (NoiseVectorTensor.ambient (GivenNoiseSigma.sourceSigma D) P
          (GivenNoiseSigma.sourceSigma_le D) _) = 0
      rw [NoiseVectorTensor.ambient_tmul]
      exact hp h F
    | add x y hx hy =>
      simp only [Completion.coe_add, map_add, Submodule.coe_add, inner_add_right,
        hx, hy, add_zero]
  have he := hall ((WienerVectorNoise.realization D).symm Q)
  rw [(WienerVectorNoise.realization D).apply_symm_apply] at he
  apply Subtype.ext
  exact inner_self_eq_zero.mp he

/-- ALL genuine Wick-row tests determine the true closed gradient in original noise information. -/
theorem mem_graph_of_row_tests (F : NoiseL2 D) (U : WienerVectorNoise.Space D)
    (ht : ∀ (h k : T) (m : ℕ),
      inner ℝ (WienerDivergenceCreation.creation D basis m h
        (WickCylinderGradient.kernel m k)) F =
      inner ℝ (PAM.ScalarTensorLp.row P h (WickCylinderGradient.value D basis m k).val) U.val) :
    ∃ hF : F ∈ (GaussianDivergence.closedGradient D basis).domain,
      GaussianDivergence.closedGradient D basis ⟨F,hF⟩ = U.val := by
  have hF := mem_domain_of_row_tests D basis F U.val ht
  let V := GaussianDivergence.closedGradient D basis ⟨F,hF⟩
  have hV : V ∈ WienerVectorNoise.Space D :=
    GaussianGradientNoiseMeasurability.closedGradient_mem D basis ⟨F,hF⟩
  let Q : WienerVectorNoise.Space D :=
    ⟨U.val - V, (WienerVectorNoise.Space D).sub_mem U.property hV⟩
  have hQ : Q = 0 := by
    apply eq_zero_of_inner_rows D basis Q
    intro h k m
    change inner ℝ (U.val - V)
      (PAM.ScalarTensorLp.row P h (WickCylinderGradient.value D basis m k).val) = 0
    rw [inner_sub_left]
    apply sub_eq_zero.mpr
    rw [real_inner_comm _ U.val, real_inner_comm _ V]
    obtain ⟨hu, he⟩ := WienerDivergenceCreation.divergence_row D basis m h
      (WickCylinderGradient.kernel m k)
    have hd := GaussianDivergence.duality D basis ⟨_,hu⟩ ⟨F,hF⟩
    rw [he] at hd
    exact (ht h k m).symm.trans hd
  have hz : U.val - V = 0 := congrArg Subtype.val hQ
  exact ⟨hF,(sub_eq_zero.mp hz).symm⟩

/-- Ordinary finite-cylinder calculus derives true closed-gradient domain membership and value. -/
theorem cylinder_mem_graph (n : ℕ) (a : Fin n → T)
    (f : (Fin n → ℝ) → ℝ) (L : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ)
    (hf : ∀ z, HasFDerivAt f (L z) z) (hL : Continuous L)
    (C C' : ℝ) (j j' : ℕ)
    (hb : ∀ z, ‖f z‖ ≤ C * (1 + ‖z‖) ^ j)
    (hb' : ∀ z, ‖L z‖ ≤ C' * (1 + ‖z‖) ^ j') :
    ∃ hF : GaussianCylinderFields.scalar D n a f
        (continuous_iff_continuousAt.mpr (fun z ↦ (hf z).continuousAt)) C j hb ∈
          (GaussianDivergence.closedGradient D basis).domain,
      GaussianDivergence.closedGradient D basis ⟨_,hF⟩ =
        (GaussianCylinderFields.vector D n a L hL C' j' hb').val := by
  apply mem_graph_of_row_tests D basis
  intro h k m
  exact GaussianCylinderRowAdjoint.inner_source_fields D basis n a h k m f L hf hL C C' j j' hb hb'

/-- Conventional smooth cylinders with polynomial coordinate partials have their actual
ordinary derivative as the genuine closed original gradient, including zero coordinates. -/
theorem smooth_cylinder (n : ℕ) (a : Fin n → T) (f : (Fin n → ℝ) → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfb : CylinderPolynomialGrowth.Growth f)
    (hp : ∀ i : Fin n, ∃ (C : ℝ) (k : ℕ),
      ∀ z, ‖lineDeriv ℝ f z (Pi.single i 1)‖ ≤ C * (1 + ‖z‖) ^ k) :
    ∃ F : (GaussianDivergence.closedGradient D basis).domain,
      F.val.val =ᵐ[P] (fun sample ↦ f (GaussianCylinderFields.coordinates D n a sample)) ∧
      GaussianDivergence.closedGradient D basis F =ᵐ[P]
        (fun sample ↦ ∑ i, lineDeriv ℝ f (GaussianCylinderFields.coordinates D n a sample)
          (Pi.single i 1) • a i) := by
  obtain ⟨C, _, j, hb⟩ := hfb
  obtain ⟨C', j', hb'⟩ := GaussianCylinderGrowth.smooth_exists_operator_growth n f hf hp
  have hd z : HasFDerivAt f (fderiv ℝ f z) z :=
    (hf.differentiable (by simp) z).hasFDerivAt
  have hL : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  obtain ⟨hF, he⟩ := cylinder_mem_graph D basis n a f (fderiv ℝ f) hd hL C C' j j' hb hb'
  refine ⟨⟨_,hF⟩, GaussianCylinderFields.scalar_ae D n a f hf.continuous C j hb, ?_⟩
  rw [he]
  apply (GaussianCylinderFields.vector_ae D n a (fderiv ℝ f) hL C' j' hb').trans
  apply Filter.Eventually.of_forall
  intro sample
  apply Finset.sum_congr rfl
  intro i hi
  rw [GaussianCylinderGrowth.lineDeriv_eq n f (fderiv ℝ f) hd]

end BCCK.GaussianCylinderGradient

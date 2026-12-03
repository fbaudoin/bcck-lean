module
public import BCCK.FiniteWienerPolynomials

/-! # Closability of the actual original finite Gaussian gradient

The actual factorial energy controls every coefficient. Orthogonal graded
images then separate every graph limit at zero inside their own closed span;
no completeness of unrelated ambient vector-valued randomness is assumed.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped DirectSum Topology
noncomputable section
namespace BCCK.FiniteWienerClosability
open FiniteWienerPolynomials
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [P.IsComplete]
  (D : IsonormalData.Data H Ω P)
  {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

/-- Original factorial Parseval bounds every actual finite coefficient by its polynomial norm. -/
theorem norm_coefficient_le (a : Coefficients H) (n : ℕ) :
    ‖a n‖ ≤ ‖integral D basis a‖ := by
  have hs := (hasSum_integral D basis a).map
    (lpMeas ℝ ℝ (GivenNoiseSigma.sourceSigma D) 2 P).subtypeL
    (lpMeas ℝ ℝ (GivenNoiseSigma.sourceSigma D) 2 P).subtypeL.continuous
  have he := HilbertWienerTransport.hasSum_energy D basis (fun j ↦ a j)
    (integral D basis a).val hs
  have ht := he.summable.le_tsum n (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  rw [he.tsum_eq] at ht
  change (n.factorial : ℝ) * ‖a n‖ ^ 2 ≤ ‖integral D basis a‖ ^ 2 at ht
  have hf : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  nlinarith [sq_nonneg ‖a n‖]

/-- Actual finite gradient grades are orthogonal, with the constant grade treated literally. -/
theorem inner_grade_of_ne (m n : ℕ) (hmn : m ≠ n)
    (f : HilbertWienerTransport.Kernel H m) (g : HilbertWienerTransport.Kernel H n) :
    inner ℝ (gradeGradient D basis m f) (gradeGradient D basis n g) = 0 := by
  cases m with
  | zero => simp only [gradeGradient, zero_apply, inner_zero_left]
  | succ m =>
    cases n with
    | zero => simp only [gradeGradient, zero_apply, inner_zero_right]
    | succ n =>
      exact WienerChaosGradient.inner_component_of_ne D basis m n
        (fun h ↦ hmn (congrArg Nat.succ h)) f g

/-- Pairing a genuine finite gradient against one grade retains exactly that coefficient. -/
theorem inner_gradient_grade (a : Coefficients H) (n : ℕ)
    (g : HilbertWienerTransport.Kernel H n) :
    inner ℝ (gradient D basis a) (gradeGradient D basis n g) =
      inner ℝ (gradeGradient D basis n (a n)) (gradeGradient D basis n g) := by
  classical
  induction a using DirectSum.induction_on with
  | zero => simp only [map_zero, DFinsupp.zero_apply, inner_zero_left]
  | of m f =>
    change inner ℝ (gradient D basis (DirectSum.lof ℝ ℕ
      (fun j ↦ ↥(HilbertWienerTransport.Kernel H j)) m f)) _ = _
    rw [gradient, DirectSum.toModule_lof]
    change inner ℝ (gradeGradient D basis m f) (gradeGradient D basis n g) = _
    by_cases hmn : m = n
    · subst m
      simp only [DirectSum.of_eq_same]
    · rw [inner_grade_of_ne D basis m n hmn]
      simp only [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hmn), map_zero, inner_zero_left]
  | add a b ha hb =>
    change inner ℝ (gradient D basis (a + b)) (gradeGradient D basis n g) =
      inner ℝ (gradeGradient D basis n (a n + b n)) (gradeGradient D basis n g)
    simpa only [map_add, inner_add_left] using congrArg₂ (· + ·) ha hb

/-- The original finite graph has exactly the genuinely constructed coefficient pairs. -/
theorem mem_graph_iff (q : NoiseL2 D × Lp (TemporalNoise.Space H) 2 P) :
    q ∈ (derivative D basis).graph ↔
      ∃ a : Coefficients H, integral D basis a = q.1 ∧ gradient D basis a = q.2 := by
  constructor
  · intro hq
    obtain ⟨z, hz, hdz⟩ := (LinearPMap.mem_graph_iff _).mp hq
    obtain ⟨a, ha⟩ := z.property
    have he : z = ⟨integral D basis a, ⟨a, rfl⟩⟩ := Subtype.ext ha.symm
    exact ⟨a, ha.trans hz, by rw [← hdz, he, derivative_integral]⟩
  · rintro ⟨a, ha, hda⟩
    exact (LinearPMap.mem_graph_iff _).mpr
      ⟨⟨integral D basis a, ⟨a, rfl⟩⟩, ha, (derivative_integral D basis a).trans hda⟩

/-- A fixed genuine gradient grade gives an original polynomial-norm bound on the whole graph. -/
theorem abs_inner_gradient_grade_le (a : Coefficients H) (n : ℕ)
    (g : HilbertWienerTransport.Kernel H n) :
    |inner ℝ (gradient D basis a) (gradeGradient D basis n g)| ≤
      (‖gradeGradient D basis n‖ * ‖gradeGradient D basis n g‖) * ‖integral D basis a‖ := by
  rw [inner_gradient_grade]
  calc
    _ ≤ ‖gradeGradient D basis n (a n)‖ * ‖gradeGradient D basis n g‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ (‖gradeGradient D basis n‖ * ‖a n‖) * ‖gradeGradient D basis n g‖ :=
      mul_le_mul_of_nonneg_right ((gradeGradient D basis n).le_opNorm _) (norm_nonneg _)
    _ ≤ (‖gradeGradient D basis n‖ * ‖integral D basis a‖) * ‖gradeGradient D basis n g‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (norm_coefficient_le D basis a n)
          (ContinuousLinearMap.opNorm_nonneg _))
        (norm_nonneg _)
    _ = _ := by ring

/-- Every graph-closure value over zero vanishes in the actual gradient range closure. -/
theorem graph_closure_zero (G : Lp (TemporalNoise.Space H) 2 P)
    (hG : ((0 : NoiseL2 D), G) ∈ (derivative D basis).graph.topologicalClosure) : G = 0 := by
  have hcl : ((0 : NoiseL2 D), G) ∈ closure ((derivative D basis).graph :
      Set (NoiseL2 D × Lp (TemporalNoise.Space H) 2 P)) := hG
  have hgrade (n : ℕ) (g : HilbertWienerTransport.Kernel H n) :
      inner ℝ G (gradeGradient D basis n g) = 0 := by
    let C := ‖gradeGradient D basis n‖ * ‖gradeGradient D basis n g‖
    have hc : IsClosed {q : NoiseL2 D × Lp (TemporalNoise.Space H) 2 P |
        |inner ℝ q.2 (gradeGradient D basis n g)| ≤ C * ‖q.1‖} :=
      isClosed_le ((continuous_snd.inner continuous_const).abs)
        (continuous_const.mul continuous_fst.norm)
    have hs : ((derivative D basis).graph : Set (NoiseL2 D × Lp (TemporalNoise.Space H) 2 P)) ⊆
        {q | |inner ℝ q.2 (gradeGradient D basis n g)| ≤ C * ‖q.1‖} := by
      intro q hq
      obtain ⟨a, ha, hda⟩ := (mem_graph_iff D basis q).mp hq
      change |inner ℝ q.2 (gradeGradient D basis n g)| ≤ C * ‖q.1‖
      rw [← ha, ← hda]
      exact abs_inner_gradient_grade_le D basis a n g
    have hi := closure_minimal hs hc hcl
    have hz : |inner ℝ G (gradeGradient D basis n g)| ≤ 0 := by
      simpa only [mem_ofPred_eq, norm_zero, mul_zero] using hi
    exact abs_eq_zero.mp (le_antisymm hz (abs_nonneg _))
  have hfinite (a : Coefficients H) : inner ℝ G (gradient D basis a) = 0 := by
    classical
    induction a using DirectSum.induction_on with
    | zero => simp only [map_zero, inner_zero_right]
    | of n g =>
      change inner ℝ G (gradient D basis (DirectSum.lof ℝ ℕ
        (fun j ↦ ↥(HilbertWienerTransport.Kernel H j)) n g)) = 0
      rw [gradient, DirectSum.toModule_lof]
      exact hgrade n g
    | add a b ha hb => rw [map_add, inner_add_right, ha, hb, zero_add]
  let M := (LinearMap.range (gradient D basis)).topologicalClosure
  have hclosed : IsClosed {q : NoiseL2 D × Lp (TemporalNoise.Space H) 2 P | q.2 ∈ M} :=
    (LinearMap.range (gradient D basis)).isClosed_topologicalClosure.preimage continuous_snd
  have hs : ((derivative D basis).graph : Set (NoiseL2 D × Lp (TemporalNoise.Space H) 2 P)) ⊆
      {q | q.2 ∈ M} := by
    intro q hq
    obtain ⟨a, _, hda⟩ := (mem_graph_iff D basis q).mp hq
    exact (LinearMap.range (gradient D basis)).le_topologicalClosure ⟨a, hda⟩
  have hmem : G ∈ M := closure_minimal hs hclosed hcl
  have hzclosed : IsClosed {v : Lp (TemporalNoise.Space H) 2 P | inner ℝ G v = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hzsub : (LinearMap.range (gradient D basis) : Set _) ⊆ {v | inner ℝ G v = 0} := by
    rintro v ⟨a, rfl⟩
    exact hfinite a
  have hself : inner ℝ G G = 0 := closure_minimal hzsub hzclosed hmem
  exact inner_self_eq_zero.mp hself

/-- The actual finite original Gaussian gradient is closable on original all-W L². -/
theorem isClosable : (derivative D basis).IsClosable := by
  let Q := (derivative D basis).graph.topologicalClosure
  have hQ : ∀ q ∈ Q, q.1 = 0 → q.2 = 0 := by
    intro q hq hzero
    have he : q = (0, q.2) := Prod.ext hzero rfl
    rw [he] at hq
    exact graph_closure_zero D basis q.2 hq
  exact ⟨Q.toLinearPMap, (Submodule.toLinearPMap_graph_eq Q hQ).symm⟩

/-- The genuine graph closure is a closed extension of the actual original finite derivative. -/
theorem closure_isClosed : (derivative D basis).closure.IsClosed :=
  (isClosable D basis).closure_isClosed

/-- The genuine closed extension is densely defined in original all-W L², not ambient L². -/
theorem dense_domain_closure :
    Dense ((derivative D basis).closure.domain : Set (NoiseL2 D)) :=
  (dense_range_integral D basis).mono (derivative D basis).le_closure.1

end BCCK.FiniteWienerClosability

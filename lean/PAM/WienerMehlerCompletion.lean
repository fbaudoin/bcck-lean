module

public import PAM.WienerMehlerPolynomial
public import PAM.PicardDamping

/-!
# Actual finite-polynomial approximation and copied averaging through completion

Scalar constants are a separate presentation component, so order zero also
works on an empty vertex type. The closure is the proved Wiener chaos span,
not all ambient L². Actual solutions belong to this span by their existing
chaos expansion. Every limit below is in L²; no higher-moment estimate is assumed.
-/

@[expose] public section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology
noncomputable section
namespace PAM.WienerMehlerCompletion

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- `none` is a scalar constant, independent of whether any graph vertex exists. -/
abbrev Index (V : Type*) := Option (ℕ × OrderedWienerCompletion.Rectangle V)

/-- Actual scalar and chronological increment-product classes. -/
def atom : Index V → Lp ℝ 2 μ
  | none => OrderedWienerFull.constant N 1
  | some k => OrderedWienerCompletion.rectangleIntegral N k.1 k.2

/-- Finite signed presentations, with covariance-null equality taken in actual L². -/
def presentation : (Index V →₀ ℝ) →ₗ[ℝ] Lp ℝ 2 μ :=
  Finsupp.linearCombination ℝ (atom N)

/-- The literal independent-copy integrand of one presentation atom. -/
def mixedAtom (r : ℝ≥0) (ω z : Ω) : Index V → ℝ
  | none => 1
  | some k => WienerMehlerPolynomial.mixedWord N k.2 (Real.exp (-(r : ℝ)))
      (Real.sqrt (1 - Real.exp (-(r : ℝ)) ^ 2)) ω k.1 z

/-- The original finite polynomial evaluated on copied Gaussian mixing. -/
def mixed (r : ℝ≥0) (f : Index V →₀ ℝ) (ω z : Ω) : ℝ :=
  f.sum (fun k q ↦ q * mixedAtom N r ω z k)

variable (G : LocallyFiniteGraph.WeightedGraph V)

/-- Constants have the same scalar order-zero spectral action as the actual Wiener integral. -/
theorem damping_constant (r : ℝ≥0) (c : ℝ) :
    WienerDamping.damping G N r (OrderedWienerFull.constant N c) =
      OrderedWienerFull.constant N c := by
  rw [← OrderedWienerFull.integral_scalarKernel G N c, WienerDamping.damping_integral]
  simp only [Nat.cast_zero, zero_mul, neg_zero, Real.exp_zero, one_smul]

/-- Every literal copied-polynomial section is integrable before its expectation is taken. -/
theorem integrable_mixed (r : ℝ≥0) (f : Index V →₀ ℝ) (ω : Ω) :
    Integrable (mixed N r f ω) μ := by
  classical
  have := N.gaussian.isProbabilityMeasure
  apply integrable_finsetSum
  intro k _
  apply Integrable.const_mul
  cases k with
  | none => exact integrable_const 1
  | some k =>
    exact (WienerMehlerPolynomial.memLp_mixedWord N k.2 _ _ ω k.1).integrable (by norm_num)

/-- Copied averaging and the constructed spectral operator agree on every finite presentation. -/
theorem damping_presentation_ae (r : ℝ≥0) (f : Index V →₀ ℝ) :
    WienerDamping.damping G N r (presentation N f) =ᵐ[μ]
      (fun ω ↦ ∫ z, mixed N r f ω z ∂μ) := by
  classical
  have := N.gaussian.isProbabilityMeasure
  have ha (k : Index V) : WienerDamping.damping G N r (atom N k) =ᵐ[μ]
      (fun ω ↦ ∫ z, mixedAtom N r ω z k ∂μ) := by
    cases k with
    | none =>
      rw [atom, damping_constant]
      simpa only [mixedAtom, integral_const, probReal_univ, smul_eq_mul, one_mul] using
        OrderedWienerFull.constant_ae_eq N 1
    | some k => exact WienerMehlerPolynomial.damping_rectangle_ae N G r k.1 k.2
  have hi (ω : Ω) (k : Index V) : Integrable (fun z ↦ mixedAtom N r ω z k) μ := by
    cases k with
    | none => exact integrable_const 1
    | some k =>
      exact (WienerMehlerPolynomial.memLp_mixedWord N k.2 _ _ ω k.1).integrable (by norm_num)
  have he (k : Index V) :
      (fun ω ↦ (f k • WienerDamping.damping G N r (atom N k)) ω) =ᵐ[μ]
      (fun ω ↦ f k * ∫ z, mixedAtom N r ω z k ∂μ) := by
    filter_upwards [Lp.coeFn_smul (f k) (WienerDamping.damping G N r (atom N k)), ha k]
      with ω hs hk
    rw [hs]
    change f k * _ = f k * _
    rw [hk]
  have hex (ω : Ω) : (∫ z, mixed N r f ω z ∂μ) =
      ∑ k ∈ f.support, f k * ∫ z, mixedAtom N r ω z k ∂μ := by
    simp only [mixed, Finsupp.sum]
    rw [integral_finsetSum _ (fun k _ ↦ (hi ω k).const_mul (f k))]
    exact Finset.sum_congr rfl (fun _ _ ↦ integral_const_mul _ _)
  simp only [presentation, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
  filter_upwards [Lp.coeFn_fun_finsetSum f.support (fun k ↦
    f k • WienerDamping.damping G N r (atom N k)),
    eventuallyEq_sum (s := f.support) (fun k _ ↦ he k)] with ω hs hh
  simp only [Finset.sum_apply] at hh
  exact (hs.trans hh).trans (hex ω).symm

include G in
/-- Square integrability of the literal independent-copy average follows from its proved action. -/
theorem memLp_average (r : ℝ≥0) (f : Index V →₀ ℝ) :
    MemLp (fun ω ↦ ∫ z, mixed N r f ω z ∂μ) 2 μ := by
  have hf : MemLp (WienerDamping.damping G N r (presentation N f) : Ω → ℝ) 2 μ :=
    Lp.memLp _
  exact (memLp_congr_ae (damping_presentation_ae N G r f)).mp hf

/-- The literal averaged finite polynomial as a genuine L² class. -/
def averaged (r : ℝ≥0) (f : Index V →₀ ℝ) : Lp ℝ 2 μ :=
  (memLp_average N G r f).toLp (fun ω ↦ ∫ z, mixed N r f ω z ∂μ)

/-- Equality of actual completed classes, not a formal polynomial-action assumption. -/
theorem averaged_eq_damping (r : ℝ≥0) (f : Index V →₀ ℝ) :
    averaged N G r f = WienerDamping.damping G N r (presentation N f) := by
  apply Lp.ext
  exact (MemLp.coeFn_toLp _).trans (damping_presentation_ae N G r f).symm

/-- Finite copied averaging has the established equal-exponent L² contraction. -/
theorem norm_averaged_le (r : ℝ≥0) (f : Index V →₀ ℝ) :
    ‖averaged N G r f‖ ≤ ‖presentation N f‖ := by
  rw [averaged_eq_damping]
  exact WienerDamping.norm_damping_le G N r _

/-- The closure of these actual finite polynomials is precisely the proved chaos span. -/
theorem closure_range_presentation :
    (LinearMap.range (presentation N)).topologicalClosure = WienerDamping.chaosSpace G N := by
  classical
  let S := (LinearMap.range (presentation N)).topologicalClosure
  have hclosed : IsClosed (S : Set (Lp ℝ 2 μ)) := Submodule.isClosed_topologicalClosure _
  have hatom (k : Index V) : atom N k ∈ S := by
    apply Submodule.le_topologicalClosure
    exact ⟨Finsupp.single k 1, by simp [presentation]⟩
  have hconst (c : ℝ) : OrderedWienerFull.constant N c ∈ S := by
    have he : OrderedWienerFull.constant N c = c • OrderedWienerFull.constant N 1 := by
      rw [← map_smul]
      simp only [smul_eq_mul, mul_one]
    rw [he]
    exact S.smul_mem c (hatom none)
  have hrect (n : ℕ) (R : OrderedWienerCompletion.Rectangle V) :
      OrderedWienerCompletion.rectangleIntegral N n R ∈ S := hatom (some (n, R))
  have hI (n : ℕ)
      (h : OrderedWienerTensor.SymmetricPower (OrderedWienerFirst.Domain G N) n) :
      OrderedWienerFull.integral G N n h ∈ S := by
    cases n with
    | zero => exact hconst _
    | succ n =>
      obtain ⟨k, hk⟩ := OrderedWienerChronologicalDensity.exists_ordered_preimage G N
        (Nat.succ_pos n) h
      have he : OrderedWienerIntegral.symmetricTensor G N (n + 1) k = h := Subtype.ext hk
      rw [← he, OrderedWienerFull.integral_symmetricTensor G N (n + 1) (Nat.succ_pos n)]
      refine UniformSpace.Completion.induction_on k
        (hclosed.preimage (OrderedWienerCompletion.integral G N (n + 1)).continuous) ?_
      intro q
      obtain ⟨f, rfl⟩ := SeparationQuotient.surjective_mk q
      erw [OrderedWienerCompletion.integral_mk]
      let c : OrderedWienerCompletion.Rectangle V →₀ ℝ := f
      change OrderedWienerCompletion.rawIntegral N (n + 1) c ∈ S
      simp only [OrderedWienerCompletion.rawIntegral, Finsupp.linearCombination_apply,
        Finsupp.sum]
      exact S.sum_mem (fun R _ ↦ S.smul_mem (c R) (hrect (n + 1) R))
  apply le_antisymm
  · apply Submodule.topologicalClosure_minimal
    · rintro X ⟨f, rfl⟩
      simp only [presentation, Finsupp.linearCombination_apply, Finsupp.sum]
      apply Submodule.sum_mem
      intro k _
      apply Submodule.smul_mem
      cases k with
      | none =>
        rw [atom, ← OrderedWienerFull.integral_scalarKernel G N 1]
        exact WienerDamping.integral_mem_chaosSpace G N 0 _
      | some k =>
        rcases k with ⟨n, R⟩
        cases n with
        | zero =>
          have he : atom N (some (0, R)) = OrderedWienerFull.constant N 1 := by
            apply Lp.ext
            exact (OrderedWienerLinear.wordLp_ae_eq N R.left R.right R.ordered R.separated
              0 R.site).trans (OrderedWienerFull.constant_ae_eq N 1).symm
          rw [he, ← OrderedWienerFull.integral_scalarKernel G N 1]
          exact WienerDamping.integral_mem_chaosSpace G N 0 _
        | succ n =>
          rw [atom, ← OrderedWienerCompatibility.integral_rectangle G N (n + 1)
            (Nat.succ_pos n) R]
          exact WienerDamping.integral_mem_chaosSpace G N (n + 1) _
    · exact WienerDamping.isClosed_chaosSpace G N
  · rw [WienerDamping.chaosSpace_eq_closure]
    apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _)
    refine iSup_le (fun n ↦ ?_)
    rintro X ⟨h, rfl⟩
    exact hI n h

/-- Actual finite chronological Gaussian polynomials approximate every point of the chaos span. -/
theorem exists_approximation (X : Lp ℝ 2 μ) (hX : X ∈ WienerDamping.chaosSpace G N) :
    ∃ f : ℕ → Index V →₀ ℝ,
      Tendsto (fun n ↦ presentation N (f n)) atTop (𝓝 X) := by
  rw [← closure_range_presentation N G] at hX
  change X ∈ closure (Set.range (presentation N)) at hX
  obtain ⟨Y, hY, hlim⟩ := mem_closure_iff_seq_limit.mp hX
  choose f hf using hY
  exact ⟨f, by simpa only [hf] using hlim⟩

/-- One actual polynomial sequence has the correct copied-average limit at every damping time. -/
theorem exists_approximation_averaged (X : Lp ℝ 2 μ)
    (hX : X ∈ WienerDamping.chaosSpace G N) :
    ∃ f : ℕ → Index V →₀ ℝ,
      Tendsto (fun n ↦ presentation N (f n)) atTop (𝓝 X) ∧
      ∀ r : ℝ≥0, Tendsto (fun n ↦ averaged N G r (f n)) atTop
        (𝓝 (WienerDamping.damping G N r X)) := by
  obtain ⟨f, hf⟩ := exists_approximation N G X hX
  refine ⟨f, hf, fun r ↦ ?_⟩
  simpa only [averaged_eq_damping, Function.comp_def] using
    ((WienerDamping.damping G N r).continuous.tendsto X).comp hf

/-- The actual solution admits these polynomial and copied-average limits under its original
finite-diagonal hypothesis. This is an L² conclusion at every fixed time and vertex. -/
theorem exists_solution_approximation (β : ℝ) (u₀ : G.Bounded)
    (hfin : Covariance.diagonalBound N.covariance < ⊤)
    (U : MildSolution.Solution G N u₀ β) (t : ℝ≥0) (x : V) :
    ∃ f : ℕ → Index V →₀ ℝ,
      Tendsto (fun n ↦ presentation N (f n)) atTop (𝓝 (U.field.sectionLp t x)) ∧
      ∀ r : ℝ≥0, Tendsto (fun n ↦ averaged N G r (f n)) atTop
        (𝓝 (WienerDamping.damping G N r (U.field.sectionLp t x))) :=
  exists_approximation_averaged N G _ (PicardDamping.solution_mem_chaosSpace G N β u₀ hfin U t x)

end PAM.WienerMehlerCompletion

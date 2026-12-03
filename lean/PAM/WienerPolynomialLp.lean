module

public import PAM.WienerMehlerCompletion
public import PAM.FiniteMomentProducts

/-!
# Finite-real-moment admissibility of actual increment polynomials

Chronological words, copied sections and signed finite presentations have every finite Lp moment.
These are membership results, without Nelson constants or change-of-exponent estimates.
The scalar presentation atom remains separate and requires no vertex.
-/

@[expose] public section
open MeasureTheory
open scoped ENNReal NNReal
noncomputable section
namespace PAM.WienerPolynomialLp

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (N : IntrinsicSimpleIntegral.Noise Ω V μ)

omit [μ.IsComplete] in
/-- Each original noise increment has every finite moment, with no diagonal bound. -/
theorem memLp_increment (s t : ℝ≥0) (x : V) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fun ω ↦ N.W t x ω - N.W s x ω) p μ :=
  ((N.gaussian.hasGaussianLaw_eval (t, x)).memLp hp).sub
    ((N.gaussian.hasGaussianLaw_eval (s, x)).memLp hp)

omit [μ.IsComplete] in
/-- Actual chronological words have every finite real moment, including order zero. -/
theorem memLp_word (R : OrderedWienerCompletion.Rectangle V) (n : ℕ)
    (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (OrderedWienerRectangles.word N R.left R.right R.site n) p μ := by
  have := N.gaussian.isProbabilityMeasure
  induction n generalizing p with
  | zero => exact memLp_const 1
  | succ n ih =>
    have : ENNReal.HolderTriple (2 * p) (2 * p) p :=
      FiniteMomentProducts.holderTriple_double p
    exact (ih (2 * p) (ENNReal.mul_ne_top (by norm_num) hp)).mul
      (memLp_increment N _ _ _ (2 * p) (ENNReal.mul_ne_top (by norm_num) hp))

omit [μ.IsComplete] in
/-- Every fixed copied-word section has every finite real moment for arbitrary real weights. -/
theorem memLp_mixedWord (R : OrderedWienerCompletion.Rectangle V) (c d : ℝ)
    (ω : Ω) (n : ℕ) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (WienerMehlerPolynomial.mixedWord N R c d ω n) p μ := by
  have := N.gaussian.isProbabilityMeasure
  induction n generalizing p with
  | zero => exact memLp_const 1
  | succ n ih =>
    have : ENNReal.HolderTriple (2 * p) (2 * p) p :=
      FiniteMomentProducts.holderTriple_double p
    exact (ih (2 * p) (ENNReal.mul_ne_top (by norm_num) hp)).mul
      ((memLp_const _).add ((memLp_increment N _ _ _ (2 * p)
        (ENNReal.mul_ne_top (by norm_num) hp)).const_mul d))

/-- Every actual scalar or rectangle presentation atom has every finite moment. -/
theorem memLp_atom (k : WienerMehlerCompletion.Index V) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (WienerMehlerCompletion.atom N k : Ω → ℝ) p μ := by
  have := N.gaussian.isProbabilityMeasure
  cases k with
  | none =>
    exact (memLp_congr_ae (OrderedWienerFull.constant_ae_eq N 1)).mpr (memLp_const 1)
  | some k =>
    exact (memLp_congr_ae (OrderedWienerLinear.wordLp_ae_eq N
      k.2.left k.2.right k.2.ordered k.2.separated k.1 k.2.site)).mpr
      (memLp_word N k.2 k.1 p hp)

/-- Finite signed presentations across arbitrary grids and orders have every finite moment. -/
theorem memLp_presentation (f : WienerMehlerCompletion.Index V →₀ ℝ)
    (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (WienerMehlerCompletion.presentation N f : Ω → ℝ) p μ := by
  classical
  simp only [WienerMehlerCompletion.presentation, Finsupp.linearCombination_apply, Finsupp.sum]
  apply (memLp_congr_ae (Lp.coeFn_fun_finsetSum f.support
    (fun k ↦ f k • WienerMehlerCompletion.atom N k))).mpr
  apply memLp_finsetSum
  intro k _
  exact (memLp_congr_ae (Lp.coeFn_smul (f k) (WienerMehlerCompletion.atom N k))).mpr
    ((memLp_atom N k p hp).const_smul (f k))

omit [μ.IsComplete] in
/-- Each actual copied presentation atom has finite moments in the copied sample. -/
theorem memLp_mixedAtom (r : ℝ≥0) (ω : Ω) (k : WienerMehlerCompletion.Index V)
    (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fun z ↦ WienerMehlerCompletion.mixedAtom N r ω z k) p μ := by
  have := N.gaussian.isProbabilityMeasure
  cases k with
  | none => exact memLp_const 1
  | some k => exact memLp_mixedWord N k.2 _ _ ω k.1 p hp

/-- Each literal averaged atom has finite moments in the retained sample. -/
theorem memLp_average_atom (r : ℝ≥0) (k : WienerMehlerCompletion.Index V)
    (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fun ω ↦ ∫ z, WienerMehlerCompletion.mixedAtom N r ω z k ∂μ) p μ := by
  have := N.gaussian.isProbabilityMeasure
  cases k with
  | none => simpa [WienerMehlerCompletion.mixedAtom] using (memLp_const (1 : ℝ))
  | some k =>
    simp only [WienerMehlerCompletion.mixedAtom, WienerMehlerPolynomial.integral_mixedWord]
    exact (memLp_word N k.2 k.1 p hp).const_mul _

/-- Signed finite copied averages have every finite moment; no uniform Nelson bound is asserted. -/
theorem memLp_average (r : ℝ≥0) (f : WienerMehlerCompletion.Index V →₀ ℝ)
    (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fun ω ↦ ∫ z, WienerMehlerCompletion.mixed N r f ω z ∂μ) p μ := by
  classical
  have := N.gaussian.isProbabilityMeasure
  have he (ω : Ω) : (∫ z, WienerMehlerCompletion.mixed N r f ω z ∂μ) =
      ∑ k ∈ f.support, f k * ∫ z, WienerMehlerCompletion.mixedAtom N r ω z k ∂μ := by
    simp only [WienerMehlerCompletion.mixed, Finsupp.sum]
    rw [integral_finsetSum _ (fun k _ ↦
      ((memLp_mixedAtom N r ω k 1 (by norm_num)).integrable le_rfl).const_mul (f k))]
    exact Finset.sum_congr rfl (fun k _ ↦ integral_const_mul (f k) _)
  apply (memLp_congr_ae (Filter.Eventually.of_forall he)).mpr
  apply memLp_finsetSum
  intro k _
  exact (memLp_average_atom N r k p hp).const_mul (f k)

/-- The actual completed averaged L2 class has every finite Lp moment on each presentation. -/
theorem memLp_averaged (G : LocallyFiniteGraph.WeightedGraph V) (r : ℝ≥0)
    (f : WienerMehlerCompletion.Index V →₀ ℝ) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (WienerMehlerCompletion.averaged N G r f : Ω → ℝ) p μ :=
  (memLp_congr_ae (MemLp.coeFn_toLp _)).mpr (memLp_average N r f p hp)

end PAM.WienerPolynomialLp

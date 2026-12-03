module

public import PAM.WienerDamping
public import PAM.OrderedWienerCompatibility
public import PAM.OrderedWienerScalarCompatibility

/-!
# Independent-copy averaging on actual chronological increment polynomials

The copied increments are evaluated on a second sample and integrated against
the original probability law. Their centering and independence from the full
completed past are derived from the original noise. This proves polynomial
action, including order zero, without assuming Nelson's inequality or Gaussian
chaos completeness. It does not supply the sharp L²-to-Lp norm estimate.
-/

@[expose] public section
open MeasureTheory
open scoped NNReal
noncomputable section
namespace PAM.WienerMehlerPolynomial

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- A literal chronological product after mixing each increment with an independent copy. -/
def mixedWord (R : OrderedWienerCompletion.Rectangle V) (c d : ℝ) (ω : Ω) : ℕ → Ω → ℝ
  | 0 => fun _ ↦ 1
  | n + 1 => fun z ↦ mixedWord R c d ω n z *
      (c * (N.W (R.right n) (R.site n) ω - N.W (R.left n) (R.site n) ω) +
        d * (N.W (R.right n) (R.site n) z - N.W (R.left n) (R.site n) z))

/-- Copied-word coefficients are measurable in the actual completed spatial past. -/
theorem measurable_mixedWord (R : OrderedWienerCompletion.Rectangle V) (c d : ℝ) (ω : Ω)
    (n : ℕ) (T : ℝ≥0) (ha : ∀ i < n, R.left i ≤ T) (hb : ∀ i < n, R.right i ≤ T) :
    Measurable[SpatialNoiseFiltration.completedNatural N.W N.measurable μ T]
      (mixedWord N R c d ω n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (ih (fun i hi ↦ ha i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ hb i (Nat.lt_succ_of_lt hi))).mul
      (measurable_const.add (((SpatialNoiseFiltration.measurable_completedNatural
        N.W N.measurable (hb n (Nat.lt_succ_self n)) (R.site n)).sub
        (SpatialNoiseFiltration.measurable_completedNatural N.W N.measurable
          (ha n (Nat.lt_succ_self n)) (R.site n))).const_mul d))

/-- The previous copied product is measurable before the next actual interval. -/
theorem measurable_mixedWord_left (R : OrderedWienerCompletion.Rectangle V)
    (c d : ℝ) (ω : Ω) (n : ℕ) :
    Measurable[SpatialNoiseFiltration.completedNatural N.W N.measurable μ (R.left n)]
      (mixedWord N R c d ω n) :=
  measurable_mixedWord N R c d ω n (R.left n)
    (fun i hi ↦ (R.ordered i).trans (R.separated i n hi))
    (fun i hi ↦ R.separated i n hi)

/-- Every copied mixing section is genuinely square integrable at every natural order. -/
theorem memLp_mixedWord (R : OrderedWienerCompletion.Rectangle V)
    (c d : ℝ) (ω : Ω) (n : ℕ) : MemLp (mixedWord N R c d ω n) 2 μ := by
  have := N.gaussian.isProbabilityMeasure
  induction n with
  | zero => exact memLp_const 1
  | succ n ih =>
    have hs := PredictableOrthogonality.step_memLp N.W N.covariance N.measurable
      N.gaussian N.centered N.moment (R.ordered n) (R.site n)
      (mixedWord N R c d ω n) (measurable_mixedWord_left N R c d ω n) ih
    convert (ih.const_mul
      (c * (N.W (R.right n) (R.site n) ω - N.W (R.left n) (R.site n) ω))).add
      (hs.const_mul d) using 1
    ext z
    simp only [mixedWord, Pi.add_apply]
    ring

/-- Actual copied averaging multiplies an order-n word by c^n.
The unused copy weight d is arbitrary because each new copied increment is centered. -/
theorem integral_mixedWord (R : OrderedWienerCompletion.Rectangle V)
    (c d : ℝ) (ω : Ω) (n : ℕ) :
    (∫ z, mixedWord N R c d ω n z ∂μ) =
      c ^ n * OrderedWienerRectangles.word N R.left R.right R.site n ω := by
  have := N.gaussian.isProbabilityMeasure
  induction n with
  | zero => simp [mixedWord, OrderedWienerRectangles.word]
  | succ n ih =>
    have hp := memLp_mixedWord N R c d ω n
    have hs := PredictableOrthogonality.step_memLp N.W N.covariance N.measurable
      N.gaussian N.centered N.moment (R.ordered n) (R.site n)
      (mixedWord N R c d ω n) (measurable_mixedWord_left N R c d ω n) hp
    have hz := PredictableOrthogonality.step_integral_eq_zero N.W N.covariance
      N.measurable N.gaussian N.centered N.moment (R.ordered n) (R.site n)
      (mixedWord N R c d ω n) (measurable_mixedWord_left N R c d ω n) hp
    calc
      _ = ∫ z, (c * (N.W (R.right n) (R.site n) ω - N.W (R.left n) (R.site n) ω)) *
          mixedWord N R c d ω n z + d * (mixedWord N R c d ω n z *
            (N.W (R.right n) (R.site n) z - N.W (R.left n) (R.site n) z)) ∂μ := by
        congr 1
        ext z
        simp only [mixedWord]
        ring
      _ = _ := by
        rw [integral_add ((hp.integrable (by norm_num)).const_mul _)
          ((hs.integrable (by norm_num)).const_mul _), integral_const_mul,
          integral_const_mul, hz, ih]
        simp only [mul_zero, add_zero, pow_succ, OrderedWienerRectangles.word]
        ring

variable (G : LocallyFiniteGraph.WeightedGraph V)

/-- The original rectangle class has exactly the existing spectral action, including order zero. -/
theorem damping_rectangle (r : ℝ≥0) (n : ℕ) (R : OrderedWienerCompletion.Rectangle V) :
    WienerDamping.damping G N r (OrderedWienerCompletion.rectangleIntegral N n R) =
      Real.exp (-((n : ℝ) * r)) • OrderedWienerCompletion.rectangleIntegral N n R := by
  cases n with
  | zero =>
    have he : OrderedWienerCompletion.rectangleIntegral N 0 R =
        OrderedWienerFull.constant N 1 := by
      apply Lp.ext
      exact (OrderedWienerLinear.wordLp_ae_eq N R.left R.right R.ordered R.separated 0
        R.site).trans (OrderedWienerFull.constant_ae_eq N 1).symm
    rw [he, ← OrderedWienerFull.integral_scalarKernel G N 1]
    exact WienerDamping.damping_integral G N r 0 _
  | succ n =>
    rw [← OrderedWienerCompatibility.integral_rectangle G N (n + 1) (Nat.succ_pos n) R]
    exact WienerDamping.damping_integral G N r (n + 1) _

/-- Literal independent-copy Mehler averaging equals the constructed damping on each rectangle. -/
theorem damping_rectangle_ae (r : ℝ≥0) (n : ℕ)
    (R : OrderedWienerCompletion.Rectangle V) :
    WienerDamping.damping G N r (OrderedWienerCompletion.rectangleIntegral N n R) =ᵐ[μ]
      (fun ω ↦ ∫ z, mixedWord N R (Real.exp (-(r : ℝ)))
        (Real.sqrt (1 - Real.exp (-(r : ℝ)) ^ 2)) ω n z ∂μ) := by
  rw [damping_rectangle]
  filter_upwards [Lp.coeFn_smul (Real.exp (-((n : ℝ) * r)))
    (OrderedWienerCompletion.rectangleIntegral N n R),
    OrderedWienerLinear.wordLp_ae_eq N R.left R.right R.ordered R.separated n R.site]
    with ω hs hw
  rw [hs, integral_mixedWord]
  change Real.exp (-((n : ℝ) * r)) *
    OrderedWienerLinear.wordLp N R.left R.right R.ordered R.separated n R.site ω = _
  rw [hw]
  simp only [← Real.exp_nat_mul]
  congr 2
  ring

/-- A finite presentation may contain signed coefficients, arbitrary grids and mixed orders. -/
def polynomial (f : (ℕ × OrderedWienerCompletion.Rectangle V) →₀ ℝ) : Lp ℝ 2 μ :=
  f.sum (fun k q ↦ q • OrderedWienerCompletion.rectangleIntegral N k.1 k.2)

/-- The literal copied-noise polynomial before integration over the independent sample. -/
def mixedPolynomial (f : (ℕ × OrderedWienerCompletion.Rectangle V) →₀ ℝ)
    (c d : ℝ) (ω z : Ω) : ℝ :=
  f.sum (fun k q ↦ q * mixedWord N k.2 c d ω k.1 z)

/-- All finite copied-polynomial sections are square integrable, including cancellations. -/
theorem memLp_mixedPolynomial (f : (ℕ × OrderedWienerCompletion.Rectangle V) →₀ ℝ)
    (c d : ℝ) (ω : Ω) : MemLp (mixedPolynomial N f c d ω) 2 μ := by
  classical
  exact memLp_finsetSum _ (fun k _ ↦ (memLp_mixedWord N k.2 c d ω k.1).const_mul (f k))

/-- The actual independent-copy integral commutes with the signed finite expansion. -/
theorem integral_mixedPolynomial_sum (f : (ℕ × OrderedWienerCompletion.Rectangle V) →₀ ℝ)
    (c d : ℝ) (ω : Ω) :
    (∫ z, mixedPolynomial N f c d ω z ∂μ) =
      f.sum (fun k q ↦ q * ∫ z, mixedWord N k.2 c d ω k.1 z ∂μ) := by
  classical
  have := N.gaussian.isProbabilityMeasure
  unfold mixedPolynomial Finsupp.sum
  rw [integral_finsetSum _ (fun k _ ↦
    ((memLp_mixedWord N k.2 c d ω k.1).integrable (by norm_num)).const_mul (f k))]
  exact Finset.sum_congr rfl (fun _ _ ↦ integral_const_mul _ _)

/-- Copied averaging on actual finite chronological Gaussian polynomials is spectral damping.
This identifies the action on sums, but asserts no L²-to-Lp contraction on those sums. -/
theorem damping_polynomial_ae (r : ℝ≥0)
    (f : (ℕ × OrderedWienerCompletion.Rectangle V) →₀ ℝ) :
    WienerDamping.damping G N r (polynomial N f) =ᵐ[μ]
      (fun ω ↦ ∫ z, mixedPolynomial N f (Real.exp (-(r : ℝ)))
        (Real.sqrt (1 - Real.exp (-(r : ℝ)) ^ 2)) ω z ∂μ) := by
  classical
  simp only [integral_mixedPolynomial_sum, polynomial, Finsupp.sum, map_sum, map_smul]
  have he (k : ℕ × OrderedWienerCompletion.Rectangle V) :
      (fun ω ↦ (f k • WienerDamping.damping G N r
        (OrderedWienerCompletion.rectangleIntegral N k.1 k.2)) ω) =ᵐ[μ]
      (fun ω ↦ f k * ∫ z, mixedWord N k.2 (Real.exp (-(r : ℝ)))
        (Real.sqrt (1 - Real.exp (-(r : ℝ)) ^ 2)) ω k.1 z ∂μ) := by
    filter_upwards [Lp.coeFn_smul (f k)
      (WienerDamping.damping G N r (OrderedWienerCompletion.rectangleIntegral N k.1 k.2)),
      damping_rectangle_ae N G r k.1 k.2] with ω hs hd
    rw [hs]
    change f k * _ = f k * _
    rw [hd]
  filter_upwards [Lp.coeFn_fun_finsetSum f.support (fun k ↦ f k •
    WienerDamping.damping G N r (OrderedWienerCompletion.rectangleIntegral N k.1 k.2)),
    eventuallyEq_sum (s := f.support) (fun k _ ↦ he k)] with ω hs hh
  simp only [Finset.sum_apply] at hh
  exact hs.trans hh

include G in
/-- Averaging respects equality of actual L² polynomial classes, including covariance-null sums. -/
theorem integral_mixedPolynomial_ae_of_polynomial_eq (r : ℝ≥0)
    (f g : (ℕ × OrderedWienerCompletion.Rectangle V) →₀ ℝ)
    (h : polynomial N f = polynomial N g) :
    (fun ω ↦ ∫ z, mixedPolynomial N f (Real.exp (-(r : ℝ)))
      (Real.sqrt (1 - Real.exp (-(r : ℝ)) ^ 2)) ω z ∂μ) =ᵐ[μ]
    (fun ω ↦ ∫ z, mixedPolynomial N g (Real.exp (-(r : ℝ)))
      (Real.sqrt (1 - Real.exp (-(r : ℝ)) ^ 2)) ω z ∂μ) := by
  have hf := damping_polynomial_ae N G r f
  have hg := damping_polynomial_ae N G r g
  rw [h] at hf
  exact hf.symm.trans hg

end PAM.WienerMehlerPolynomial

module

public import PAM.StochasticConvolutionEnergy
public import PAM.VolterraLaplace
public import PAM.PicardLiteralChaos

/-!
# Literal chaos Laplace estimates and the renewal refinement

The actual Picard energies obey the original absolute-covariance convolution
iteration. All graph analytic hypotheses are discharged from the finite
extended covariance diagonal. The factorial branch is the unchanged earlier proof.
-/

@[expose] public section
open MeasureTheory Set
open scoped NNReal
noncomputable section
set_option maxHeartbeats 1000000
namespace PAM.PicardLiteralLaplace

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [μ.IsComplete]
variable (G : LocallyFiniteGraph.WeightedGraph V) (N : IntrinsicSimpleIntegral.Noise Ω V μ)

/-- The signed largest-time recursion is an identity of actual literal tensor energies. -/
theorem factorial_norm_succ_eq (β L : ℝ) (hL : 0 ≤ L) (hd : ∀ y, N.covariance y y ≤ L)
    (f : G.Bounded) (n : ℕ) (t : ℝ≥0) (x : V) :
    ((n + 1).factorial : ℝ) * ‖PicardLiteralTensor.symmetric G N β f (n + 1) t x‖ ^ 2 =
      β ^ 2 * ∫ s in Ioc 0 t, ∑' p : V × V,
        G.heatTransitionKernel ((t : ℝ) - s) x p.1 *
          G.heatTransitionKernel ((t : ℝ) - s) x p.2 * N.covariance p.1 p.2 *
            ((n.factorial : ℝ) * inner ℝ (PicardLiteralTensor.symmetric G N β f n s p.1)
              (PicardLiteralTensor.symmetric G N β f n s p.2))
        ∂HilbertStepEnergy.timeMeasure := by
  rw [← OrderedWienerFull.norm_integral_sq,
    PicardLiteralIdentification.integral_symmetric_eq_term G N β L hL hd,
    PicardConstruction.term, PicardConstruction.convolutionField_sectionLp,
    StochasticConvolutionEnergy.norm_convolution_sq_eq G N _ β L hL hd t x,
    ← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun s ↦ by
    dsimp only
    rw [← tsum_mul_left]
    apply tsum_congr
    intro p
    rw [← OrderedWienerFull.inner_integral,
      PicardLiteralIdentification.integral_symmetric_eq_term G N β L hL hd,
      PicardLiteralIdentification.integral_symmetric_eq_term G N β L hL hd]
    unfold StochasticConvolutionEnergy.signed
    ring)

/-- The actual Picard terms satisfy the integrated convolution-power bound.
The time kernel is the original supremum of absolute double heat rows. -/
theorem term_norm_le_iterate (β L : ℝ) (hL : 0 ≤ L) (hd : ∀ y, N.covariance y y ≤ L)
    (f : G.Bounded) (ρ : ℝ) (hρ : 0 < ρ) (n : ℕ) (t : ℝ≥0) (x : V) :
    ‖(PicardConstruction.term G N β L hL hd f n).sectionLp t x‖ ^ 2 ≤
      ‖f‖ ^ 2 * (β ^ 2) ^ n *
        VolterraLaplace.iterate (HeatAbsoluteCovariance.kernel G N.covariance) n t := by
  let k := HeatAbsoluteCovariance.kernel G N.covariance
  have he := StochasticConvolutionEnergy.abs_covariance_le G N L hL hd
  have hm := HeatAbsoluteCovariance.measurable_kernel G N.covariance L hL he
  have hk : ∀ r ≥ 0, 0 ≤ k r := fun r _ ↦ HeatAbsoluteCovariance.kernel_nonneg G N.covariance r
  have hi : ∀ r ≥ 0, IntegrableOn k (Ioc 0 r) :=
    fun r _ ↦ HeatAbsoluteCovariance.integrableOn_kernel G N.covariance L hL he r
  have hLap := HeatAbsoluteCovariance.integrable_laplace G N.covariance L ρ hL hρ he
  induction n generalizing t x with
  | zero =>
    rw [PicardConstruction.term, MildSolution.heatField_sectionLp]
    simpa only [VolterraLaplace.iterate, pow_zero, mul_one] using
      BoundedStochasticConvolution.norm_heatTerm_sq_le G N f t x
  | succ n ih =>
    let C := ‖f‖ ^ 2 * (β ^ 2) ^ n
    let B : ℝ≥0 → ℝ := fun s ↦ C * VolterraLaplace.iterate k n s
    have hC : 0 ≤ C := mul_nonneg (sq_nonneg _) (pow_nonneg (sq_nonneg _) n)
    have hBi : IntegrableOn (fun s : ℝ≥0 ↦ k ((t : ℝ) - s) * B s) (Ioc 0 t)
        HilbertStepEnergy.timeMeasure := by
      have hlocal := VolterraLaplace.integrable_convolution k (VolterraLaplace.iterate k n)
        ρ (VolterraLaplace.laplace k ρ ^ n) t t.coe_nonneg hk
        (VolterraLaplace.measurable_iterate k hm n) (hi t t.coe_nonneg) (fun s hs ↦ by
          rw [Real.norm_of_nonneg (VolterraLaplace.iterate_nonneg k hk n s)]
          simpa only [mul_comm] using
            VolterraLaplace.iterate_le k ρ hρ.le hm hk hi hLap n s hs.1.le)
      have htransport := (NNRealTimeIntegral.integrableOn_Ioc_iff
        (fun s ↦ C * (k ((t : ℝ) - s) * VolterraLaplace.iterate k n s)) 0 t).mpr
          (hlocal.const_mul C)
      convert htransport using 1
      ext s
      dsimp only [B]
      ring
    rw [PicardConstruction.term, PicardConstruction.convolutionField_sectionLp]
    apply (StochasticConvolutionEnergy.norm_convolution_sq_le G N _ β L hL hd t x B
      (fun s _ ↦ mul_nonneg hC (VolterraLaplace.iterate_nonneg k hk n s))
      hBi (fun s _ y ↦ ih s y)).trans_eq
    have heq : (fun s : ℝ≥0 ↦ k ((t : ℝ) - s) * B s) =
        (fun s : ℝ≥0 ↦ C * (k ((t : ℝ) - s) * VolterraLaplace.iterate k n s)) := by
      funext s
      dsimp only [B]
      ring
    change β ^ 2 * (∫ s in Ioc 0 t, k ((t : ℝ) - s) * B s
      ∂HilbertStepEnergy.timeMeasure) = _
    rw [heq, integral_const_mul,
      NNRealTimeIntegral.integral_Ioc (fun s ↦ k ((t : ℝ) - s) * VolterraLaplace.iterate k n s)]
    change β ^ 2 * (C * VolterraLaplace.iterate k (n + 1) t) = _
    dsimp only [C]
    rw [pow_succ]
    ring

/-- The convolution iteration itself applies to the actual literal symmetric tensor. -/
theorem factorial_norm_le_iterate (β : ℝ) (f : G.Bounded)
    (hfin : Covariance.diagonalBound N.covariance < ⊤) (ρ : ℝ) (hρ : 0 < ρ)
    (n : ℕ) (t : ℝ≥0) (x : V) :
    (n.factorial : ℝ) * ‖PicardLiteralTensor.symmetric G N β f n t x‖ ^ 2 ≤
      ‖f‖ ^ 2 * (β ^ 2) ^ n *
        VolterraLaplace.iterate (HeatAbsoluteCovariance.kernel G N.covariance) n t := by
  rw [PicardLiteralChaos.factorial_norm_eq_term G N β f hfin]
  exact term_norm_le_iterate G N β _ Covariance.toReal_diagonalBound_nonneg
    (Covariance.diag_le_toReal_diagonalBound hfin) f ρ hρ n t x

/-- The Laplace branch of the chaos estimate for the actual literal symmetric tensor. -/
theorem factorial_norm_le_laplace (β : ℝ) (f : G.Bounded)
    (hfin : Covariance.diagonalBound N.covariance < ⊤) (ρ : ℝ) (hρ : 0 < ρ)
    (n : ℕ) (t : ℝ≥0) (x : V) :
    (n.factorial : ℝ) * ‖PicardLiteralTensor.symmetric G N β f n t x‖ ^ 2 ≤
      ‖f‖ ^ 2 * (β ^ 2) ^ n * (Real.exp (ρ * t) *
        VolterraLaplace.laplace (HeatAbsoluteCovariance.kernel G N.covariance) ρ ^ n) := by
  let L := (Covariance.diagonalBound N.covariance).toReal
  have hL : 0 ≤ L := Covariance.toReal_diagonalBound_nonneg
  have hd := Covariance.diag_le_toReal_diagonalBound hfin
  have he := StochasticConvolutionEnergy.abs_covariance_le G N L hL hd
  rw [PicardLiteralChaos.factorial_norm_eq_term G N β f hfin]
  apply (term_norm_le_iterate G N β L hL hd f ρ hρ n t x).trans
  exact mul_le_mul_of_nonneg_left
    (VolterraLaplace.iterate_le _ ρ hρ.le
      (HeatAbsoluteCovariance.measurable_kernel G N.covariance L hL he)
      (fun r _ ↦ HeatAbsoluteCovariance.kernel_nonneg G N.covariance r)
      (fun r _ ↦ HeatAbsoluteCovariance.integrableOn_kernel G N.covariance L hL he r)
      (HeatAbsoluteCovariance.integrable_laplace G N.covariance L ρ hL hρ he)
      n t t.coe_nonneg) (mul_nonneg (sq_nonneg _) (pow_nonneg (sq_nonneg _) n))

/-- Both branches of `lem:chaos-estimates`, with the original normalization. -/
theorem factorial_norm_le_min (β : ℝ) (f : G.Bounded)
    (hfin : Covariance.diagonalBound N.covariance < ⊤) (ρ : ℝ) (hρ : 0 < ρ)
    (n : ℕ) (t : ℝ≥0) (x : V) :
    (n.factorial : ℝ) * ‖PicardLiteralTensor.symmetric G N β f n t x‖ ^ 2 ≤
      ‖f‖ ^ 2 * (β ^ 2) ^ n * min
        (Real.exp (ρ * t) *
          VolterraLaplace.laplace (HeatAbsoluteCovariance.kernel G N.covariance) ρ ^ n)
        (((Covariance.diagonalBound N.covariance).toReal * t) ^ n / n.factorial) := by
  rw [mul_min_of_nonneg _ _ (mul_nonneg (sq_nonneg _) (pow_nonneg (sq_nonneg _) n))]
  apply le_min (factorial_norm_le_laplace G N β f hfin ρ hρ n t x)
  have h := PicardLiteralChaos.factorial_norm_le G N β f hfin n t x
  convert h using 1
  rw [mul_pow]
  ring

/-- The geometric-sum refinement `eq:L2-renewal-bound` for every actual mild solution. -/
theorem solution_secondMoment_le_renewal (β : ℝ) (f : G.Bounded)
    (hfin : Covariance.diagonalBound N.covariance < ⊤) (ρ : ℝ) (hρ : 0 < ρ)
    (hsmall : β ^ 2 * VolterraLaplace.laplace
      (HeatAbsoluteCovariance.kernel G N.covariance) ρ < 1)
    (U : MildSolution.Solution G N f β) (t : ℝ≥0) (x : V) :
    (∫ ω, U.value t x ω ^ 2 ∂μ) ≤ ‖f‖ ^ 2 * Real.exp (ρ * t) /
      (1 - β ^ 2 * VolterraLaplace.laplace (HeatAbsoluteCovariance.kernel G N.covariance) ρ) := by
  rw [PicardLiteralChaos.solution_secondMoment_eq_tsum G N β f hfin U t x]
  exact VolterraLaplace.tsum_le_geometric _ _ _ _ _ _ (sq_nonneg _) (sq_nonneg _)
    (VolterraLaplace.laplace_nonneg _ ρ (fun r _ ↦
      HeatAbsoluteCovariance.kernel_nonneg G N.covariance r)) hsmall
    (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    (fun n ↦ factorial_norm_le_laplace G N β f hfin ρ hρ n t x)

/-- The same bound holds uniformly over vertices as an extended nonnegative supremum. -/
theorem solution_secondMoment_sup_le_renewal (β : ℝ) (f : G.Bounded)
    (hfin : Covariance.diagonalBound N.covariance < ⊤) (ρ : ℝ) (hρ : 0 < ρ)
    (hsmall : β ^ 2 * VolterraLaplace.laplace
      (HeatAbsoluteCovariance.kernel G N.covariance) ρ < 1)
    (U : MildSolution.Solution G N f β) (t : ℝ≥0) :
    (⨆ x, ENNReal.ofReal (∫ ω, U.value t x ω ^ 2 ∂μ)) ≤
      ENNReal.ofReal (‖f‖ ^ 2 * Real.exp (ρ * t) /
        (1 - β ^ 2 * VolterraLaplace.laplace
          (HeatAbsoluteCovariance.kernel G N.covariance) ρ)) :=
  iSup_le (fun x ↦ ENNReal.ofReal_le_ofReal
    (solution_secondMoment_le_renewal G N β f hfin ρ hρ hsmall U t x))

end PAM.PicardLiteralLaplace

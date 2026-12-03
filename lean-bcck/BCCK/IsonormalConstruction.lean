module

public import PAM.CountableNoiseHilbert
public import PAM.ProbabilityCompletion
public import PAM.GaussianL2Closure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # An actual completed product Gaussian probability space

Independent standard Gaussian coordinates are constructed by the product measure,
then transported to its actual measure completion. Their L² classes, rather
than spatial point vectors, will realize the abstract noise Hilbert space.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped Classical Topology ENNReal BigOperators

noncomputable section

namespace BCCK.IsonormalConstruction

variable (ι : Type*)

/-- The actual standard Gaussian product measure, including empty and finite index types. -/
def rawLaw : Measure (ι → ℝ) := Measure.infinitePi (fun _ : ι ↦ gaussianReal 0 1)

instance : IsProbabilityMeasure (rawLaw ι) := inferInstanceAs
  (IsProbabilityMeasure (Measure.infinitePi (fun _ : ι ↦ gaussianReal 0 1)))

/-- The same product sample points with the completed sigma algebra. -/
abbrev Sample := NullMeasurableSpace (ι → ℝ) (rawLaw ι)

/-- A complete probability measure on the actual Gaussian product sample space. -/
def law : Measure (Sample ι) := (rawLaw ι).completion

instance : IsProbabilityMeasure (law ι) := inferInstanceAs
  (IsProbabilityMeasure (rawLaw ι).completion)

instance : (law ι).IsComplete := inferInstanceAs ((rawLaw ι).completion.IsComplete)

/-- The i-th standard Gaussian observable on the completed product space. -/
def coordinate (i : ι) (ω : Sample ι) : ℝ := ω i

/-- Coordinate evaluation remains measurable on the larger completed sigma algebra. -/
theorem measurable_coordinate (i : ι) : Measurable (coordinate ι i) :=
  (measurable_pi_apply i).comp (PAM.ProbabilityCompletion.measurable_forget (rawLaw ι))

/-- Completion preserves each exact standard Gaussian marginal. -/
theorem coordinate_law (i : ι) : HasLaw (coordinate ι i) (gaussianReal 0 1) (law ι) :=
  ((measurePreserving_eval_infinitePi (fun _ : ι ↦ gaussianReal 0 1) i).comp
    (PAM.ProbabilityCompletion.measurePreserving_forget (rawLaw ι))).hasLaw

/-- The constructed coordinates have genuine Gaussian laws. -/
theorem gaussian_coordinate (i : ι) : HasGaussianLaw (coordinate ι i) (law ι) :=
  (coordinate_law ι i).hasGaussianLaw

/-- All constructed Gaussian coordinates are independent, including on the completed space. -/
theorem independent_coordinates : iIndepFun (coordinate ι) (law ι) := by
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map (measurable_coordinate ι)).mpr
  have hmap : (law ι).map (fun ω i ↦ coordinate ι i ω) = rawLaw ι :=
    (PAM.ProbabilityCompletion.measurePreserving_forget (rawLaw ι)).map_eq
  rw [hmap]
  simp_rw [(coordinate_law ι _).map_eq]
  rfl

/-- Each coordinate has mean zero on the original completed product measure. -/
theorem mean_coordinate (i : ι) : (∫ ω, coordinate ι i ω ∂law ι) = 0 := by
  rw [(coordinate_law ι i).integral_eq, integral_id_gaussianReal]

/-- Each coordinate has variance exactly one. -/
theorem variance_coordinate (i : ι) : variance (coordinate ι i) (law ι) = 1 := by
  rw [(coordinate_law ι i).variance_eq, variance_id_gaussianReal]
  rfl

/-- An actual L² coordinate class, justified by its Gaussian moment bound. -/
def coordinateL2 (i : ι) : Lp ℝ 2 (law ι) :=
  (gaussian_coordinate ι i).memLp_two.toLp (coordinate ι i)

/-- The L² representative equals the actual coordinate almost everywhere. -/
theorem coordinateL2_ae (i : ι) :
    (coordinateL2 ι i : Sample ι → ℝ) =ᵐ[law ι] coordinate ι i :=
  (gaussian_coordinate ι i).memLp_two.coeFn_toLp

/-- The constructed coordinates have precisely the Kronecker covariance pairing. -/
theorem inner_coordinateL2 (i j : ι) :
    inner ℝ (coordinateL2 ι i) (coordinateL2 ι j) = if i = j then 1 else 0 := by
  classical
  rw [PAM.L2Pairing.inner_eq_integral_mul]
  have hae : (fun ω ↦ coordinateL2 ι i ω * coordinateL2 ι j ω) =ᵐ[law ι]
      (fun ω ↦ coordinate ι i ω * coordinate ι j ω) :=
    (coordinateL2_ae ι i).mul (coordinateL2_ae ι j)
  rw [integral_congr_ae hae]
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    have hv := variance_eq_sub (gaussian_coordinate ι i).memLp_two
    rw [variance_coordinate, mean_coordinate] at hv
    simpa only [zero_pow (by norm_num : 2 ≠ 0), sub_zero, pow_two, Pi.mul_apply] using hv.symm
  · rw [ite_eq_right hij, (independent_coordinates ι).indepFun hij |>.integral_fun_mul_eq_mul_integral
      (measurable_coordinate ι i).aestronglyMeasurable
      (measurable_coordinate ι j).aestronglyMeasurable, mean_coordinate, zero_mul]

/-- The coordinate classes form an actual orthonormal family in real L². -/
theorem orthonormal_coordinates : Orthonormal ℝ (coordinateL2 ι) := by
  classical
  exact orthonormal_iff_ite.mpr (inner_coordinateL2 ι)

/-- Actual unconditional L² Gaussian coordinate summation is a linear isometry. -/
def sequenceIsometry : lp (fun _ : ι ↦ ℝ) 2 →ₗᵢ[ℝ] Lp ℝ 2 (law ι) :=
  (orthonormal_coordinates ι).orthogonalFamily.linearIsometry

/-- Independent Gaussian coordinates have actual jointly Gaussian finite laws. -/
theorem gaussian_coordinates : IsGaussianProcess (coordinate ι) (law ι) where
  hasGaussianLaw I :=
    ((independent_coordinates ι).precomp Subtype.val_injective).hasGaussianLaw
      (fun i : I ↦ gaussian_coordinate ι i)

/-- Representatives of finite L² coordinate combinations are the corresponding finite observables. -/
theorem finite_sum_ae (a : ι → ℝ) (s : Finset ι) :
    ((∑ i ∈ s, a i • coordinateL2 ι i : Lp ℝ 2 (law ι)) : Sample ι → ℝ) =ᵐ[law ι]
      (fun ω ↦ ∑ i ∈ s, a i * coordinate ι i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℝ 2 (law ι)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have hscalar := (Lp.coeFn_smul (a i) (coordinateL2 ι i)).trans
      ((coordinateL2_ae ι i).const_smul (a i))
    have hsum := (Lp.coeFn_add (a i • coordinateL2 ι i)
      (∑ j ∈ s, a j • coordinateL2 ι j)).trans (hscalar.add ih)
    filter_upwards [hsum] with ω hω
    change (a i • coordinateL2 ι i + ∑ j ∈ s, a j • coordinateL2 ι j) ω =
      a i * coordinate ι i ω + ∑ j ∈ s, a j * coordinate ι j ω at hω
    simpa only [Finset.sum_insert hi] using hω

/-- Every actual finite coordinate combination is Gaussian, with its genuine joint law used. -/
theorem gaussian_finite_sum (a : ι → ℝ) (s : Finset ι) :
    HasGaussianLaw ((∑ i ∈ s, a i • coordinateL2 ι i : Lp ℝ 2 (law ι)) : Sample ι → ℝ)
      (law ι) := by
  have h := ((gaussian_coordinates ι).smul a).hasGaussianLaw_fun_sum (I := s)
  exact h.congr (by simpa only [smul_eq_mul] using (finite_sum_ae ι a s).symm)

/-- Every actual finite coordinate combination is centered. -/
theorem mean_finite_sum (a : ι → ℝ) (s : Finset ι) :
    (∫ ω, (∑ i ∈ s, a i • coordinateL2 ι i : Lp ℝ 2 (law ι)) ω ∂law ι) = 0 := by
  rw [integral_congr_ae (finite_sum_ae ι a s), integral_finsetSum s]
  · simp only [integral_const_mul, mean_coordinate, mul_zero, Finset.sum_const_zero]
  · intro i _
    exact (gaussian_coordinate ι i).integrable.const_mul (a i)

variable {ι} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A supplied Hilbert basis transfers the actual coordinate isometry to its original Hilbert space. -/
def realization (b : HilbertBasis ι ℝ H) : H →ₗᵢ[ℝ] Lp ℝ 2 (law ι) :=
  (sequenceIsometry ι).comp b.repr.toLinearIsometry

/-- The realization is the actual unconditional L² sum of Gaussian coordinates. -/
theorem hasSum_realization (b : HilbertBasis ι ℝ H) (h : H) :
    HasSum (fun i ↦ b.repr h i • coordinateL2 ι i) (realization b h) := by
  simpa only [LinearIsometry.toSpanSingleton_apply, realization, sequenceIsometry,
    LinearIsometry.coe_comp, Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry] using
    (orthonormal_coordinates ι).orthogonalFamily.hasSum_linearIsometry (b.repr h)

/-- Gaussianity is proved for the full constructed Hilbert realization by actual L² convergence. -/
theorem gaussian_realization (b : HilbertBasis ι ℝ H) (h : H) :
    HasGaussianLaw (realization b h : Sample ι → ℝ) (law ι) := by
  let sums : Set (Lp ℝ 2 (law ι)) :=
    range (fun s : Finset ι ↦ ∑ i ∈ s, b.repr h i • coordinateL2 ι i)
  have hclosure : realization b h ∈ closure sums :=
    mem_closure_of_tendsto (hasSum_realization b h)
      (Eventually.of_forall (fun s ↦ mem_range_self s))
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp hclosure
  apply PAM.GaussianL2Closure.hasGaussianLaw_of_tendsto u (realization b h) ht
  intro n
  obtain ⟨s, hs⟩ := hu n
  rw [← hs]
  exact gaussian_finite_sum ι (fun i ↦ b.repr h i) s

/-- The entire Hilbert realization is centered, by continuity of actual L² expectation. -/
theorem mean_realization (b : HilbertBasis ι ℝ H) (h : H) :
    (∫ ω, realization b h ω ∂law ι) = 0 := by
  have ht := PAM.L2StochasticLimit.tendsto_integral
    (fun s : Finset ι ↦ ∑ i ∈ s, b.repr h i • coordinateL2 ι i)
    (realization b h) (hasSum_realization b h)
  apply tendsto_nhds_unique ht
  simpa only [mean_finite_sum] using
    (tendsto_const_nhds : Tendsto (fun _ : Finset ι ↦ (0 : ℝ)) (SummationFilter.unconditional ι).filter (𝓝 0))

/-- Each full realization has exactly the source's centered Gaussian variance. -/
theorem realization_law (b : HilbertBasis ι ℝ H) (h : H) :
    (law ι).map (realization b h : Sample ι → ℝ) = gaussianReal 0 (‖h‖ ^ 2).toNNReal := by
  rw [PAM.GaussianL2Closure.map_eq_gaussianReal_of_mean_zero _
    (gaussian_realization b h) (mean_realization b h), (realization b).norm_map]

/-- The covariance is the exact original Hilbert inner product. -/
theorem covariance_realization (b : HilbertBasis ι ℝ H) (h g : H) :
    (∫ ω, realization b h ω * realization b g ω ∂law ι) = inner ℝ h g := by
  rw [← PAM.L2Pairing.inner_eq_integral_mul, (realization b).inner_map_map]

/-- Additivity is exact in L² and hence holds for the chosen random representatives a.s. -/
theorem realization_add_ae (b : HilbertBasis ι ℝ H) (h g : H) :
    (realization b (h + g) : Sample ι → ℝ) =ᵐ[law ι]
      (fun ω ↦ realization b h ω + realization b g ω) := by
  rw [map_add]
  exact Lp.coeFn_add (realization b h) (realization b g)

/-- Scalar linearity has the corresponding exact a.s. representative interpretation. -/
theorem realization_smul_ae (b : HilbertBasis ι ℝ H) (a : ℝ) (h : H) :
    (realization b (a • h) : Sample ι → ℝ) =ᵐ[law ι]
      (fun ω ↦ a * realization b h ω) := by
  rw [map_smul]
  exact Lp.coeFn_smul a (realization b h)

/-- Any finite scalar projection of the constructed Hilbert family is Gaussian. -/
theorem jointly_gaussian_realization (b : HilbertBasis ι ℝ H) :
    IsGaussianProcess (fun h : H ↦ (realization b h : Sample ι → ℝ)) (law ι) where
  hasGaussianLaw I := by
    classical
    let V : Sample ι → I → ℝ := fun ω i ↦ realization b i ω
    have hV : AEMeasurable V (law ι) :=
      AEMeasurable.of_eval (fun i ↦ (Lp.aestronglyMeasurable (realization b i)).aemeasurable)
    refine ⟨hV, isGaussian_of_isGaussian_map (fun L ↦ ?_)⟩
    let a : I → ℝ := fun i ↦ L (fun j ↦ if i = j then 1 else 0)
    let v : H := ∑ i : I, a i • (i : H)
    have hlin : realization b v = ∑ i : I, a i • realization b i := by
      simp only [v, map_sum, map_smul]
    have hs := (Lp.coeFn_finsetSum Finset.univ (fun i : I ↦ a i • realization b i)).trans
      (eventuallyEq_sum (fun i _ ↦ Lp.coeFn_smul (a i) (realization b i)))
    rw [← hlin] at hs
    have hprojection : (realization b v : Sample ι → ℝ) =ᵐ[law ι] (L ∘ V) := by
      filter_upwards [hs] with ω hω
      have hω' : realization b v ω = ∑ i : I, a i * realization b i ω := by
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hω
      change realization b v ω = L (V ω)
      have hL := L.toLinearMap.pi_apply_eq_sum_univ (V ω)
      have hL' : L (V ω) = ∑ i : I, V ω i • L (fun j ↦ if i = j then 1 else 0) := hL
      exact hω'.trans (by simpa only [a, V, smul_eq_mul, mul_comm] using hL'.symm)
    change IsGaussian (((law ι).map V).map L)
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hV]
    exact ((gaussian_realization b v).congr hprojection).isGaussian_map

/-- Every separable real Hilbert space has an actual countably indexed realization on a complete
Gaussian product probability space. No noise-existence premise is supplied. -/
theorem exists_countable_realization [CompleteSpace H] [SeparableSpace H] :
    ∃ (s : Set H) (_ : Countable s) (b : HilbertBasis s ℝ H),
      IsGaussianProcess (fun h : H ↦ (realization b h : Sample s → ℝ)) (law s) ∧
      (∀ h : H, (∫ ω, realization b h ω ∂law s) = 0) ∧
      (∀ h g : H, (∫ ω, realization b h ω * realization b g ω ∂law s) = inner ℝ h g) := by
  obtain ⟨s, hs, ⟨b⟩⟩ := PAM.CountableNoiseHilbert.exists_countable_basis (H := H)
  exact ⟨s, hs, b, jointly_gaussian_realization b, mean_realization b,
    covariance_realization b⟩

end BCCK.IsonormalConstruction

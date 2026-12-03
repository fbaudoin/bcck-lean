module

public import PAM.RefinedStochasticIntegral
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Quotient.Basic
public import PAM.SimpleIntegralCompletion
public import PAM.L2StochasticLimit

/-!
# The intrinsic integral of finite predictable step fields

Formal finite linear combinations of admissible elementary fields are first
identified when their actual fields agree. The stochastic integral descends
through this identification by common endpoint refinement, before identifying
any further covariance-null directions. No bounded coefficient or covariance
hypothesis enters the construction.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators Classical

namespace PAM.IntrinsicSimpleIntegral

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The full centered spatial Gaussian law, with its original raw covariance.
Ambient completeness is kept as a separate explicit instance. -/
structure Noise (Ω V : Type*) [MeasurableSpace Ω] (μ : Measure Ω) where
  W : ℝ≥0 → V → Ω → ℝ
  covariance : V → V → ℝ
  measurable : ∀ t x, Measurable (W t x)
  gaussian : IsGaussianProcess (fun p : ℝ≥0 × V ↦ W p.1 p.2) μ
  centered : ∀ t x, (∫ ω, W t x ω ∂μ) = 0
  moment : ∀ s t x y,
    (∫ ω, W s x ω * W t y ω ∂μ) = min (s : ℝ) t * covariance x y

variable [μ.IsComplete]

/-- An elementary predictable field with an arbitrary square-integrable
coefficient measurable at its left endpoint. -/
structure Atom (N : Noise Ω V μ) where
  left : ℝ≥0
  right : ℝ≥0
  ordered : left ≤ right
  site : V
  coefficient : Ω → ℝ
  measurable : Measurable[
    SpatialNoiseFiltration.completedNatural N.W N.measurable μ left] coefficient
  memLp : MemLp coefficient 2 μ

variable (N : Noise Ω V μ)

/-- Actual elementary spatial field, including its `(left,right]` endpoints. -/
noncomputable def atomField (A : Atom N) : ℝ≥0 → V → Ω → ℝ :=
  fun t x ω ↦ if A.site = x then
    PredictableStep.step A.left A.right A.coefficient t ω else 0

/-- Actual elementary stochastic increment. -/
def atomIntegral (A : Atom N) : Ω → ℝ :=
  fun ω ↦ A.coefficient ω * (N.W A.right A.site ω - N.W A.left A.site ω)

/-- The free real vector space of finite elementary presentations. -/
abbrev Raw := Atom N →₀ ℝ

/-- Evaluation of a formal presentation as an actual predictable field. -/
noncomputable def processMap : Raw N →ₗ[ℝ] (ℝ≥0 → V → Ω → ℝ) :=
  Finsupp.linearCombination ℝ (atomField N)

/-- Evaluation of a formal presentation as an actual increment sum. -/
noncomputable def rawIntegralMap : Raw N →ₗ[ℝ] (Ω → ℝ) :=
  Finsupp.linearCombination ℝ (atomIntegral N)

/-- The scalar-weighted support presentation is the actual field evaluation. -/
theorem processMap_eq_field (r : Raw N) :
    processMap N r = RefinedStochasticIntegral.field r.support Atom.left Atom.right
      Atom.site (fun A ω ↦ r A * A.coefficient ω) := by
  ext t x ω
  simp only [processMap, Finsupp.linearCombination_apply, Finsupp.sum,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, atomField,
    RefinedStochasticIntegral.field]
  apply Finset.sum_congr rfl
  intro A hA
  by_cases hy : A.site = x
  · simp only [hy, ite_true, PredictableStep.step]
    by_cases ht : t ∈ Set.Ioc A.left A.right <;> simp [ht]
  · simp [hy]

/-- The scalar-weighted support presentation is the actual increment sum. -/
theorem rawIntegralMap_eq_sum (r : Raw N) :
    rawIntegralMap N r = SimpleStochasticIntegral.sumIntegral r.support
      (fun A ω ↦ r A * A.coefficient ω)
      (fun A ω ↦ N.W A.right A.site ω - N.W A.left A.site ω) := by
  ext ω
  simp only [rawIntegralMap, Finsupp.linearCombination_apply, Finsupp.sum,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, atomIntegral,
    SimpleStochasticIntegral.sumIntegral, mul_assoc]

/-- Genuine L² membership of every elementary stochastic increment is derived
from the full Gaussian law on the completed natural filtration. -/
theorem atomIntegral_memLp (A : Atom N) : MemLp (atomIntegral N A) 2 μ :=
  PredictableOrthogonality.step_memLp N.W N.covariance N.measurable N.gaussian
    N.centered N.moment A.ordered A.site A.coefficient A.measurable A.memLp

/-- Every finite formal presentation has a genuinely square-integrable output. -/
theorem rawIntegralMap_memLp (r : Raw N) : MemLp (rawIntegralMap N r) 2 μ := by
  rw [rawIntegralMap_eq_sum]
  apply memLp_finsetSum
  intro A hA
  simpa only [atomIntegral, mul_assoc] using
    (atomIntegral_memLp N A).const_mul (r A)

/-- The L² stochastic integral of formal elementary data. -/
noncomputable def integralMap : Raw N →ₗ[ℝ] Lp ℝ 2 μ where
  toFun r := (rawIntegralMap_memLp N r).toLp (rawIntegralMap N r)
  map_add' r s := by
    rw [← MemLp.toLp_add (rawIntegralMap_memLp N r) (rawIntegralMap_memLp N s)]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall (fun ω ↦ congrFun ((rawIntegralMap N).map_add r s) ω)
  map_smul' c r := by
    simp only [RingHom.id_apply]
    rw [← MemLp.toLp_const_smul c (rawIntegralMap_memLp N r)]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall
      (fun ω ↦ congrFun ((rawIntegralMap N).map_smul c r) ω)

/-- The chosen L² representative agrees almost everywhere with the finite sum. -/
theorem integralMap_ae_eq (r : Raw N) : integralMap N r =ᵐ[μ] rawIntegralMap N r :=
  (rawIntegralMap_memLp N r).coeFn_toLp

/-- A zero actual step field has zero actual increment sum. This is the
nontrivial presentation-independence step: common endpoint refinement has
already been constructed, rather than assumed as a premise. -/
theorem rawIntegralMap_eq_zero_of_processMap_eq_zero (r : Raw N)
    (hr : processMap N r = 0) : rawIntegralMap N r = 0 := by
  have hz : RefinedStochasticIntegral.field r.support Atom.left Atom.right Atom.site
      (fun (_ : Atom N) (_ : Ω) ↦ (0 : ℝ)) = 0 := by
    ext t x ω
    simp [RefinedStochasticIntegral.field, PredictableStep.step]
  have hf : RefinedStochasticIntegral.field r.support Atom.left Atom.right Atom.site
      (fun A ω ↦ r A * A.coefficient ω) =
      RefinedStochasticIntegral.field r.support Atom.left Atom.right Atom.site
        (fun (_ : Atom N) (_ : Ω) ↦ (0 : ℝ)) := by
    rw [← processMap_eq_field, hr, hz]
  have hi := RefinedStochasticIntegral.integral_eq_of_field_eq N.W
    r.support Atom.left Atom.right Atom.site (fun A ω ↦ r A * A.coefficient ω)
    r.support Atom.left Atom.right Atom.site (fun (_ : Atom N) (_ : Ω) ↦ (0 : ℝ))
    (fun A _ ↦ A.ordered) (fun A _ ↦ A.ordered) hf
  rw [← rawIntegralMap_eq_sum] at hi
  exact hi.trans (by ext ω; simp [SimpleStochasticIntegral.sumIntegral])

/-- The L² integral is independent of every formal presentation of the same
actual field. Its kernel containment follows from exact finite refinement. -/
theorem ker_processMap_le_ker_integralMap :
    (processMap N).ker ≤ (integralMap N).ker := by
  intro r hr
  rw [LinearMap.mem_ker] at hr ⊢
  apply Lp.ext
  have hz : rawIntegralMap N r =ᵐ[μ] (0 : Ω → ℝ) :=
    Filter.Eventually.of_forall (congrFun
      (rawIntegralMap_eq_zero_of_processMap_eq_zero N r hr))
  exact ((integralMap_ae_eq N r).trans hz).trans (Lp.coeFn_zero ℝ 2 μ).symm

/-- The real vector space of actual finite admissible step fields. The first
quotient identifies exact field equality, before covariance-null separation. -/
abbrev FieldSpace := Raw N ⧸ (processMap N).ker

/-- The canonical class of a finite elementary presentation as an actual field. -/
noncomputable def fieldClass : Raw N →ₗ[ℝ] FieldSpace N := (processMap N).ker.mkQ

/-- Equality in the first quotient means exactly equality of actual fields. -/
theorem fieldClass_eq_iff (r s : Raw N) :
    fieldClass N r = fieldClass N s ↔ processMap N r = processMap N s := by
  change Submodule.Quotient.mk r = Submodule.Quotient.mk s ↔ _
  rw [Submodule.Quotient.eq, LinearMap.mem_ker, map_sub, sub_eq_zero]

/-- The intrinsic L² simple integral, defined on fields using the proved
presentation-independence theorem. -/
noncomputable def intrinsicIntegral : FieldSpace N →ₗ[ℝ] Lp ℝ 2 μ :=
  (processMap N).ker.liftQ (integralMap N) (ker_processMap_le_ker_integralMap N)

/-- The intrinsic integral of a field is its actual finite increment sum in L². -/
theorem intrinsicIntegral_fieldClass (r : Raw N) :
    intrinsicIntegral N (fieldClass N r) = integralMap N r := rfl

/-- Separation by the intrinsic L² seminorm removes the covariance-null
directions of actual elementary fields. The covariance formula is proved below. -/
abbrev NullQuotient := SimpleIntegralCompletion.NullQuotient (intrinsicIntegral N)

/-- Actual Hilbert-norm completion of the covariance-null simple space. It is
not yet identified with all predictable integrands in the spatial Hilbert space. -/
abbrev Completed := SimpleIntegralCompletion.Completed (intrinsicIntegral N)

/-- The intrinsic simple integral on its covariance-null quotient. -/
noncomputable def quotientIntegral : NullQuotient N →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  SimpleIntegralCompletion.quotientIntegral (intrinsicIntegral N)

/-- The actual L²-valued linear isometric integral on the simple-space completion. -/
noncomputable def completedIntegral : Completed N →ₗᵢ[ℝ] Lp ℝ 2 μ :=
  SimpleIntegralCompletion.integral (intrinsicIntegral N)

/-- The canonical null class of a presented elementary field. -/
noncomputable def nullClass (r : Raw N) : NullQuotient N :=
  SeparationQuotient.mk
    (fieldClass N r : SimpleIntegralCompletion.Presented (intrinsicIntegral N))

/-- The completed integral agrees with every original finite increment sum. -/
theorem completedIntegral_nullClass (r : Raw N) :
    completedIntegral N (nullClass N r : Completed N) = integralMap N r :=
  SimpleIntegralCompletion.integral_mk (intrinsicIntegral N) (fieldClass N r)

/-- Exact norm preservation on the actual completed integrand space. -/
theorem norm_completedIntegral (h : Completed N) : ‖completedIntegral N h‖ = ‖h‖ :=
  (completedIntegral N).norm_map h

/-- The explicit common-grid covariance energy of a formal presentation. -/
noncomputable def energy (r : Raw N) (n : ℕ) (t : ℕ → ℝ≥0) (S : Finset V) : ℝ :=
  RefinedStochasticIntegral.energy (μ := μ) N.covariance r.support Atom.left Atom.right
    Atom.site (fun A ω ↦ r A * A.coefficient ω) n t S

/-- The induced integral norm is the original finite covariance energy on
every actual endpoint refinement. Thus its null directions have an explicit
covariance interpretation, independent of the stochastic output definition. -/
theorem norm_integralMap_sq_eq_energy (r : Raw N) (n : ℕ) (t : ℕ → ℝ≥0)
    (S : Finset V) (hy : ∀ A ∈ r.support, A.site ∈ S)
    (ht : StrictMonoOn t (Set.Iic n))
    (ha : ∀ A ∈ r.support, ∃ p ≤ n, t p = A.left)
    (hb : ∀ A ∈ r.support, ∃ p ≤ n, t p = A.right) :
    ‖integralMap N r‖ ^ 2 = energy N r n t S := by
  have hs := RefinedStochasticIntegral.memLp_mean_energy N.W N.covariance
    N.measurable N.gaussian N.centered N.moment r.support Atom.left Atom.right
    Atom.site (fun A ω ↦ r A * A.coefficient ω) (fun A _ ↦ A.ordered)
    (fun A _ ↦ A.measurable.const_mul (r A))
    (fun A _ ↦ A.memLp.const_mul (r A)) n t S hy ht ha hb
  rw [← rawIntegralMap_eq_sum] at hs
  calc
    ‖integralMap N r‖ ^ 2 = inner ℝ (integralMap N r) (integralMap N r) :=
      (real_inner_self_eq_norm_sq _).symm
    _ = ∫ ω, integralMap N r ω * integralMap N r ω ∂μ :=
      L2Pairing.inner_eq_integral_mul _ _
    _ = ∫ ω, (rawIntegralMap N r ω)^2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [integralMap_ae_eq N r] with ω hω
      simp only [hω, pow_two]
    _ = energy N r n t S := hs.2.2

/-- Equality of arbitrary null classes is exactly vanishing of the explicit
covariance energy of their difference on any common endpoint/site grid. -/
theorem nullClass_eq_iff_energy_sub_eq_zero (r s : Raw N)
    (n : ℕ) (t : ℕ → ℝ≥0) (S : Finset V)
    (hy : ∀ A ∈ (r - s).support, A.site ∈ S)
    (ht : StrictMonoOn t (Set.Iic n))
    (ha : ∀ A ∈ (r - s).support, ∃ p ≤ n, t p = A.left)
    (hb : ∀ A ∈ (r - s).support, ∃ p ≤ n, t p = A.right) :
    nullClass N r = nullClass N s ↔ energy N (r - s) n t S = 0 := by
  have h := SimpleIntegralCompletion.mk_eq_mk_iff_sq_norm_sub_eq_zero
    (intrinsicIntegral N) (fieldClass N r) (fieldClass N s)
  change nullClass N r = nullClass N s ↔
    ‖intrinsicIntegral N (fieldClass N r - fieldClass N s)‖ ^ 2 = 0 at h
  rw [h]
  rw [← map_sub, intrinsicIntegral_fieldClass,
    norm_integralMap_sq_eq_energy N (r - s) n t S hy ht ha hb]

/-- Every completed elementary integrand has actual finite admissible
presentations approaching it, whose actual L² integrals converge. -/
theorem exists_raw_approximation (h : Completed N) :
    ∃ r : ℕ → Raw N,
      Filter.Tendsto (fun k ↦ (nullClass N (r k) : Completed N))
        Filter.atTop (nhds h) ∧
      Filter.Tendsto (fun k ↦ integralMap N (r k))
        Filter.atTop (nhds (completedIntegral N h)) := by
  obtain ⟨u, hu, hi⟩ :=
    SimpleIntegralCompletion.exists_simple_approximation (intrinsicIntegral N) h
  have hs : ∀ k, ∃ r : Raw N, fieldClass N r = u k :=
    fun k ↦ (processMap N).ker.mkQ_surjective (u k)
  choose r hr using hs
  refine ⟨r, ?_, ?_⟩
  · exact hu.congr' (Filter.Eventually.of_forall (fun k ↦ by simp [nullClass, hr k]))
  · exact hi.congr' (Filter.Eventually.of_forall (fun k ↦ by
      change intrinsicIntegral N (u k) = integralMap N (r k)
      rw [← hr k]
      rfl))

/-- Every formal finite predictable integral has zero expectation, with
integrability established before finite expectation exchange. -/
theorem rawIntegralMap_mean_zero (r : Raw N) :
    (∫ ω, rawIntegralMap N r ω ∂μ) = 0 := by
  have := N.gaussian.isProbabilityMeasure
  rw [rawIntegralMap_eq_sum]
  unfold SimpleStochasticIntegral.sumIntegral
  have hm (A : Atom N) :
      MemLp (fun ω ↦ (r A * A.coefficient ω) *
        (N.W A.right A.site ω - N.W A.left A.site ω)) 2 μ := by
    simpa only [atomIntegral, mul_assoc] using
      (atomIntegral_memLp N A).const_mul (r A)
  rw [integral_finsetSum r.support (fun A _ ↦ (hm A).integrable (by norm_num))]
  apply Finset.sum_eq_zero
  intro A hA
  exact PredictableOrthogonality.step_integral_eq_zero N.W N.covariance N.measurable
    N.gaussian N.centered N.moment A.ordered A.site (fun ω ↦ r A * A.coefficient ω)
    (A.measurable.const_mul (r A)) (A.memLp.const_mul (r A))

/-- The L² representative of each finite integral has zero expectation. -/
theorem integralMap_mean_zero (r : Raw N) : (∫ ω, integralMap N r ω ∂μ) = 0 :=
  (integral_congr_ae (integralMap_ae_eq N r)).trans (rawIntegralMap_mean_zero N r)

/-- The actual integral on the elementary completion is centered. The proof
constructs finite approximations and uses continuity of expectation in L²;
it assumes no target convergence or uniform-integrability substitute. -/
theorem completedIntegral_mean_zero (h : Completed N) :
    (∫ ω, completedIntegral N h ω ∂μ) = 0 := by
  have := N.gaussian.isProbabilityMeasure
  obtain ⟨r, hr, hi⟩ := exists_raw_approximation N h
  exact L2StochasticLimit.integral_eq_zero_of_tendsto (fun k ↦ integralMap N (r k))
    (completedIntegral N h) hi (Filter.Eventually.of_forall (fun k ↦ integralMap_mean_zero N (r k)))

end PAM.IntrinsicSimpleIntegral

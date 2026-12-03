module

public import BCCK.TemporalIntegralComponents
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # A presentation-independent integral of predictable rows

The physical domain is formed from all actual past-measurable elementary
rows, rather than one prescribed interval or spatial presentation.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace BCCK.PredictableRowIntegral
open ElementaryTemporalIntegral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {ι : Type*} (basis : HilbertBasis ι ℝ (TemporalNoise.Space H))

/-- The very same coefficient remains measurable at every later time. -/
def coefficientLater (a c : ℝ≥0) (hac : a ≤ c) : coefficients basis a →ₗ[ℝ] coefficients basis c where
  toFun X := ⟨X, (X.property.1.mono ((TemporalNoise.filtration basis).mono hac) le_rfl), X.property.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Splitting an actual deterministic interval test is exact in temporal L². -/
theorem interval_split (a c b : ℝ≥0) (hac : a ≤ c) (hcb : c ≤ b) (v : H) :
    interval a b v = interval a c v + interval c b v := by
  apply Lp.ext
  filter_upwards [interval_ae a b v, interval_ae a c v, interval_ae c b v,
    Lp.coeFn_add (interval a c v) (interval c b v)] with t hab hac' hcb' hadd
  rw [hab, hadd, Pi.add_apply, hac', hcb']
  have hacr : (a : ℝ) ≤ c := hac
  have hcbr : (c : ℝ) ≤ b := hcb
  by_cases hta : (a : ℝ) < t <;> by_cases htc : (c : ℝ) < t <;> by_cases htb : t ≤ (b : ℝ)
    <;> simp_all [Set.mem_Ioc, not_lt] <;> linarith [show (a : ℝ) ≤ c from hac, show (c : ℝ) ≤ b from hcb]

omit [CompleteSpace H] in
/-- The actual stochastic rows split on the same coefficient, without changing representatives. -/
theorem integralMap_split (a c b : ℝ≥0) (hac : a ≤ c) (hcb : c ≤ b) (v : H)
    (X : coefficients basis a) :
    integralMap basis a b v X = integralMap basis a c v X +
      integralMap basis c b v (coefficientLater basis a c hac X) := by
  have hnoise : (increment basis a b v : IsonormalConstruction.Sample ι → ℝ) =ᵐ[
      IsonormalConstruction.law ι]
      (fun ω ↦ increment basis a c v ω + increment basis c b v ω) := by
    have h := IsonormalConstruction.realization_add_ae basis (interval a c v) (interval c b v)
    rw [← interval_split a c b hac hcb v] at h
    exact h
  apply Lp.ext
  filter_upwards [integralMap_ae basis a b v X, integralMap_ae basis a c v X,
    integralMap_ae basis c b v (coefficientLater basis a c hac X), hnoise,
    Lp.coeFn_add (integralMap basis a c v X)
      (integralMap basis c b v (coefficientLater basis a c hac X))] with ω hwhole hleft hright hi hadd
  rw [hwhole, hadd, Pi.add_apply, hleft, hright]
  simp only [elementaryIntegral, hi, coefficientLater, LinearMap.coe_mk, AddHom.coe_mk]
  ring

omit [CompleteSpace H] in
/-- Physical fields split over exactly the same two actual intervals. -/
theorem fieldMap_split (a c b : ℝ≥0) (hac : a ≤ c) (hcb : c ≤ b) (v : H)
    (X : coefficients basis a) :
    fieldMap basis a b v X = fieldMap basis a c v X +
      fieldMap basis c b v (coefficientLater basis a c hac X) := by
  apply Lp.ext
  filter_upwards [fieldMap_ae basis a b v X, fieldMap_ae basis a c v X,
    fieldMap_ae basis c b v (coefficientLater basis a c hac X),
    Lp.coeFn_add (fieldMap basis a c v X)
      (fieldMap basis c b v (coefficientLater basis a c hac X))] with p hwhole hleft hright hadd
  rw [hwhole, hadd, Pi.add_apply, hleft, hright]
  have hacr : (a : ℝ) ≤ c := hac
  have hcbr : (c : ℝ) ≤ b := hcb
  by_cases hta : (a : ℝ) < p.1 <;> by_cases htc : (c : ℝ) < p.1 <;> by_cases htb : p.1 ≤ (b : ℝ)
    <;> simp_all [elementaryField, Set.mem_Ioc, not_lt, coefficientLater] <;> linarith [show (a : ℝ) ≤ c from hac, show (c : ℝ) ≤ b from hcb]

/-- Physical row pairing factors into the actual coefficient pairing and temporal test pairing. -/
theorem field_pairing (a b c d : ℝ≥0) (v w : H)
    (X : coefficients basis a) (Y : coefficients basis c) :
    inner ℝ (fieldMap basis a b v X) (fieldMap basis c d w Y) =
      (∫ ω, (X : IsonormalConstruction.Sample ι → ℝ) ω *
        (Y : IsonormalConstruction.Sample ι → ℝ) ω ∂IsonormalConstruction.law ι) *
      inner ℝ (interval a b v) (interval c d w) := by
  rw [L2.inner_def, interval, interval, L2.inner_indicatorConstLp_indicatorConstLp
    (𝕜 := ℝ) measurableSet_Ioc measurableSet_Ioc
    (timeMeasure_Ioc_ne_top a b) (timeMeasure_Ioc_ne_top c d)]
  have hp : (fun p : ℝ × IsonormalConstruction.Sample ι ↦
      inner ℝ (elementaryField a b v X p) (elementaryField c d w Y p)) =
      (fun p ↦ (Ioc (a : ℝ) b ∩ Ioc (c : ℝ) d).indicator (fun _ ↦ inner ℝ v w) p.1 *
        ((X : IsonormalConstruction.Sample ι → ℝ) p.2 *
          (Y : IsonormalConstruction.Sample ι → ℝ) p.2)) := by
    funext p
    by_cases h1 : p.1 ∈ Ioc (a : ℝ) b <;> by_cases h2 : p.1 ∈ Ioc (c : ℝ) d
      <;> simp [elementaryField, h1, h2, real_inner_smul_left, real_inner_smul_right]
    ring
  calc
    _ = ∫ p, inner ℝ (elementaryField a b v X p) (elementaryField c d w Y p)
        ∂TemporalNoise.timeMeasure.prod (IsonormalConstruction.law ι) := by
      apply integral_congr_ae
      filter_upwards [fieldMap_ae basis a b v X, fieldMap_ae basis c d w Y] with p hX hY
      rw [hX, hY]
    _ = _ := by
      rw [hp, integral_prod_mul (μ := TemporalNoise.timeMeasure) (ν := IsonormalConstruction.law ι)
        ((Ioc (a : ℝ) b ∩ Ioc (c : ℝ) d).indicator (fun _ ↦ inner ℝ v w))
        (fun ω ↦ (X : IsonormalConstruction.Sample ι → ℝ) ω *
          (Y : IsonormalConstruction.Sample ι → ℝ) ω),
        integral_indicator_const _ (measurableSet_Ioc.inter measurableSet_Ioc)]
      simp only [smul_eq_mul]
      ring

/-- Arbitrary right endpoints with the same predictable left endpoint preserve cross pairing. -/
theorem same_left_pairing (a b d : ℝ≥0) (v w : H) (X Y : coefficients basis a) :
    inner ℝ (integralMap basis a b v X) (integralMap basis a d w Y) =
      inner ℝ (fieldMap basis a b v X) (fieldMap basis a d w Y) := by
  have hZ := X.property.1.mul Y.property.1
  have hV := (measurable_increment_future basis a b v).mul
    (measurable_increment_future basis a d w)
  have hi : IndepFun (fun ω ↦ (X : IsonormalConstruction.Sample ι → ℝ) ω *
      (Y : IsonormalConstruction.Sample ι → ℝ) ω)
      (fun ω ↦ increment basis a b v ω * increment basis a d w ω)
      (IsonormalConstruction.law ι) :=
    indep_of_indep_of_le (TemporalNoise.past_future_independent basis (a : ℝ))
      hZ.comap_le hV.comap_le
  have he := hi.integral_fun_mul_eq_mul_integral
    (hZ.mono ((TemporalNoise.filtration basis).le (a : ℝ)) le_rfl |>.aestronglyMeasurable)
    ((Lp.aestronglyMeasurable (increment basis a b v)).mul
      (Lp.aestronglyMeasurable (increment basis a d w)))
  have hc : (∫ ω, increment basis a b v ω * increment basis a d w ω
      ∂IsonormalConstruction.law ι) = inner ℝ (interval a b v) (interval a d w) :=
    IsonormalConstruction.covariance_realization basis _ _
  rw [PAM.L2Pairing.inner_eq_integral_mul, field_pairing]
  calc
    _ = ∫ ω, ((X : IsonormalConstruction.Sample ι → ℝ) ω *
          (Y : IsonormalConstruction.Sample ι → ℝ) ω) *
        (increment basis a b v ω * increment basis a d w ω) ∂IsonormalConstruction.law ι := by
      apply integral_congr_ae
      filter_upwards [integralMap_ae basis a b v X, integralMap_ae basis a d w Y] with ω hX hY
      rw [hX, hY]
      simp only [elementaryIntegral]
      ring
    _ = _ := by rw [he, hc]

/-- Every pair of genuine elementary rows has identical physical and stochastic pairing. -/
theorem row_pairing (a b c d : ℝ≥0) (hab : a ≤ b) (hcd : c ≤ d) (v w : H)
    (X : coefficients basis a) (Y : coefficients basis c) :
    inner ℝ (integralMap basis a b v X) (integralMap basis c d w Y) =
      inner ℝ (fieldMap basis a b v X) (fieldMap basis c d w Y) := by
  wlog hac : a ≤ c generalizing a b c d v w X Y
  · rw [real_inner_comm]
    rw [this c d a b hcd hab w v Y X (le_of_not_ge hac)]
    exact real_inner_comm _ _
  by_cases hbc : b ≤ c
  · rw [TemporalIntegralSums.integralMap_orthogonal basis a b c d hab hbc,
      TemporalIntegralSums.fieldMap_orthogonal basis a b c d hbc]
  · have hcb := le_of_lt (lt_of_not_ge hbc)
    rw [integralMap_split basis a c b hac hcb, fieldMap_split basis a c b hac hcb,
      inner_add_left, inner_add_left,
      TemporalIntegralSums.integralMap_orthogonal basis a c c d hac le_rfl,
      TemporalIntegralSums.fieldMap_orthogonal basis a c c d le_rfl,
      same_left_pairing basis c b d]

/-- One actual predictable row, including its genuine completed-past L² coefficient. -/
structure Row where
  a : ℝ≥0
  b : ℝ≥0
  ordered : a ≤ b
  spatial : H
  coefficient : coefficients basis a

/-- Every finite linear combination of all actual predictable rows. -/
abbrev Raw := Row basis →₀ ℝ

/-- The universal physical field map, with no fixed partition or spatial presentation. -/
def physical : Raw basis →ₗ[ℝ]
    Lp H 2 (TemporalNoise.timeMeasure.prod (IsonormalConstruction.law ι)) :=
  Finsupp.linearCombination ℝ (fun r : Row basis ↦ fieldMap basis r.a r.b r.spatial r.coefficient)

/-- The universal sum of the actually constructed stochastic row integrals. -/
def stochastic : Raw basis →ₗ[ℝ] Lp ℝ 2 (IsonormalConstruction.law ι) :=
  Finsupp.linearCombination ℝ (fun r : Row basis ↦ integralMap basis r.a r.b r.spatial r.coefficient)

/-- Arbitrary finite row combinations, including overlapping intervals, preserve all physical pairings. -/
theorem inner_stochastic (x y : Raw basis) :
    inner ℝ (stochastic basis x) (stochastic basis y) =
      inner ℝ (physical basis x) (physical basis y) := by
  simp only [stochastic, physical, Finsupp.linearCombination_apply, Finsupp.sum,
    sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [row_pairing basis _ _ _ _ j.ordered i.ordered]

/-- Exact physical norm equality is proved before taking any null quotient. -/
theorem norm_stochastic (x : Raw basis) : ‖stochastic basis x‖ = ‖physical basis x‖ := by
  have he := inner_stochastic basis x x
  simp only [real_inner_self_eq_norm_sq] at he
  nlinarith [norm_nonneg (stochastic basis x), norm_nonneg (physical basis x)]

/-- One actual physical null quotient over all predictable rows. -/
abbrev NullQuotient := PAM.SimpleIntegralCompletion.NullQuotient (physical basis)

/-- One actual physical completion, allowing arbitrary interval and spatial presentations. -/
abbrev Completed := PAM.SimpleIntegralCompletion.Completed (physical basis)

/-- The physical completed domain is realized isometrically inside original field L². -/
def field : Completed basis →ₗᵢ[ℝ]
    Lp H 2 (TemporalNoise.timeMeasure.prod (IsonormalConstruction.law ι)) :=
  PAM.IsometricCompletionTransport.completed (physical basis) (physical basis) (fun _ ↦ rfl)

/-- The constructed stochastic integral on the universal physical completion. -/
def integral : Completed basis →ₗᵢ[ℝ] Lp ℝ 2 (IsonormalConstruction.law ι) :=
  PAM.IsometricCompletionTransport.completed (physical basis) (stochastic basis) (norm_stochastic basis)

/-- The completed stochastic integral agrees with every actual finite row combination. -/
theorem integral_raw (x : Raw basis) :
    integral basis ((SeparationQuotient.mk x : NullQuotient basis) : Completed basis) =
      stochastic basis x :=
  PAM.IsometricCompletionTransport.completed_mk (physical basis) (stochastic basis)
    (norm_stochastic basis) x

/-- The physical completion agrees with the original physical field of every row presentation. -/
theorem field_raw (x : Raw basis) :
    field basis ((SeparationQuotient.mk x : NullQuotient basis) : Completed basis) = physical basis x :=
  PAM.IsometricCompletionTransport.completed_mk (physical basis) (physical basis) (fun _ ↦ rfl) x

/-- The integral is well defined on equality of actual physical L² fields, independent of presentation. -/
theorem stochastic_eq_of_physical_eq (x y : Raw basis) (h : physical basis x = physical basis y) :
    stochastic basis x = stochastic basis y := by
  have he : ‖stochastic basis (x - y)‖ = 0 := by
    rw [norm_stochastic, map_sub, h, sub_self, norm_zero]
  simpa only [map_sub, sub_eq_zero] using norm_eq_zero.mp he

/-- The completed domain is exactly the closure of the actual elementary physical image. -/
theorem range_field : Set.range (field basis) = closure (Set.range (physical basis)) :=
  PAM.IsometricCompletionTransport.range_completed (physical basis) (physical basis) (fun _ ↦ rfl)

/-- The completed isometry retains the literal physical L² energy norm. -/
theorem integral_norm (u : Completed basis) : ‖integral basis u‖ = ‖field basis u‖ := by
  rw [(integral basis).norm_map, (field basis).norm_map]

/-- The physical domain is exactly the closure of the span of all actual predictable row fields. -/
theorem range_field_span : Set.range (field basis) =
    closure ((Submodule.span ℝ (Set.range (fun r : Row basis ↦
      fieldMap basis r.a r.b r.spatial r.coefficient))) :
      Set (Lp H 2 (TemporalNoise.timeMeasure.prod (IsonormalConstruction.law ι)))) := by
  rw [range_field, physical]
  apply congrArg closure
  exact congrArg (fun S : Submodule ℝ (Lp H 2
    (TemporalNoise.timeMeasure.prod (IsonormalConstruction.law ι))) ↦
      (S : Set (Lp H 2 (TemporalNoise.timeMeasure.prod (IsonormalConstruction.law ι)))))
    (Finsupp.range_linearCombination ℝ (v := fun r : Row basis ↦
      fieldMap basis r.a r.b r.spatial r.coefficient))

/-- The constructed integral has the literal expected-square/physical-energy isometry. -/
theorem integral_energy (u : Completed basis) :
    (∫ ω, integral basis u ω ^ 2 ∂IsonormalConstruction.law ι) =
      ∫ p, ‖field basis u p‖ ^ 2
        ∂TemporalNoise.timeMeasure.prod (IsonormalConstruction.law ι) := by
  calc
    _ = ‖integral basis u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PAM.L2Pairing.inner_eq_integral_mul]
      apply integral_congr_ae
      filter_upwards [] with ω
      ring
    _ = ‖field basis u‖ ^ 2 := by rw [integral_norm]
    _ = _ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [] with p
      exact real_inner_self_eq_norm_sq _

end BCCK.PredictableRowIntegral

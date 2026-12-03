module
public import BCCK.SemigroupClosedEnergy
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Exact zero-time finite-energy limit on the actual whole energy completion

Actual generator-core derivatives and the proved weak core-test identity yield
limits of finite-time pairings. Positivity gives a genuine quadratic lower
bound, and energy-core density together with the sharp upper bound proves
the exact limit for every completed energy vector. No spectral model or
monotonicity/limit characterization is assumed.
-/

@[expose] public section
open MeasureTheory Set Filter UniformSpace
open scoped Topology NNReal InnerProductSpace
noncomputable section
namespace BCCK.SemigroupEnergyLimit
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (T : ℝ≥0 → H →L[ℝ] H)
  (hc : ∀ f, Continuous (fun t : ℝ≥0 ↦ T t f))
  (hcon : ∀ t f, ‖T t f‖ ≤ ‖f‖)
  (hsym : ∀ t f g, inner ℝ (T t f) g = inner ℝ f (T t g))
  (hadd : ∀ t s, (T t).comp (T s) = T (t+s))
  (hzero : T 0 = ContinuousLinearMap.id ℝ H)
local notation "P" => SourceSemigroupKernelSymmetry.extend T
local notation "R" => SymmetricSemigroupResolvent.operator T hc hcon
local notation "inj" => SymmetricSemigroupResolvent.injective_operator T hc hcon hsym hadd hzero
local notation "rsym" => SymmetricSemigroupResolvent.inner_operator T hc hcon hsym
local notation "sign" => SemigroupClosedEnergy.coreSign T hc hcon hsym hadd hzero
local notation "V" => ResolventEnergySpace.Space R inj rsym sign
local notation "W" => SemigroupClosedEnergy.Space T hc hcon hsym hadd hzero
local notation "A" => SymmetricResolventOperator.operator R inj
local notation "j" => SemigroupClosedEnergy.inclusion T hc hcon hsym hadd hzero
local notation "E" => SemigroupClosedEnergy.energy T hc hcon hsym hadd hzero
local notation "Et" => SemigroupEnergyEstimates.finiteEnergy T
local notation "D" => ResolventEnergySpace.toDomain R inj rsym sign

def pairing (t : ℝ) (f g : H) : ℝ := inner ℝ f (t⁻¹ • (g-P t g))

include hsym in
omit [CompleteSpace H] in
theorem pairing_symm (t : ℝ) (f g : H) : pairing T t f g = pairing T t g f := by
  dsimp only [pairing]
  rw [inner_smul_right,inner_smul_right,inner_sub_right,inner_sub_right]
  have he := hsym t.toNNReal f g
  change inner ℝ (P t f) g = inner ℝ f (P t g) at he
  rw [← he]
  rw [real_inner_comm g f,real_inner_comm (P t f) g]

omit [CompleteSpace H] in
theorem pairing_self (t : ℝ) (f : H) : pairing T t f f = Et t f := by
  rw [pairing,inner_smul_right,inner_sub_right]
  unfold SemigroupEnergyEstimates.finiteEnergy
  rw [div_eq_mul_inv,mul_comm]

include hcon hsym in
omit [CompleteSpace H] in
theorem lower_bound (t : ℝ) (ht : 0 < t) (f g : H) :
    2*pairing T t f g-Et t g ≤ Et t f := by
  let b := SemigroupDifferenceForm.form T t.toNNReal
  have h := SemigroupDifferenceForm.nonneg T hcon t.toNNReal (f-g)
  change 0 ≤ b (f-g) (f-g) at h
  simp only [map_sub,LinearMap.sub_apply] at h
  rw [← SemigroupDifferenceForm.symm T hsym t.toNNReal f g] at h
  have hm := mul_nonneg (inv_nonneg.mpr ht.le) h
  have he (x y : H) : pairing T t x y = t⁻¹*b x y := by
    change inner ℝ x (t⁻¹ • (y-P t y)) = t⁻¹*inner ℝ x (y-P t y)
    exact inner_smul_right _ _ _
  rw [← pairing_self T t g,← pairing_self T t f]
  simp only [he]
  change 0 ≤ t⁻¹*(b f f-b f g-(b f g-b g g)) at hm
  nlinarith only [hm]

theorem energy_core_right (u : W) (v : V) : E u (v : W) = -inner ℝ (j u) (A (D v)) := by
  have he := CompletionEmbedding.inner_extension
    (ResolventEnergySpace.inclusion R inj rsym sign)
    (ResolventEnergySpace.test R inj rsym sign)
    (ResolventEnergySpace.inner_test R inj rsym sign) u v
  change inner ℝ u (v : W) =
    inner ℝ (j u) (SymmetricResolventOperator.preimage R inj (D v)) at he
  unfold SemigroupClosedEnergy.energy ResolventEnergySpace.completedEnergy
  change inner ℝ u (v : W)-inner ℝ (j u) (j (v : W)) = _
  rw [show j (v : W) = (D v : H) from
    ResolventEnergySpace.completedInclusion_coe R inj rsym sign v]
  rw [he,SymmetricResolventOperator.operator_apply,inner_sub_right]
  ring

theorem negativeDifference_tendsto (v : V) :
    Tendsto (fun t : ℝ ↦ t⁻¹ • ((D v : H)-P t (D v))) (𝓝[>] 0) (𝓝 (-A (D v))) := by
  have ha := SemigroupCoreContraction.hasRightDerivative_core T hc hcon hsym hadd hzero (D v)
  have he := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)).mp
    (ha.mono Ioi_subset_Ici_self)
  have hz : P 0 = ContinuousLinearMap.id ℝ H := by
    simpa only [SourceSemigroupKernelSymmetry.extend,Real.toNNReal_zero] using hzero
  have hh : Tendsto (fun t : ℝ ↦ t⁻¹ • (P t (D v)-(D v : H))) (𝓝[>] 0) (𝓝 (A (D v))) := by
    change Tendsto (fun t : ℝ ↦ slope (fun s : ℝ ↦ P s (D v : H)) 0 t) _ _ at he
    simpa only [slope_def_module,sub_zero,hz,ContinuousLinearMap.id_apply] using he
  convert hh.neg using 1
  ext t
  rw [← smul_neg,neg_sub]

theorem pairing_tendsto (u : W) (v : V) :
    Tendsto (fun t : ℝ ↦ pairing T t (j u) (D v)) (𝓝[>] 0) (𝓝 (E u (v : W))) := by
  have he := (tendsto_const_nhds (x := j u)).inner (𝕜 := ℝ)
    (negativeDifference_tendsto T hc hcon hsym hadd hzero v)
  rw [energy_core_right T hc hcon hsym hadd hzero]
  simpa only [pairing,inner_neg_right] using he

/-- Exact positive-time limit on the ENTIRE actual completed energy domain. -/
theorem tendsto_finiteEnergy (u : W) :
    Tendsto (fun t : ℝ ↦ Et t (j u)) (𝓝[>] 0) (𝓝 (E u u)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hc' : Continuous (fun v : W ↦ 2*E u v-E v v) := by
    dsimp only [SemigroupClosedEnergy.energy,ResolventEnergySpace.completedEnergy]
    fun_prop
  have hop : IsOpen {v : W | E u u-ε/2 < 2*E u v-E v v} :=
    isOpen_lt continuous_const hc'
  obtain ⟨v,hv⟩ := (Completion.denseRange_coe (α := V)).exists_mem_open hop
    ⟨u,by simp only [mem_ofPred_eq]; linarith⟩
  have hcore := pairing_tendsto T hc hcon hsym hadd hzero (v : W) v
  rw [show j (v : W) = (D v : H) from
    ResolventEnergySpace.completedInclusion_coe R inj rsym sign v] at hcore
  simp only [pairing_self] at hcore
  have hl := ((pairing_tendsto T hc hcon hsym hadd hzero u v).const_mul 2).sub hcore
  have hv' : E u u-ε < 2*E u (v : W)-E (v : W) (v : W) := by
    change E u u-ε/2 < 2*E u (v : W)-E (v : W) (v : W) at hv
    linarith
  filter_upwards [hl.eventually (eventually_gt_nhds hv'),self_mem_nhdsWithin] with t hnear ht
  have hup := SemigroupClosedEnergy.finiteEnergy_le T hc hcon hsym hadd hzero t ht u
  have hlo := lower_bound T hcon hsym t ht (j u) (D v)
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hup)]
  linarith
end BCCK.SemigroupEnergyLimit

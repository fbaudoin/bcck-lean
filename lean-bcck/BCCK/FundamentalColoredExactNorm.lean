module
public import BCCK.FundamentalColoredTensor
public import BCCK.FiniteRieszTensor

/-! The literal factorial normalization of the original colored endpoint covariance. -/

@[expose] public section
open MeasureTheory Set UniformSpace Filter
open scoped ENNReal TensorProduct BigOperators
noncomputable section

namespace BCCK.FundamentalColoredExactNorm
open PAM.OrderedWienerTensor

private theorem integral_toReal_iterated
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {ν : Measure A} {ρ : Measure B} [SFinite ρ]
    {f : A × B → ℝ≥0∞} (hf : Measurable f)
    (hfin : (∫⁻ a, ∫⁻ b, f (a,b) ∂ρ ∂ν) < ⊤) :
    (∫ a, ∫ b, (f (a,b)).toReal ∂ρ ∂ν) =
      (∫⁻ a, ∫⁻ b, f (a,b) ∂ρ ∂ν).toReal := by
  have hg : Measurable (fun a ↦ ∫⁻ b, f (a,b) ∂ρ) := hf.lintegral_prod_right'
  have hrows := ae_lt_top hg hfin.ne
  rw [← integral_toReal hg.aemeasurable hrows]
  apply integral_congr_ae
  filter_upwards [hrows] with a ha
  have hrow : Measurable (fun b ↦ f (a,b)) := hf.comp (measurable_const.prodMk measurable_id)
  exact integral_toReal hrow.aemeasurable (ae_lt_top hrow ha.ne)

private theorem signed_self_eq_energy
    {A Y : Type*} [MeasurableSpace A] [MeasurableSpace Y]
    (ν : Measure A) (ρ : Measure Y) [SFinite ρ]
    {K : Y → Y → ℝ≥0∞} (hK : Measurable (Function.uncurry K))
    {f : A × Y → ℝ} (hf : Measurable f) (h₀ : ∀ a y z, 0 ≤ f (a,y) * f (a,z))
    (hfin : AdmissibleJointFields.energy ν ρ (K := K) f < ⊤) :
    (∫ a, ∫ y, ∫ z, f (a,y) * f (a,z) * (AdmissibleTests.covariance ρ K y z).toReal
      ∂ρ ∂ρ ∂ν) = (AdmissibleJointFields.energy ν ρ (K := K) f).toReal := by
  let W : (A × Y) × Y → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal |f q.1| * ENNReal.ofReal |f (q.1.1,q.2)| *
      AdmissibleTests.covariance ρ K q.1.2 q.2
  have hW : Measurable W := by
    apply Measurable.mul
    · exact (measurable_norm.comp (hf.comp measurable_fst)).ennreal_ofReal.mul
        ((measurable_norm.comp (hf.comp (measurable_fst.fst.prodMk measurable_snd))).ennreal_ofReal)
    · exact (AdmissibleTests.measurable_covariance ρ hK).comp
        (measurable_fst.snd.prodMk measurable_snd)
  have hWreal (a : A) (y z : Y) :
      (W ((a,y),z)).toReal =
      f (a,y) * f (a,z) * (AdmissibleTests.covariance ρ K y z).toReal := by
    simp only [W, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _),
      ← abs_mul, abs_of_nonneg (h₀ a y z)]
  let V : A × Y → ℝ≥0∞ := fun q ↦ ∫⁻ z, W (q,z) ∂ρ
  have hV : Measurable V := hW.lintegral_prod_right'
  have hVV : Measurable (fun a ↦ ∫⁻ y, V (a,y) ∂ρ) := hV.lintegral_prod_right'
  have hsections := ae_lt_top hVV hfin.ne
  unfold AdmissibleJointFields.energy AdmissibleTests.energy
  rw [← integral_toReal_iterated hV hfin]
  apply integral_congr_ae
  filter_upwards [hsections] with a ha
  simp_rw [← hWreal]
  have hVa : Measurable (fun y ↦ V (a,y)) := hV.comp (measurable_const.prodMk measurable_id)
  apply integral_congr_ae
  filter_upwards [ae_lt_top hVa ha.ne] with y hy
  have hrow : Measurable (fun z ↦ W ((a,y),z)) := hW.comp (measurable_const.prodMk measurable_id)
  exact integral_toReal hrow.aemeasurable (ae_lt_top hrow hy.ne)

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
  (p : ℝ → X → X → ℝ) (β : ℝ)
  (hp : Measurable (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, ∫ y, p t x y ∂μ = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s+t) x y)
  (γ r C : ℝ) (hγ : 0 < γ) (h2γr : 2*γ < r) (hC : 0 ≤ C)
  (hD : 0 < 1+2*γ-r)
  (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))

local notation "RK" => RieszKernel.kernel γ p
local notation "hRK" => RieszKernel.measurable γ p hp
local notation "TM" => PositiveTimePiL2Equivalence.realMeasure
local notation "PX" => FiniteProductL2Tensor.tupleMeasure μ
local notation "FK" => FiniteFactorKernel.kernel (K := RK)
local notation "CovE" => FundamentalColoredHalf.energy μ p β (K := RK)
local notation "Cut" =>
  RieszProductCutoffs.admissible_cutoff μ p hp hn hmass r C hu hsym hCK γ hγ h2γr
local notation "Vect" => CovarianceTemporalTests.vector μ hRK (spanningSets μ)
  (measurableSet_spanningSets μ) Cut (RieszProductCutoffs.eventually_mem_cutoff μ)
local notation "Ord" => FundamentalColoredTensor.orderedTest μ p β hp hn hmass hsym hCK
  γ r C hγ h2γr hC hD hu
local notation "Avg" => CovarianceTemporalTests.averageTest μ hRK
local notation "G" => FundamentalColoredTensor.kernel μ p β hp hn hmass hsym hCK
  γ r C hγ h2γr hC hD hu

include hn in
omit [MeasurableSpace X] [SigmaFinite μ] in
theorem raw_nonneg (hβ : 0 ≤ β) (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X)
    (a : Fin n → ℝ) (z : Fin n → X) : 0 ≤ FundamentalColoredTensor.raw p β n T x y (a,z) := by
  cases n with
  | zero =>
    change 0 ≤ WhiteHeatChainRecursion.chain p (fun t z ↦ p t z y) β 0 (fun i ↦ (a i,z i)) T x
    exact hn T hT x y
  | succ n =>
    change 0 ≤ WhiteHeatChainRecursion.chain p (fun t z ↦ p t z y) β (n+1)
      (fun i ↦ (a i,z i)) T x
    rw [WhiteHeatChainRecursion.chain_eq_ordered]
    change 0 ≤ HeatChaosKernel.ordered p (fun t z ↦ p t z y) β n a z T x
    unfold HeatChaosKernel.ordered
    split
    · rename_i ha
      exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hβ _) (hn _ (sub_pos.mpr (ha.2 _).2) _ _))
        (Finset.prod_nonneg fun i _ ↦ hn _ (sub_pos.mpr (ha.1 (Fin.castSucc_lt_succ))) _ _))
        (hn _ (ha.2 _).1 _ _)
    · exact le_rfl

include hn in
omit [MeasurableSpace X] [SigmaFinite μ] in
theorem scalarAverage_nonneg (hβ : 0 ≤ β) (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X)
    (q : (Fin n → ℝ) × (Fin n → X)) :
    0 ≤ FiniteJointCovariance.scalarAverage n (FundamentalColoredTensor.raw p β n T x y) q := by
  simp only [FiniteJointCovariance.scalarAverage, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact Finset.sum_nonneg fun s _ ↦ raw_nonneg p β hn hβ n T hT x y (q.1 ∘ s) (q.2 ∘ s)

include hn in
theorem norm_sq_eq_average_energy (hβ : 0 ≤ β) (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :
    ENNReal.ofReal (‖G n T hT x y‖^2) =
      AdmissibleJointFields.energy (TM n) (PX n) (K := FK n) (Avg n (Ord n T hT x y)) := by
  let f := Avg n (Ord n T hT x y)
  have h₀ (q : (Fin n → ℝ) × (Fin n → X)) : 0 ≤ f.val q := by
    rw [show f.val q = _ from CovarianceTemporalTests.averageTest_apply μ hRK n (Ord n T hT x y) q.1 q.2]
    exact scalarAverage_nonneg p β hn hβ n T hT x y q
  change ENNReal.ofReal (‖(G n T hT x y).val‖^2) = _
  rw [FundamentalColoredTensor.kernel_val]
  change ENNReal.ofReal (‖CovarianceTemporalTensor.ofEnergy μ hRK (spanningSets μ)
    (measurableSet_spanningSets μ) Cut (RieszProductCutoffs.eventually_mem_cutoff μ)
    n f f.property.1 f.property.2‖^2) = _
  rw [CovarianceTemporalTensor.norm_ofEnergy_sq,
    signed_self_eq_energy (TM n) (PX n) (FiniteFactorKernel.measurable_kernel hRK n)
      f.property.1 (fun a y z ↦ mul_nonneg (h₀ (a,y)) (h₀ (a,z))) f.property.2,
    ENNReal.ofReal_toReal f.property.2.ne]

include hn in
theorem factorial_norm_eq (hβ : 0 ≤ β) (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :
    ENNReal.ofReal ((n.factorial : ℝ)*‖G n T hT x y‖^2) = CovE n T x y := by
  let f := Avg n (Ord n T hT x y)
  have ha := FiniteJointCovariance.scalarAverage_energy μ hRK n (Ord n T hT x y).property
    (ColoredHeatChainSupport.slot_unique p (fun t z ↦ p t z y) β n T x)
  have haf : (f : (Fin n → ℝ) × (Fin n → X) → ℝ) =
      FiniteJointCovariance.scalarAverage n (Ord n T hT x y) := by
    funext q
    exact CovarianceTemporalTests.averageTest_apply μ hRK n (Ord n T hT x y) q.1 q.2
  rw [← haf] at ha
  change AdmissibleJointFields.energy (TM n) (PX n) (K := FK n) f =
    ENNReal.ofReal ((n.factorial : ℝ)⁻¹)*CovE n T x y at ha
  have hf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [ENNReal.ofReal_mul hf.le, norm_sq_eq_average_energy μ p β hp hn hmass hsym hCK
    γ r C hγ h2γr hC hD hu hβ, ha, ← mul_assoc, ← ENNReal.ofReal_mul hf.le,
    mul_inv_cancel₀ hf.ne', ENNReal.ofReal_one, one_mul]


/-- The scalar original kernel on its strict time simplex has the inverse factorial. -/
def simplexCoefficient (n : ℕ) (T : ℝ) (x y : X)
    (a : Fin n → ℝ) (z : Fin n → X) : ℝ :=
  (n.factorial : ℝ)⁻¹ * FundamentalColoredTensor.raw p β n T x y (a,z)

include hn in
omit [MeasurableSpace X] [SigmaFinite μ] in
theorem simplexCoefficient_nonneg (hβ : 0 ≤ β) (n : ℕ) (T : ℝ) (hT : 0 < T)
    (x y : X) (a : Fin n → ℝ) (z : Fin n → X) :
    0 ≤ simplexCoefficient p β n T x y a z :=
  mul_nonneg (by positivity) (raw_nonneg p β hn hβ n T hT x y a z)

omit [MeasurableSpace X] [SigmaFinite μ] in
/-- On the chronological simplex the actual symmetric scalar representative is the ordered coefficient. -/
theorem scalarAverage_of_chronological (n : ℕ) (T : ℝ) (x y : X)
    (a : Fin n → ℝ) (z : Fin n → X) (ha : HeatChaosKernel.chronological a T) :
    FiniteJointCovariance.scalarAverage n (FundamentalColoredTensor.raw p β n T x y) (a,z) =
      simplexCoefficient p β n T x y a z := by
  classical
  let e : Equiv.Perm (Fin n) := Equiv.refl _
  simp only [FiniteJointCovariance.scalarAverage, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  rw [Finset.sum_eq_single e]
  · rfl
  · intro q _ hq
    change FundamentalColoredTensor.raw p β n T x y (a ∘ q, z ∘ q) = 0
    have hnot : ¬HeatChaosKernel.chronological (a ∘ q) T := by
      intro h
      apply hq
      exact (HeatChaosKernel.permutation_eq_sort a q h.1).trans
        (HeatChaosKernel.permutation_eq_sort a e (by simpa [e] using ha.1)).symm
    exact congrFun
      (ColoredHeatChainSupport.zero_unless_chronological p (fun t z ↦ p t z y) β n T x (a ∘ q) hnot)
      (z ∘ q)
  · simp

private theorem measurableSet_simplex (n : ℕ) (T : ℝ) :
    MeasurableSet {a : Fin n → ℝ | HeatChaosKernel.chronological a T} := by
  unfold HeatChaosKernel.chronological StrictMono
  simp only [Set.ofPred_and]
  apply MeasurableSet.inter
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i ↦ MeasurableSet.iInter (fun j ↦
      MeasurableSet.iInter (fun (_ : i < j) ↦ measurableSet_lt
        (measurable_pi_apply i) (measurable_pi_apply j))))
  · simp only [Set.ofPred_forall, Set.ofPred_and]
    exact MeasurableSet.iInter (fun i ↦
      (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
        (measurableSet_lt (measurable_pi_apply i) measurable_const))

private theorem restrict_positiveTime_simplex (n : ℕ) (T : ℝ) :
    (TM n).restrict {a | HeatChaosKernel.chronological a T} =
      (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)).restrict
        {a | HeatChaosKernel.chronological a T} := by
  let J : Set (Fin n → ℝ) := univ.pi (fun _ ↦ Ioi (0 : ℝ))
  have hsub : {a : Fin n → ℝ | HeatChaosKernel.chronological a T} ⊆ J :=
    fun a ha ↦ mem_univ_pi.mpr (fun i ↦ (ha.2 i).1)
  have hJ : (TM n) = (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)).restrict J := by
    rw [Measure.restrict_pi_pi]
    rfl
  rw [hJ, Measure.restrict_restrict (measurableSet_simplex n T), inter_eq_left.mpr hsub]

set_option maxHeartbeats 700000 in
include hn in
/-- Exact source squared Hilbert norm and strict-simplex integral with the original
(G_{2gamma}) factors and the single factorial outside. -/
theorem norm_sq_eq_simplex (hβ : 0 ≤ β) (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :
    ENNReal.ofReal (‖G n T hT x y‖^2) =
      ENNReal.ofReal (n.factorial : ℝ) *
        ∫⁻ a in {a : Fin n → ℝ | HeatChaosKernel.chronological a T},
          ∫⁻ z, ∫⁻ z', ENNReal.ofReal (simplexCoefficient p β n T x y a z) *
            ENNReal.ofReal (simplexCoefficient p β n T x y a z') *
            (∏ i, RieszKernel.kernel (2*γ) p (z i) (z' i)) ∂PX n ∂PX n
          ∂Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ)) := by
  let b : ℝ := (n.factorial : ℝ)⁻¹
  let E := fun a ↦ AdmissibleTests.energy (PX n) (FK n)
    (fun z ↦ simplexCoefficient p β n T x y a z)
  have hb : 0 ≤ b := by positivity
  have hbf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hE (a : Fin n → ℝ) :
      E a = (ENNReal.ofReal b)^2 * AdmissibleTests.energy (PX n) (FK n)
        (fun z ↦ FundamentalColoredTensor.raw p β n T x y (a,z)) := by
    have h := AdmissibleTests.energy_smul (PX n) (K := FK n) b
      (fun z ↦ FundamentalColoredTensor.raw p β n T x y (a,z))
    rwa [abs_of_nonneg hb] at h
  have hsupp : {a : Fin n → ℝ | HeatChaosKernel.chronological a T}.indicator E = E := by
    funext a
    by_cases ha : HeatChaosKernel.chronological a T
    · exact Set.indicator_of_mem ha E
    · rw [Set.indicator_of_notMem ha, hE]
      rw [FundamentalColoredTensor.raw, ColoredHeatChainSupport.zero_unless_chronological p (fun t z ↦ p t z y) β n T x a ha,
        AdmissibleTests.energy_zero, mul_zero]
  have hform :
      (∫⁻ a in {a : Fin n → ℝ | HeatChaosKernel.chronological a T}, E a
        ∂Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ))) =
        (ENNReal.ofReal b)^2 * CovE n T x y := by
    rw [← restrict_positiveTime_simplex n T, ← lintegral_indicator (measurableSet_simplex n T), hsupp]
    simp_rw [hE]
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    rfl
  have hconv (a : Fin n → ℝ) : E a =
      ∫⁻ z, ∫⁻ z', ENNReal.ofReal (simplexCoefficient p β n T x y a z) *
        ENNReal.ofReal (simplexCoefficient p β n T x y a z') *
        (∏ i, RieszKernel.kernel (2*γ) p (z i) (z' i)) ∂PX n ∂PX n := by
    unfold E AdmissibleTests.energy
    simp_rw [FiniteRieszTensor.source_covariance μ p hp hn hsym hCK γ hγ n,
      abs_of_nonneg (simplexCoefficient_nonneg p β hn hβ n T hT x y a _)]
  simp_rw [← hconv]
  rw [hform, ← factorial_norm_eq μ p β hp hn hmass hsym hCK γ r C hγ h2γr hC hD hu hβ n T hT x y,
    ENNReal.ofReal_mul hbf.le]
  have hcancel : ENNReal.ofReal (n.factorial : ℝ) * ENNReal.ofReal b = 1 := by
    rw [← ENNReal.ofReal_mul hbf.le, show (n.factorial : ℝ) * b = 1 from mul_inv_cancel₀ hbf.ne',
      ENNReal.ofReal_one]
  generalize ENNReal.ofReal (‖G n T hT x y‖^2) = N
  symm
  calc
    _ = ((ENNReal.ofReal (n.factorial : ℝ) * ENNReal.ofReal b)^2) * N := by
      simp only [pow_two]
      ac_rfl
    _ = _ := by rw [hcancel, one_pow, one_mul]

/-- The supremum of the actual factorial-normalized squared Hilbert norms. -/
def normSup (n : ℕ) (T : ℝ) : ℝ≥0∞ :=
  if hT : 0 < T then ⨆ x : X, ⨆ y : X,
    ENNReal.ofReal ((n.factorial : ℝ)*‖G n T hT x y‖^2) else 0

local notation "M" => normSup μ p β hp hn hmass hsym hCK γ r C hγ h2γr hC hD hu

set_option maxHeartbeats 800000 in
theorem factorial_norm_le_sup (n : ℕ) (T : ℝ) (hT : 0 < T) (x y : X) :
    ENNReal.ofReal ((n.factorial : ℝ)*‖G n T hT x y‖^2) ≤ M n T := by
  unfold normSup
  simp only [dite_eq_left hT]
  exact le_iSup_of_le x (le_iSup_of_le y le_rfl)

set_option maxHeartbeats 800000 in
/-- The supremum is bounded by the existing original-kernel damping estimate. -/
theorem normSup_le_damped (ρ : ℝ) (hρ : 0 < ρ) (n : ℕ) (T : ℝ) (hT : 0 < T) :
    M n T ≤ ENNReal.ofReal
      (C^2*(2*2^(2*r)*ColoredHeatChainEnergy.lagConstant γ r C ρ β)^n*
        T^(-2*r)*Real.exp (ρ*T)) := by
  unfold normSup
  simp only [dite_eq_left hT]
  refine iSup_le fun x ↦ iSup_le fun y ↦ ?_
  exact (FundamentalColoredTensor.factorial_norm_le μ p β hp hn hmass hsym hCK
    γ r C hγ h2γr hC hD hu n T hT x y).trans
    (FundamentalColoredEnergy.damped_energy μ p β hp hn hmass hsym hCK
      γ r C hγ h2γr hC hD hu ρ hρ n T hT x y)

set_option maxHeartbeats 800000 in
/-- The finite extended supremum reads out the real supremum in the source. -/
theorem normSup_toReal (n : ℕ) (T : ℝ) (hT : 0 < T) :
    (M n T).toReal = ⨆ x : X, ⨆ y : X, (n.factorial : ℝ)*‖G n T hT x y‖^2 := by
  let f := fun (x y : X) ↦ (n.factorial : ℝ)*‖G n T hT x y‖^2
  have hM : M n T < ⊤ :=
    (normSup_le_damped μ p β hp hn hmass hsym hCK γ r C hγ h2γr hC hD hu
      1 zero_lt_one n T hT).trans_lt ENNReal.ofReal_lt_top
  unfold normSup at hM ⊢
  simp only [dite_eq_left hT] at hM ⊢
  change (⨆ x : X, ⨆ y : X, ENNReal.ofReal (f x y)).toReal = ⨆ x : X, ⨆ y : X, f x y
  change (⨆ x : X, ⨆ y : X, ENNReal.ofReal (f x y)) < ⊤ at hM
  rw [ENNReal.toReal_iSup (fun x ↦
    ((le_iSup (fun x : X ↦ ⨆ y : X, ENNReal.ofReal (f x y)) x).trans_lt hM).ne)]
  congr 1
  funext x
  rw [ENNReal.toReal_iSup (fun _ ↦ ENNReal.ofReal_ne_top)]
  congr 1
  funext y
  exact ENNReal.toReal_ofReal (by dsimp [f]; positivity)

private theorem mul_le_square_of_le {a b : ℝ} (h : a ≤ b) (hb : 0 ≤ b) :
    a*b ≤ b^2 := by
  simpa only [pow_two] using mul_le_mul_of_nonneg_right h hb

set_option maxHeartbeats 800000 in
/-- Cauchy–Schwarz for the exact off-diagonal prior tensor pairing. -/
theorem factorial_abs_inner_le_sup (n : ℕ) (T : ℝ) (hT : 0 < T) (z z' y : X) :
    ENNReal.ofReal ((n.factorial : ℝ) *
      abs (inner ℝ (G n T hT z y).val (G n T hT z' y).val)) ≤ M n T := by
  have hf : (0 : ℝ) ≤ n.factorial := by positivity
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (abs_real_inner_le_norm (G n T hT z y).val (G n T hT z' y).val) hf)).trans ?_
  change ENNReal.ofReal ((n.factorial : ℝ)*(‖G n T hT z y‖*‖G n T hT z' y‖)) ≤ M n T
  rcases le_total ‖G n T hT z y‖ ‖G n T hT z' y‖ with h | h
  · exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (mul_le_square_of_le h (norm_nonneg _)) hf)).trans
      (factorial_norm_le_sup μ p β hp hn hmass hsym hCK γ r C hγ h2γr hC hD hu n T hT z' y)
  · have hmul : ‖G n T hT z y‖ * ‖G n T hT z' y‖ ≤ ‖G n T hT z y‖ ^ 2 :=
      (mul_comm _ _).le.trans (mul_le_square_of_le h (norm_nonneg _))
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hmul hf)).trans
      (factorial_norm_le_sup μ p β hp hn hmass hsym hCK γ r C hγ h2γr hC hD hu n T hT z y)

private theorem half_time_lag_integral (T : ℝ) (F : ℝ → ℝ≥0∞) :
    (∫⁻ s in Ico (T/2) T ∩ Ioi 0, F s) =
      ∫⁻ s in Ioc 0 (T/2), F (T-s) := by
  let R : ℝ ≃ᵐ ℝ :=
    ⟨⟨(fun s ↦ T-s), (fun s ↦ T-s), (fun s ↦ by ring), (fun s ↦ by ring)⟩,
      by change Measurable (fun s : ℝ ↦ T-s); fun_prop,
      by change Measurable (fun s : ℝ ↦ T-s); fun_prop⟩
  have hR : MeasurableEmbedding (fun s : ℝ ↦ T-s) := R.measurableEmbedding
  have he : (fun s : ℝ ↦ T-s) ⁻¹' (Ico (T/2) T ∩ Ioi 0) = Ioc 0 (T/2) := by
    ext s
    change ((T/2 ≤ T-s ∧ T-s < T) ∧ 0 < T-s) ↔ (0 < s ∧ s ≤ T/2)
    constructor
    · rintro ⟨⟨h₁, h₂⟩, _⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  rw [← he]
  exact ((volume.measurePreserving_sub_left T).setLIntegral_comp_preimage_emb hR F _).symm

set_option maxHeartbeats 850000 in
theorem lateEnergy_le_normSup_lag (hβ : 0 ≤ β) (n : ℕ) (T : ℝ) (x y : X) :
    FundamentalColoredHalf.lateEnergy μ p β (K := RK) n T x y ≤
      ENNReal.ofReal (β^2 * HeatExponentialEnergy.coefficient γ r C) *
        ∫⁻ s in Ioc 0 (T/2), ENNReal.ofReal (s^(2*γ-r)) * M n (T-s) := by
  let c : ℝ := β^2 * HeatExponentialEnergy.coefficient γ r C
  have hc : 0 ≤ c := mul_nonneg (sq_nonneg _)
    (HeatExponentialEnergy.coefficient_nonneg γ r C hγ h2γr hC)
  have hprior (s : ℝ) (hs : s ∈ Ico (T/2) T ∩ Ioi 0) (z : X) : CovE n s z y ≤ M n s := by
    rw [← factorial_norm_eq μ p β hp hn hmass hsym hCK γ r C hγ h2γr hC hD hu hβ n s hs.2 z y]
    exact factorial_norm_le_sup μ p β hp hn hmass hsym hCK γ r C hγ h2γr hC hD hu n s hs.2 z y
  refine (FundamentalColoredHalf.lateEnergy_le μ hRK p β hp n T x y (M n) hprior).trans ?_
  calc
    _ ≤ ∫⁻ s in Ico (T/2) T ∩ Ioi 0,
        ENNReal.ofReal c * (ENNReal.ofReal ((T-s)^(2*γ-r)) * M n s) := by
      apply setLIntegral_mono' (measurableSet_Ico.inter measurableSet_Ioi)
      intro s hs
      have h := ColoredHeatChainEnergy.row_energy_le μ p hp hn hmass hsym hCK
        r C hu γ hγ h2γr hC β (T-s) (sub_pos.mpr hs.1.2) x
      have h₁ := mul_le_mul' (le_rfl : M n s ≤ M n s) h
      change M n s * _ ≤ M n s * ENNReal.ofReal (c*((T-s)^(2*γ-r))) at h₁
      rw [ENNReal.ofReal_mul hc] at h₁
      exact h₁.trans_eq (by ac_rfl)
    _ = ENNReal.ofReal c * ∫⁻ s in Ioc 0 (T/2),
        ENNReal.ofReal (s^(2*γ-r)) * M n (T-s) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, half_time_lag_integral T]
      simp only [sub_sub_cancel]

set_option maxHeartbeats 850000 in
/-- The exact squared-Hilbert-norm supremum obeys the source half-time recurrence. -/
theorem normSup_succ_le (hβ : 0 ≤ β) (n : ℕ) (T : ℝ) (hT : 0 < T) :
    M (n+1) T ≤ ENNReal.ofReal (2 * β^2 * HeatExponentialEnergy.coefficient γ r C) *
      ∫⁻ s in Ioc 0 (T/2), ENNReal.ofReal (s^(2*γ-r)) * M n (T-s) := by
  rw [show M (n+1) T = ⨆ x : X, ⨆ y : X,
    ENNReal.ofReal (((n+1).factorial : ℝ)*‖G (n+1) T hT x y‖^2) by
      unfold normSup; simp only [dite_eq_left hT]]
  apply iSup_le
  intro x
  apply iSup_le
  intro y
  rw [factorial_norm_eq μ p β hp hn hmass hsym hCK γ r C hγ h2γr hC hD hu hβ (n+1) T hT x y]
  refine (FundamentalColoredReversal.energy_le_halves μ hRK p β hp hsym n T x y).trans ?_
  have h₁ := lateEnergy_le_normSup_lag μ p β hp hn hmass hsym hCK γ r C hγ h2γr hC hD hu hβ n T x y
  have h₂ := lateEnergy_le_normSup_lag μ p β hp hn hmass hsym hCK γ r C hγ h2γr hC hD hu hβ n T y x
  refine (add_le_add h₁ h₂).trans_eq ?_
  rw [← add_mul, ← ENNReal.ofReal_add (by
    exact mul_nonneg (sq_nonneg _) (HeatExponentialEnergy.coefficient_nonneg γ r C hγ h2γr hC))
    (by exact mul_nonneg (sq_nonneg _) (HeatExponentialEnergy.coefficient_nonneg γ r C hγ h2γr hC))]
  congr 2
  ring

end BCCK.FundamentalColoredExactNorm

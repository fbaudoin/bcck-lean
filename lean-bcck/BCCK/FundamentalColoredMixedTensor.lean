module
public import BCCK.FundamentalColoredExactNorm
public import BCCK.PositiveMixedCovariance

/-! Exact mixed pairing and factorial normalization for two original colored endpoint tensors. -/

@[expose] public section
open Filter MeasureTheory Set UniformSpace
open scoped ENNReal
noncomputable section
namespace BCCK.FundamentalColoredMixedTensor
open PAM.OrderedWienerTensor PositiveMixedCovariance FundamentalColoredExactNorm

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
local notation "Cut" =>
  RieszProductCutoffs.admissible_cutoff μ p hp hn hmass r C hu hsym hCK γ hγ h2γr
local notation "Vect" => CovarianceTemporalTests.vector μ hRK (spanningSets μ)
  (measurableSet_spanningSets μ) Cut (RieszProductCutoffs.eventually_mem_cutoff μ)
local notation "Ord" => FundamentalColoredTensor.orderedTest μ p β hp hn hmass hsym hCK
  γ r C hγ h2γr hC hD hu
local notation "Avg" => CovarianceTemporalTests.averageTest μ hRK
local notation "G" => FundamentalColoredTensor.kernel μ p β hp hn hmass hsym hCK
  γ r C hγ h2γr hC hD hu
local notation "M" => fun n ↦ mixed (TM n) (PX n) (K := FK n)
local notation "E" => fun n ↦ AdmissibleJointFields.energy (TM n) (PX n) (K := FK n)
local notation "A" => FiniteJointCovariance.scalarAverage

omit [MeasurableSpace X] [SigmaFinite μ] in
private theorem scalarAverage_add (n : ℕ)
    (f g : (Fin n → ℝ) × (Fin n → X) → ℝ) : A n (f+g) = A n f + A n g := by
  classical
  funext q
  simp only [FiniteJointCovariance.scalarAverage, FiniteJointCovariance.slotPermute,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.sum_add_distrib, mul_add]

omit [MeasurableSpace X] [SigmaFinite μ] in
private theorem slot_unique_of_supported (n : ℕ) (T : ℝ)
    (f : (Fin n → ℝ) × (Fin n → X) → ℝ)
    (hs : ∀ a z, ¬ HeatChaosKernel.chronological a T → f (a,z) = 0)
    (a : Fin n → ℝ) (q s : Equiv.Perm (Fin n))
    (hq : (fun z ↦ FiniteJointCovariance.slotPermute q f (a,z)) ≠ 0)
    (hs' : (fun z ↦ FiniteJointCovariance.slotPermute s f (a,z)) ≠ 0) : q = s := by
  have hchrono (v : Equiv.Perm (Fin n))
      (hv : (fun z ↦ FiniteJointCovariance.slotPermute v f (a,z)) ≠ 0) :
      HeatChaosKernel.chronological (a ∘ v) T := by
    by_contra h
    exact hv (funext fun z ↦ hs (a ∘ v) (z ∘ v) h)
  exact (HeatChaosKernel.permutation_eq_sort a q (hchrono q hq).1).trans
    (HeatChaosKernel.permutation_eq_sort a s (hchrono s hs').1).symm

include hp in
private theorem mixed_average_eq (n : ℕ) (T : ℝ)
    (f g : (Fin n → ℝ) × (Fin n → X) → ℝ)
    (hf : f ∈ JointCovarianceTests.space (TM n) (PX n) (FiniteFactorKernel.measurable_kernel hRK n))
    (hg : g ∈ JointCovarianceTests.space (TM n) (PX n) (FiniteFactorKernel.measurable_kernel hRK n))
    (hfn : ∀ q, 0 ≤ f q) (hgn : ∀ q, 0 ≤ g q)
    (hfs : ∀ a z, ¬ HeatChaosKernel.chronological a T → f (a,z) = 0)
    (hgs : ∀ a z, ¬ HeatChaosKernel.chronological a T → g (a,z) = 0) :
    M n (A n f) (A n g) = ENNReal.ofReal ((n.factorial : ℝ)⁻¹) * M n f g := by
  classical
  let hK := FiniteFactorKernel.measurable_kernel hRK n
  let c := ENNReal.ofReal ((n.factorial : ℝ)⁻¹)
  have hAf := FiniteJointCovariance.scalarAverage_mem μ hRK n hf
  have hAg := FiniteJointCovariance.scalarAverage_mem μ hRK n hg
  have hnonneg (F : (Fin n → ℝ) × (Fin n → X) → ℝ) (hF : ∀ q, 0 ≤ F q) (q) : 0 ≤ A n F q := by
    simp only [FiniteJointCovariance.scalarAverage, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ ↦ hF _)
  have hef : E n (A n f) = c * E n f :=
    FiniteJointCovariance.scalarAverage_energy μ hRK n hf (slot_unique_of_supported n T f hfs)
  have heg : E n (A n g) = c * E n g :=
    FiniteJointCovariance.scalarAverage_energy μ hRK n hg (slot_unique_of_supported n T g hgs)
  have heu : E n (A n (f+g)) = c * E n (f+g) :=
    FiniteJointCovariance.scalarAverage_energy μ hRK n (add_mem hf hg)
      (slot_unique_of_supported n T (f+g) (by intro a z hz; simp [hfs a z hz,hgs a z hz]))
  have ha := energy_add_of_nonneg (TM n) (PX n) hK hAf.1 hAg.1
    (hnonneg f hfn) (hnonneg g hgn)
  have hb := energy_add_of_nonneg (TM n) (PX n) hK hf.1 hg.1 hfn hgn
  simp only at heu hef heg
  rw [scalarAverage_add, ha, hb, hef, heg, mul_add c, mul_add c] at heu
  have hc : (c * E n f + c * E n g) ≠ ∞ :=
    ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.2.ne,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.2.ne⟩
  have hcancel : 2 * M n (A n f) (A n g) = 2 * (c * M n f g) := by
    apply (ENNReal.add_left_inj hc).mp
    rw [add_comm (2 * M n (A n f) (A n g)), add_comm (2 * (c * M n f g))]
    exact heu.trans (by ac_rfl)
  exact (ENNReal.mul_right_inj (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num)).mp hcancel

include hn in
set_option maxHeartbeats 950000 in
/-- The signed Hilbert pairing of the actual symmetrized endpoint tensors is the
real readout of the original mixed covariance, normalized by a single factorial. -/
theorem factorial_inner_eq (hβ : 0 ≤ β) (n : ℕ) (T : ℝ) (hT : 0 < T) (x x' y : X) :
    (n.factorial : ℝ) * inner ℝ (G n T hT x y).val (G n T hT x' y).val =
      (M n (FundamentalColoredTensor.raw p β n T x y)
        (FundamentalColoredTensor.raw p β n T x' y)).toReal := by
  let f := Ord n T hT x y
  let g := Ord n T hT x' y
  let F := Avg n f
  let G' := Avg n g
  have hF : F.val = A n f.val := by
    funext q
    exact CovarianceTemporalTests.averageTest_apply μ hRK n f q.1 q.2
  have hG : G'.val = A n g.val := by
    funext q
    exact CovarianceTemporalTests.averageTest_apply μ hRK n g q.1 q.2
  have hFn (q) : 0 ≤ F.val q := by
    rw [hF]
    exact scalarAverage_nonneg p β hn hβ n T hT x y q
  have hGn (q) : 0 ≤ G'.val q := by
    rw [hG]
    exact scalarAverage_nonneg p β hn hβ n T hT x' y q
  have he : inner ℝ (G n T hT x y).val (G n T hT x' y).val = (M n F.val G'.val).toReal := by
    rw [FundamentalColoredTensor.kernel_val, FundamentalColoredTensor.kernel_val]
    change inner ℝ (Vect n F) (Vect n G') = _
    let e := CovarianceTemporalTensor.equivalence μ hRK (spanningSets μ)
      (measurableSet_spanningSets μ) Cut (RieszProductCutoffs.eventually_mem_cutoff μ) n
    rw [← e.inner_map_map]
    change inner ℝ (CovarianceTemporalTensor.equivalence μ hRK (spanningSets μ)
      (measurableSet_spanningSets μ) Cut (RieszProductCutoffs.eventually_mem_cutoff μ) n (Vect n F))
      (CovarianceTemporalTensor.equivalence μ hRK (spanningSets μ) (measurableSet_spanningSets μ)
        Cut (RieszProductCutoffs.eventually_mem_cutoff μ) n (Vect n G')) = _
    unfold CovarianceTemporalTests.vector
    rw [CovarianceTemporalTensor.equivalence_ofEnergy, CovarianceTemporalTensor.equivalence_ofEnergy]
    exact inner_fieldOfEnergy (TM n) (PX n) (FiniteFactorKernel.measurable_kernel hRK n)
      F.property.1 G'.property.1 F.property.2 G'.property.2 hFn hGn
  rw [he, hF, hG]
  have hm := mixed_average_eq μ p hp γ n T f.val g.val f.property g.property
    (fun q ↦ raw_nonneg p β hn hβ n T hT x y q.1 q.2)
    (fun q ↦ raw_nonneg p β hn hβ n T hT x' y q.1 q.2)
    (fun a z h ↦ congrFun
      (ColoredHeatChainSupport.zero_unless_chronological p (fun t u ↦ p t u y) β n T x a h) z)
    (fun a z h ↦ congrFun
      (ColoredHeatChainSupport.zero_unless_chronological p (fun t u ↦ p t u y) β n T x' a h) z)
  have hf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [hm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hf.le), ← mul_assoc,
    mul_inv_cancel₀ hf.ne', one_mul]
  rfl

theorem factorial_inner_ofReal_eq (hβ : 0 ≤ β) (n : ℕ) (T : ℝ) (hT : 0 < T) (x x' y : X) :
    ENNReal.ofReal ((n.factorial : ℝ) *
      inner ℝ (G n T hT x y).val (G n T hT x' y).val) =
        M n (FundamentalColoredTensor.raw p β n T x y) (FundamentalColoredTensor.raw p β n T x' y) := by
  let f := Ord n T hT x y
  let g := Ord n T hT x' y
  rw [factorial_inner_eq μ p β hp hn hmass hsym hCK γ r C hγ h2γr hC hD hu hβ n T hT x x' y]
  exact ENNReal.ofReal_toReal
    (mixed_lt_top (TM n) (PX n) (FiniteFactorKernel.measurable_kernel hRK n)
      f.property.1 g.property.1 f.property.2 g.property.2).ne

end BCCK.FundamentalColoredMixedTensor

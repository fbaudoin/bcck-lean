module
public import BCCK.SourceGridHitFormBound
public import BCCK.ShiftedDyadicOpenHitAE
public import BCCK.FormCapacityApproximateTest

/-! # Capacity-zero sets are avoided at strictly positive times by the original process -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace BCCK.SourcePositiveTimePolarHit

variable {X Ω V : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Ω] (μ : Measure X) [SFinite μ]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (p : ℝ → X → X → ℝ) (k : SourceHeatKernelProperties.Properties μ p)
  (d : SourceHeatKernelProperties.TransitionData μ p Ω)
  (hadapt : Adapted d.filtration d.path)
  (hsmp : StrongMarkovStateProperty.FiniteStoppingState d.law d.filtration d.path)
  (hc : ∀ x, ∀ᵐ ω ∂d.law x, Continuous (fun t ↦ d.path t ω))
  (hp : ContinuousOn (fun a : ℝ × (X × X) ↦ p a.1 a.2.1 a.2.2) {a | 0 < a.1})
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C*t^(-r))
  (s : SourceHeatKernelProperties.SemigroupData μ p)
  (j : V →L[ℝ] Lp ℝ 2 μ) (hj : Function.Injective j)
  (hassoc : ∀ f a : Lp ℝ 2 μ, (f,a) ∈ s.generator.graph ↔ ClosedFormAssociation.WeakGraph j f a)

local notation "R" => HeatRows.row μ p k.measurable k.symmetric k.chapman
local notation "hit" => ShiftedDyadicOpenHit.pathHit d.path

include k hp hu hj hassoc hadapt hsmp hc in
/-- Every actual open hit in a positive-time window has the same bound
uniform over all finer grids, hence also for continuous path hitting. -/
theorem open_le (δ L : ℝ≥0) (hδ : 0 < δ) (hL : 0 < L) (x : X)
    (U : Set X) (hU : IsOpen U) (u : V)
    (htest : ∀ᵐ y ∂μ.restrict U, 1 ≤ j u y) :
    (d.law x) (hit U δ L) ≤
      ENNReal.ofReal (Real.exp L * ‖R δ (NNReal.coe_pos.mpr hδ) x‖ * (1+(L:ℝ)) * ‖u‖) := by
  apply ShiftedDyadicOpenHitAE.measure_pathHit_le (d.law x) d.path (hc x) U hU δ L
  intro n
  let h := DyadicCollarGrid.step L n
  have hh : 0 < h := by unfold h DyadicCollarGrid.step; positivity
  have hgrid : ShiftedDyadicOpenHit.gridHit d.path U δ L n =
      {ω | ∃ m ≤ 2^n, d.path (SourceDiscountedHeatGrid.gridTime δ h m) ω ∈ U} := by
    ext ω
    constructor
    · rintro ⟨t,ht,hmem⟩
      obtain ⟨m,hm,rfl⟩ := (ShiftedDyadicOpenHit.mem_grid δ L n t).mp ht
      exact ⟨m,hm,hmem⟩
    · rintro ⟨m,hm,hmem⟩
      exact ⟨_,(ShiftedDyadicOpenHit.mem_grid δ L n _).mpr ⟨m,hm,rfl⟩,hmem⟩
  rw [hgrid]
  have hg := SourceGridHitFormBound.grid_le μ p k d hadapt hsmp hp r C hu s j hj hassoc
    δ h hδ hh x (2^n) U hU.measurableSet u htest
  refine hg.trans (ENNReal.ofReal_le_ofReal ?_)
  have he : (h:ℝ)*((2^n : ℕ):ℝ) = L := by
    dsimp only [h,DyadicCollarGrid.step]
    push_cast
    exact div_mul_cancel₀ _ (by positivity)
  have hle : (h:ℝ) ≤ L := by
    have hpow : 1 ≤ ((2^n : ℕ):ℝ) := by exact_mod_cast (by positivity : 0 < (2^n : ℕ))
    rw [← he]
    exact le_mul_of_one_le_right h.coe_nonneg hpow
  rw [he]
  gcongr

include k hp hu hj hassoc hadapt hsmp hc in
/-- Every original starting point has zero probability of a positive-time
window hit of a set of original capacity zero, with no Borel premise on the set. -/
theorem zero_window (δ L : ℝ≥0) (hδ : 0 < δ) (hL : 0 < L) (x : X)
    (A : Set X) (hA : FormCapacity.capacity μ j A = 0) : (d.law x) (hit A δ L) = 0 := by
  let : IsProbabilityMeasure (d.law x) := d.probability x
  let K : ℝ := Real.exp L * ‖R δ (NNReal.coe_pos.mpr hδ) x‖ * (1+(L:ℝ))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  by_contra hne
  have hfin := measure_ne_top (d.law x) (hit A δ L)
  let a := ((d.law x) (hit A δ L)).toReal
  have ha : 0 < a := ENNReal.toReal_pos hne hfin
  let ε := a / (2*(K+1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hcap : FormCapacity.capacity μ j A < ENNReal.ofReal (ε^2) := by rw [hA]; positivity
  unfold FormCapacity.capacity at hcap
  obtain ⟨U,hcap⟩ := iInf_lt_iff.mp hcap
  obtain ⟨hU,hcap⟩ := iInf_lt_iff.mp hcap
  obtain ⟨hsub,hcap⟩ := iInf_lt_iff.mp hcap
  have hcap' : FormCapacity.capacity μ j U < ENNReal.ofReal (ε^2) := by
    rwa [FormCapacity.capacity_open μ j U hU]
  obtain ⟨u,hut,hun⟩ := FormCapacityApproximateTest.exists_test μ j U hU ε hε hcap'
  have hmono : hit A δ L ⊆ hit U δ L := fun _ ⟨t,ht,htA⟩ ↦ ⟨t,ht,hsub htA⟩
  have hb := (measure_mono hmono).trans
    (open_le μ p k d hadapt hsmp hc hp r C hu s j hj hassoc δ L hδ hL x U hU u hut)
  have hnorm : a ≤ K * ‖u‖ := by
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    rw [ENNReal.toReal_ofReal (mul_nonneg hK (norm_nonneg u))] at ht
    exact ht
  have hsmall : K * ε ≤ a / 2 := by
    dsimp [ε]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (show 0 < 2*(K+1) by positivity)).mpr
    have := mul_nonneg ha.le (show 0 ≤ K+1-K by linarith)
    nlinarith
  linarith [hnorm,(mul_le_mul_of_nonneg_left hun.le hK).trans hsmall]

include k hp hu hj hassoc hadapt hsmp hc in
/-- From every original start the actual path avoids each capacity-zero set
at every strictly positive time on a single event of full probability. -/
theorem zero_positive_hit (x : X) (A : Set X) (hA : FormCapacity.capacity μ j A = 0) :
    (d.law x) {ω | ∃ t > (0 : ℝ≥0), d.path t ω ∈ A} = 0 := by
  let L (n : ℕ) : ℝ≥0 := (n : ℝ≥0) + 1
  let δ (n : ℕ) : ℝ≥0 := 1/L n
  have hL (n : ℕ) : 0 < L n := by dsimp [L]; positivity
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; exact div_pos one_pos (hL n)
  have he : {ω | ∃ t > (0 : ℝ≥0), d.path t ω ∈ A} ⊆ ⋃ n : ℕ, hit A (δ n) (L n) := by
    rintro ω ⟨t,ht,htA⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (max t (1/t))
    have hnL : max t (1/t) ≤ L n := hn.le.trans (le_add_of_nonneg_right zero_le)
    have hLo : δ n ≤ t := by
      dsimp [δ]
      apply (div_le_iff₀ (hL n)).mpr
      have hh := (div_le_iff₀ ht).mp ((le_max_right t (1/t)).trans hnL)
      simpa only [mul_comm] using hh
    have hHi : t ≤ δ n+L n := (le_max_left t (1/t)).trans
      (hnL.trans (le_add_of_nonneg_left zero_le))
    exact mem_iUnion.mpr ⟨n,t,⟨hLo,hHi⟩,htA⟩
  have hz (n : ℕ) : (d.law x) (hit A (δ n) (L n)) = 0 :=
    zero_window μ p k d hadapt hsmp hc hp r C hu s j hj hassoc (δ n) (L n) (hδ n) (hL n) x A hA
  exact measure_mono_null he (measure_iUnion_null hz)

include k hp hu hj hassoc hadapt hsmp hc in
/-- From a point outside the capacity-zero set, almost every path avoids
the set at all times, including its initial time. -/
theorem ae_avoid (x : X) (A : Set X) (hA : FormCapacity.capacity μ j A = 0)
    (hx : x ∉ A) (hstart : ∀ᵐ ω ∂d.law x, d.path 0 ω = x) :
    ∀ᵐ ω ∂d.law x, ∀ t : ℝ≥0, d.path t ω ∉ A := by
  have hpositive : ∀ᵐ ω ∂d.law x, ¬ ∃ t > (0 : ℝ≥0), d.path t ω ∈ A := by
    rw [ae_iff]
    simpa only [not_not] using
      zero_positive_hit μ p k d hadapt hsmp hc hp r C hu s j hj hassoc x A hA
  filter_upwards [hpositive, hstart] with ω hpω hzero t
  intro hhit
  rcases eq_zero_or_pos t with ht | ht
  · rw [ht, hzero] at hhit
    exact hx hhit
  · exact hpω ⟨t, ht, hhit⟩

end BCCK.SourcePositiveTimePolarHit

module
public import BCCK.GasketInfiniteEnergyCauchy
public import BCCK.GasketProperness
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Closed energy convergence on the original measured one-sided gasket -/

@[expose] public section
open Filter Function Set MeasureTheory
open scoped ENNReal Topology BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketInfiniteEnergyClosed
open GasketDilationSpace GasketAddresses GasketInfinitePaths GasketNormalizedMeasure

local notation "μ" => normalized
local notation "E" => GasketInfiniteEnergy.energy
local notation "P" => GasketInfiniteEnergyLimits.pullback

/-- Continuous restrictions to the genuine copies determine a globally continuous function,
because each point has an ambient neighborhood inside one actual copy. -/
theorem continuous_of_restrictions (v : Space → ℝ)
    (h : ∀ n : ℕ, ∃ g : C(Compact,ℝ), ∀ x : Compact,
      v (dilation (n:ℤ) (inclusion x)) = g x) : Continuous v := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2*‖x.val‖) (show (1:ℝ)<2 by norm_num)
  let U : Set Space := (fun y : Space ↦ y.val) ⁻¹'
    Metric.ball (0:GasketCompactSet.Plane) ((2:ℝ)^n/2)
  have hopen : IsOpen U := Metric.isOpen_ball.preimage continuous_subtype_val
  have hx : x ∈ U := by
    change dist x.val 0 < (2:ℝ)^n/2
    rw [dist_zero_right]
    linarith
  let a := (2:ℝ)^n
  have ha : a ≠ 0 := pow_ne_zero _ (by norm_num)
  have hmem (y : U) : a⁻¹ • y.val.val ∈ (GasketCompactSet.compact : Set GasketCompactSet.Plane) := by
    have hb : y.val.val ∈ Metric.ball (0:GasketCompactSet.Plane) ((2:ℝ)^n/2) := y.property
    have hc : y.val.val ∈ GasketProperness.copy n :=
      ((GasketProperness.carrier_inter_ball n) ▸
        (show y.val.val ∈ carrier ∩ Metric.ball (0:GasketCompactSet.Plane) ((2:ℝ)^n/2)
          from ⟨y.val.property,hb⟩)).1
    obtain ⟨z,hz,he⟩ := hc
    change a • z = y.val.val at he
    rwa [← he,smul_smul,inv_mul_cancel₀ ha,one_smul]
  let q : U → Compact := fun z ↦ ⟨a⁻¹ • z.val.val,hmem z⟩
  have hq : Continuous q := by
    apply Continuous.subtype_mk
    have hval : Continuous (fun z : U ↦ z.val.val) :=
      continuous_subtype_val.comp (continuous_subtype_val : Continuous (fun z : U ↦ z.val))
    exact hval.const_smul a⁻¹
  obtain ⟨g,hg⟩ := h n
  have eq (z : U) : dilation (n:ℤ) (inclusion (q z)) = z.val := by
    apply Subtype.ext
    change ((2:ℝ)^(n:ℤ)) • (a⁻¹ • z.val.val) = z.val.val
    rw [zpow_natCast,smul_smul,show (2:ℝ)^n*a⁻¹ = 1 from mul_inv_cancel₀ ha,one_smul]
  have hU : ContinuousOn v U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hv : (U.domRestrict v) = g ∘ q := by
      funext z
      exact (congrArg v (eq z).symm).trans (hg (q z))
    rw [hv]
    exact g.continuous.comp hq
  exact (hU x hx).continuousAt (hopen.mem_nhds hx)

/-- The genuine (L^2) plus energy Cauchy limit admits a continuous representative
with finite energy, and convergence also holds in energy. -/
theorem closed_form_limit (u : ℕ → Space → ℝ) (hc : ∀ n, Continuous (u n))
    (hu : ∀ n, MemLp (u n) 2 μ) (hf : ∀ n, E (u n) < ∞)
    (hL : CauchySeq (fun n ↦ (hu n).toLp (u n))) (hE : GasketInfiniteEnergyCauchy.EnergyCauchy u) :
    ∃ (v : Space → ℝ) (hv : MemLp v 2 μ), Continuous v ∧ E v < ∞ ∧
      Tendsto (fun n ↦ (hu n).toLp (u n)) atTop (𝓝 (hv.toLp v)) ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, E (u n-v) ≤ ENNReal.ofReal ε := by
  have hl (m : ℤ) : ∃ g : C(Compact,ℝ), Tendsto (fun n ↦ P (u n) (hc n) m) atTop (𝓝 g) :=
    cauchySeq_tendsto_of_complete (GasketInfiniteEnergyCauchy.compact_cauchy u hc hu hL hE m)
  have hp (x : Space) : ∃ v : ℝ, Tendsto (fun n ↦ u n x) atTop (𝓝 v) := by
    obtain ⟨m,y,he⟩ := exists_cell x
    obtain ⟨g,hg⟩ := hl (m:ℤ)
    refine ⟨g y,?_⟩
    rw [← he]
    exact (continuous_eval_const y).tendsto g |>.comp hg
  choose v hv using hp
  have hcv : Continuous v := by
    apply continuous_of_restrictions
    intro m
    obtain ⟨g,hg⟩ := hl (m:ℤ)
    refine ⟨g,fun x ↦ ?_⟩
    exact tendsto_nhds_unique (hv (dilation (m:ℤ) (inclusion x)))
      ((continuous_eval_const x).tendsto g |>.comp hg)
  let W := fun n ↦ (hu n).toLp (u n)
  obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete hL
  let : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
  have hw' : Tendsto W atTop (𝓝 w) := hw
  obtain ⟨k,hk,hkw⟩ := (tendstoInMeasure_of_tendsto_Lp hw').exists_seq_tendsto_ae
  have hEq : v =ᵐ[μ] (w : Space → ℝ) := by
    filter_upwards [hkw,ae_all_iff.mpr (fun n ↦ (hu n).coeFn_toLp)] with x hx hxn
    apply tendsto_nhds_unique ((hv x).comp hk.tendsto_atTop)
    apply hx.congr
    intro n
    exact hxn (k n)
  have hm : MemLp v 2 μ := (memLp_congr_ae hEq).2 (Lp.memLp w)
  have he : hm.toLp v = w := by
    apply Lp.ext
    exact (hm.coeFn_toLp).trans hEq
  have hconv : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, E (u n-v) ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨N,hN⟩ := hE ε hε
    refine ⟨N,fun n hn ↦ ?_⟩
    apply @GasketInfiniteEnergyLimits.energy_le_of_pointwise ℕ atTop inferInstance
      (fun j ↦ u n-u j) (u n-v)
    · intro x
      exact tendsto_const_nhds.sub (hv x)
    · exact eventually_atTop.mpr ⟨N,fun j hj ↦ hN n hn j hj⟩
  obtain ⟨N,hN⟩ := hconv 1 zero_lt_one
  have hdiff : E (u N-v) < ∞ := (hN N le_rfl).trans_lt ENNReal.ofReal_lt_top
  have hneg : E ((-1:ℝ) • (u N-v)) < ∞ := by
    rw [GasketInfiniteEnergyQuadratic.energy_smul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hdiff
  have hfv : E v < ∞ := by
    have H : v = u N + (-1:ℝ) • (u N-v) := by
      funext x
      change v x = u N x + (-1)*(u N x - v x)
      ring
    rw [H]
    exact (GasketInfiniteEnergyQuadratic.energy_add_le _ _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) (hf N),
        ENNReal.mul_lt_top (by norm_num) hneg⟩)
  exact ⟨v,hm,hcv,hfv,he.symm ▸ hw',hconv⟩

end BCCK.GasketInfiniteEnergyClosed

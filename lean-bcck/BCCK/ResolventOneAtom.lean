module

public import BCCK.ResolventZeroAtom
public import BCCK.HeatResolventReconstruction

/-! # Absence of zero original-generator spectral mass

The actual original heat evolution decays strongly. Its proved resolvent CFC
formula and finite dominated convergence exclude the resolvent endpoint one.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section
namespace BCCK.ResolventOneAtom
open HeatResolventRangeCalculus HeatResolventComplexification

/-- Original scalar heat multipliers concentrate exactly at resolvent coordinate one. -/
theorem phi_index_tendsto (ρ : Coordinate) :
    Tendsto (fun n : ℕ ↦ phi ((n : ℝ) + 1) ρ) atTop
      (𝓝 ({ρ : Coordinate | (ρ : ℝ) = 1}.indicator (fun _ ↦ (1 : ℝ)) ρ)) := by
  by_cases hz : (ρ : ℝ) = 0
  · have hnot : ρ ∉ {ρ : Coordinate | (ρ : ℝ) = 1} := by change (ρ : ℝ) ≠ 1; linarith
    simp only [indicator_of_notMem hnot]
    convert (tendsto_const_nhds (x := (0 : ℝ))) using 1
    funext n
    exact phi_apply_zero _ (by positivity) ρ hz
  · have hpos : 0 < (ρ : ℝ) := lt_of_le_of_ne ρ.property.1 (Ne.symm hz)
    by_cases ho : (ρ : ℝ) = 1
    · simp only [indicator_of_mem (show ρ ∈ {ρ : Coordinate | (ρ : ℝ) = 1} from ho)]
      convert (tendsto_const_nhds (x := (1 : ℝ))) using 1
      funext n
      rw [phi_apply_pos _ (by positivity) ρ hpos, ho]
      simp
    · have hnot : ρ ∉ {ρ : Coordinate | (ρ : ℝ) = 1} := ho
      simp only [indicator_of_notMem hnot]
      have hlt : (ρ : ℝ) < 1 := lt_of_le_of_ne ρ.property.2 ho
      have hi : 0 < (ρ : ℝ)⁻¹ - 1 := sub_pos.mpr ((one_lt_inv₀ hpos).mpr hlt)
      have hN := (tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop).atTop_add
          (tendsto_const_nhds (x := (1 : ℝ)))
      have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hN.atTop_mul_const hi)
      convert ht using 1
      funext n
      rw [phi_apply_pos _ (by positivity) ρ hpos]
      congr 1
      ring

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
  (p : ℝ → X → X → ℝ)
  (hp : Measurable (fun q : ℝ × (X × X) ↦ p q.1 q.2.1 q.2.2))
  (hn : ∀ t > 0, ∀ x y, 0 ≤ p t x y)
  (hmass : ∀ t > 0, ∀ x, (∫ y, p t x y ∂μ) = 1)
  (hsym : ∀ t x y, p t x y = p t y x)
  (r C : ℝ) (hu : ∀ t > 0, ∀ x y, p t x y ≤ C * t ^ (-r))
  (hc : HeatLaplaceResolvent.OrbitContinuous μ p hp hn hmass hsym r C hu)
  (hCK : ∀ s > 0, ∀ t > 0, ∀ x y,
    Integrable (fun z ↦ p s x z * p t z y) μ ∧
      (∫ z, p s x z * p t z y ∂μ) = p (s + t) x y)
local notation "H" => Lp ℂ 2 μ
local notation "R" => HeatResolventComplexification.operator μ p hp hn hmass hsym r C hu hc
local notation "L" => calculus μ p hp hn hmass hsym r C hu hc hCK

include hCK in
/-- The genuine original complex heat evolution inherits the proved real long-time decay. -/
theorem evolution_tendsto_zero (hr : 0 < r) (u : H) :
    Tendsto (fun t : ℝ ↦ HeatComplexEvolution.evolution μ p hp hn hmass hsym r C hu t u)
      atTop (𝓝 0) := by
  have hreal := ((ofReal μ).continuous.tendsto 0).comp
    (HeatL2Decay.tendsto_zero μ p hp hn hmass hsym r C hu hCK hr (realPart μ u))
  have himag := ((ofReal μ).continuous.tendsto 0).comp
    (HeatL2Decay.tendsto_zero μ p hp hn hmass hsym r C hu hCK hr (imagPart μ u))
  simpa only [map_zero, smul_zero, add_zero, Function.comp_def,
    HeatComplexEvolution.evolution_apply] using hreal.add (himag.const_smul Complex.I)

/-- The actual scalar original-resolvent measure has no mass at coordinate one. -/
theorem measure_one (hr : 0 < r) (u : H) :
    ResolventSpectralMeasure.measure μ p hp hn hmass hsym r C hu hc hCK u
      {ρ | (ρ : ℝ) = 1} = 0 := by
  let ν := ResolventSpectralMeasure.measure μ p hp hn hmass hsym r C hu hc hCK u
  let Z : Set Coordinate := {ρ | (ρ : ℝ) = 1}
  have hZ : MeasurableSet Z := measurableSet_eq_fun continuous_subtype_val.measurable
    measurable_const
  have hlim : ∀ ρ : Coordinate, Tendsto (fun n : ℕ ↦ (phi ((n : ℝ) + 1) ρ) ^ 2)
      atTop (𝓝 (Z.indicator (fun _ ↦ (1 : ℝ)) ρ)) := by
    intro ρ
    have h := (phi_index_tendsto ρ).pow 2
    by_cases hz : ρ ∈ Z
    · simpa only [show {ρ : Coordinate | (ρ : ℝ) = 1} = Z from rfl,
        indicator_of_mem hz, one_pow] using h
    · simpa only [show {ρ : Coordinate | (ρ : ℝ) = 1} = Z from rfl,
        indicator_of_notMem hz, zero_pow (by decide : 2 ≠ 0)] using h
  have hD := tendsto_integral_of_dominated_convergence (μ := ν) (fun _ ↦ (1 : ℝ))
    (fun n ↦ ((phi ((n : ℝ) + 1)).continuous.pow 2).aestronglyMeasurable)
    (integrable_const 1)
    (fun n ↦ Filter.Eventually.of_forall (fun ρ ↦ show ‖(phi ((n : ℝ) + 1) ρ) ^ 2‖ ≤ 1 by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hb := phi_bounds ((n : ℝ) + 1) (by positivity) ρ
      nlinarith [hb.1, hb.2])) (Filter.Eventually.of_forall hlim)
  have hN : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop).atTop_add
      tendsto_const_nhds
  have hzero : Tendsto (fun n : ℕ ↦ ∫ ρ, (phi ((n : ℝ) + 1) ρ) ^ 2 ∂ν)
      atTop (𝓝 0) := by
    have hm := (((evolution_tendsto_zero μ p hp hn hmass hsym r C hu hCK hr u).comp hN).norm).pow 2
    simp only [norm_zero, zero_pow (by decide : 2 ≠ 0)] at hm
    convert hm using 1
    funext n
    simp only [Function.comp_apply]
    rw [HeatResolventReconstruction.evolution_eq_candidate
      μ p hp hn hmass hsym r C hu hc hCK _ (by positivity)]
    exact (ResolventSpectralMeasure.norm_calculus_apply_sq
      μ p hp hn hmass hsym r C hu hc hCK u (phi ((n : ℝ) + 1))).symm
  have hi : (∫ ρ, Z.indicator (fun _ ↦ (1 : ℝ)) ρ ∂ν) = 0 :=
    tendsto_nhds_unique hD hzero
  change (∫ ρ, Z.indicator (1 : Coordinate → ℝ) ρ ∂ν) = 0 at hi
  rw [integral_indicator_one hZ] at hi
  exact (ENNReal.toReal_eq_zero_iff (ν Z)).mp hi |>.resolve_right (measure_ne_top ν Z)

include hCK in
/-- The actual real-line resolvent scalar measure has no atom at generator frequency zero. -/
theorem real_measure_one (hr : 0 < r) (u : H) :
    HeatResolventComplexification.spectralMeasure μ p hp hn hmass hsym r C hu hc u {1} = 0 := by
  rw [ResolventSpectralMeasure.real_measure_singleton μ p hp hn hmass hsym r C hu hc hCK]
  exact measure_one μ p hp hn hmass hsym r C hu hc hCK hr u

end BCCK.ResolventOneAtom

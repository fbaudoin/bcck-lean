module
public import BCCK.GasketEnergyDensity

/-! # Actual L² density of the compactly supported finite-energy core -/

@[expose] public section
open Filter Function MeasureTheory Set
open scoped ENNReal Topology BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketEnergyL2Density
open GasketDilationSpace GasketNormalizedMeasure GasketEnergyDensity

local notation "μ" => normalized
local notation "H" => Lp ℝ (2:ℝ≥0∞) μ
local notation "E" => GasketInfiniteEnergy.energy

/-- A compactly supported continuous function can also be approximated in the actual
normalized L² norm by compactly supported continuous finite-energy functions. -/
theorem exists_L2_approximation (f : C(Space,ℝ)) (hf : HasCompactSupport f)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ g : C(Space,ℝ), HasCompactSupport g ∧ E g < ∞ ∧
      eLpNorm (f-g : Space → ℝ) 2 μ < ENNReal.ofReal ε := by
  let : IsFiniteMeasureOnCompacts μ := finiteOnCompacts
  obtain ⟨K,hK,hfK,happ⟩ := exists_uniform_approximation f hf
  let A := (μ K) ^ (1 / (2:ℝ))
  have hA : A ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK.measure_ne_top
  let δ := ε/(A.toReal+1)
  have hpos : 0 < A.toReal+1 := by positivity
  have hδ : 0 < δ := div_pos hε hpos
  obtain ⟨g,hgE,hgK,herr⟩ := happ δ hδ
  have hg : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact hK hgK
  refine ⟨g,hg,hgE,?_⟩
  have hnorm : eLpNorm (f-g : Space → ℝ) 2 μ ≤
      eLpNorm (K.indicator (fun _ ↦ δ)) 2 μ := by
    apply eLpNorm_mono (f.continuous.sub g.continuous).aestronglyMeasurable
    intro x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      change ‖f x-g x‖ ≤ ‖δ‖
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hδ]
      rw [abs_sub_comm]
      exact herr x
    · have hfg : f x = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hfK h))
      have hgg : g x = 0 := by
        by_contra he
        exact hx (hgK he)
      change ‖f x-g x‖ ≤ ‖K.indicator (fun _ ↦ δ) x‖
      rw [hfg,hgg,sub_self,Set.indicator_of_notMem hx]
  refine hnorm.trans_lt ?_
  rw [eLpNorm_indicator_const hK.isClosed.measurableSet.nullMeasurableSet
    (by norm_num) (by norm_num),Real.enorm_of_nonneg hδ.le]
  change ENNReal.ofReal δ * A < ENNReal.ofReal ε
  rw [← ENNReal.ofReal_toReal hA,← ENNReal.ofReal_mul hδ.le]
  apply (ENNReal.ofReal_lt_ofReal_iff hε).mpr
  dsimp [δ]
  rw [div_mul_eq_mul_div,div_lt_iff₀ hpos]
  nlinarith

/-- The compactly supported continuous finite-energy functions give a dense subset
of the original normalized L² space. -/
theorem dense_core : Dense {u : H | ∃ (g : C(Space,ℝ)) (hg : MemLp g 2 μ),
    HasCompactSupport g ∧ E g < ∞ ∧ hg.toLp g = u} := by
  let : ProperSpace Space := GasketProperness.euclidean_proper
  let : IsFiniteMeasureOnCompacts μ := finiteOnCompacts
  apply Metric.dense_iff.mpr
  intro u ε hε
  let η := ε/2
  have hη : 0 < η := by dsimp [η]; positivity
  have hu : MemLp (u : Space → ℝ) 2 μ := Lp.memLp u
  obtain ⟨f,hfs,hfn,hfc,hf⟩ := hu.exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2:ℝ≥0∞) ≠ ∞) (ENNReal.ofReal_pos.mpr hη).ne'
  let F : C(Space,ℝ) := ⟨f,hfc⟩
  obtain ⟨g,hgs,hgE,hgn⟩ := exists_L2_approximation F hfs η hη
  have hg : MemLp g 2 μ := g.continuous.memLp_of_hasCompactSupport hgs
  have heu : hu.toLp (u : Space → ℝ) = u := Lp.ext hu.coeFn_toLp
  have hd₁ : edist u (hf.toLp f) ≤ ENNReal.ofReal η := by
    rw [← heu,Lp.edist_toLp_toLp]
    exact hfn
  have hd₂ : edist (hf.toLp f) (hg.toLp g) < ENNReal.ofReal η := by
    rw [Lp.edist_toLp_toLp]
    exact hgn
  have h₁ := (edist_le_ofReal hη.le).mp hd₁
  have h₂ := edist_lt_ofReal.mp hd₂
  have hd : dist (hg.toLp g) u < ε := by
    rw [dist_comm]
    have ht := dist_triangle u (hf.toLp f) (hg.toLp g)
    dsimp [η] at h₁ h₂
    linarith
  exact ⟨hg.toLp g,hd,g,hg,hgs,hgE,rfl⟩

/-- The closed candidate form domain is dense in the original normalized L² space. -/
theorem dense_domain : Dense GasketInfiniteEnergyDomain.domain :=
  dense_core.mono (by
    rintro u ⟨g,hg,_,hge,h⟩
    exact ⟨g,hg,g.continuous,hge,h⟩)

end BCCK.GasketEnergyL2Density

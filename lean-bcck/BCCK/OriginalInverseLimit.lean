module

public import BCCK.SpectralCutoffDomain
public import BCCK.NestedL2Sections

/-! # Exact spectral energy and the common original inverse cutoff limit

Finite actual original spectral energy controls the universal cutoff sequence;
the resulting common partial operator is linked to its derived cyclic candidate.
-/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
namespace BCCK.OriginalInverseLimit
open HeatResolventRangeCalculus GeneratorScalarMeasure OriginalSpectralGamma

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

local notation "ν" => ResolventSpectralMeasure.measure μ p hp hn hmass hsym r C hu hc hCK

local notation "J" => ResolventCyclicCalculus.action μ p hp hn hmass hsym r C hu hc hCK


/-- Both resolvent endpoints are genuinely null for each original vector under source decay. -/
theorem ae_interior (hr : 0 < r) (u : H) :
    ∀ᵐ (ρ : Coordinate) ∂ν u, (ρ : ℝ) ≠ 0 ∧ (ρ : ℝ) ≠ 1 := by
  have hz := ae_resolvent_ne_zero μ p hp hn hmass hsym r C hu hc hCK u
  have ho : ∀ᵐ (ρ : Coordinate) ∂ν u, (ρ : ℝ) ≠ 1 := by
    rw [ae_iff]
    simpa only [not_not] using
      ResolventOneAtom.measure_one μ p hp hn hmass hsym r C hu hc hCK hr u
  exact hz.and ho

/-- Actual scalar cutoff L² vectors converge to the exact singular inverse model vector. -/
theorem scalar_cutoff_tendsto (hr : 0 < r) (γ : ℝ) (hγ : 0 < γ) (u : H)
    (he : inverseEnergy μ p hp hn hmass hsym r C hu hc hCK γ u < ∞) :
    Tendsto (fun n ↦ ContinuousMap.toLp 2 (ν u) ℝ (InverseSpectralCutoff.cutoff γ hγ n))
      atTop (𝓝 (SpectralInverseMultiplication.inverse (ν u) γ parameter
        ⟨one μ p hp hn hmass hsym r C hu hc hCK u,
          (one_mem_domain_iff μ p hp hn hmass hsym r C hu hc hCK γ hγ u).mpr he⟩)) := by
  let f : SpectralInverseMultiplication.domain (ν u) γ parameter :=
    ⟨one μ p hp hn hmass hsym r C hu hc hCK u,
      (one_mem_domain_iff μ p hp hn hmass hsym r C hu hc hCK γ hγ u).mpr he⟩
  let v := SpectralInverseMultiplication.inverse (ν u) γ parameter f
  have hv : ∀ᵐ (ρ : Coordinate) ∂ν u, v ρ = parameter ρ ^ (-γ) := by
    filter_upwards [SpectralInverseMultiplication.coeFn_inverse (ν u) γ parameter f,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (ν u) (1 : C(Coordinate, ℝ))] with ρ hv h1
    change v ρ = parameter ρ ^ (-γ) * f.val ρ at hv
    rw [show f.val ρ = 1 from h1, mul_one] at hv
    exact hv
  have hvpos : ∀ᵐ (ρ : Coordinate) ∂ν u, 0 ≤ v ρ := by
    filter_upwards [hv] with ρ hρ
    rw [hρ]
    exact Real.rpow_nonneg (parameter_nonneg ρ) _
  have hdom (n : ℕ) : ∀ᵐ (ρ : Coordinate) ∂ν u,
      ‖(InverseSpectralCutoff.cutoff γ hγ n ρ - v ρ) ^ 2‖ ≤ (v ρ) ^ 2 := by
    filter_upwards [hv, hvpos, ae_interior μ p hp hn hmass hsym r C hu hc hCK hr u]
      with ρ hv hv0 hρ
    have hb := InverseSpectralCutoff.cutoff_le_inverse γ hγ n ρ hρ.1 hρ.2
    rw [← hv] at hb
    have hn := InverseSpectralCutoff.cutoff_nonneg γ hγ n ρ
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hlim : ∀ᵐ (ρ : Coordinate) ∂ν u,
      Tendsto (fun n ↦ (InverseSpectralCutoff.cutoff γ hγ n ρ - v ρ) ^ 2)
        atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hv, ae_interior μ p hp hn hmass hsym r C hu hc hCK hr u] with ρ hv hρ
    simpa only [hv, sub_self, zero_pow (by decide : 2 ≠ 0)] using
      ((InverseSpectralCutoff.cutoff_tendsto γ hγ ρ hρ.1 hρ.2).sub_const (v ρ)).pow 2
  have hD := tendsto_integral_of_dominated_convergence (μ := ν u) (fun ρ ↦ (v ρ) ^ 2)
    (fun n ↦ (((InverseSpectralCutoff.cutoff γ hγ n).continuous.aestronglyMeasurable).sub
      (Lp.aestronglyMeasurable v)).pow 2) (Lp.memLp v).integrable_sq hdom hlim
  simp only [integral_zero] at hD
  have hs (n : ℕ) :
      ‖ContinuousMap.toLp 2 (ν u) ℝ (InverseSpectralCutoff.cutoff γ hγ n) - v‖ ^ 2 =
        ∫ ρ, (InverseSpectralCutoff.cutoff γ hγ n ρ - v ρ) ^ 2 ∂ν u := by
    rw [← real_inner_self_eq_norm_sq, PAM.L2Pairing.inner_eq_integral_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp 2 (ν u) ℝ
      (InverseSpectralCutoff.cutoff γ hγ n)) v,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (ν u)
        (InverseSpectralCutoff.cutoff γ hγ n)] with ρ hsub hcut
    rw [hsub]
    simp only [Pi.sub_apply, hcut, pow_two]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  change Tendsto (fun n ↦ ∫ ρ,
    (InverseSpectralCutoff.cutoff γ hγ n ρ - v ρ) ^ 2 ∂ν u) atTop (𝓝 0) at hD
  have ht := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hD
  simpa only [Function.comp_def, ← hs, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), Real.sqrt_zero] using ht

/-- Finite exact spectral energy makes the same original complex cutoff operators converge. -/
theorem operator_tendsto_cyclicInverse (hr : 0 < r) (γ : ℝ) (hγ : 0 < γ) (u : H)
    (he : inverseEnergy μ p hp hn hmass hsym r C hu hc hCK γ u < ∞) :
    Tendsto (fun n ↦ SpectralCutoffDomain.operator
      μ p hp hn hmass hsym r C hu hc hCK γ hγ n u) atTop
        (𝓝 (cyclicInverse μ p hp hn hmass hsym r C hu hc hCK γ hγ u he)) :=
  ResolventCyclicCalculus.tendsto_action μ p hp hn hmass hsym r C hu hc hCK u
    (InverseSpectralCutoff.cutoff γ hγ) _
    (scalar_cutoff_tendsto μ p hp hn hmass hsym r C hu hc hCK hr γ hγ u he)

/-- Exact finite spectral energy implies membership in the common complex-linear inverse domain. -/
theorem mem_domain_of_inverseEnergy_lt_top (hr : 0 < r) (γ : ℝ) (hγ : 0 < γ) (u : H)
    (he : inverseEnergy μ p hp hn hmass hsym r C hu hc hCK γ u < ∞) :
    u ∈ SpectralCutoffDomain.domain μ p hp hn hmass hsym r C hu hc hCK γ hγ :=
  ⟨_, operator_tendsto_cyclicInverse μ p hp hn hmass hsym r C hu hc hCK hr γ hγ u he⟩

/-- The common complex-linear cutoff limit agrees with the derived finite-energy cyclic value. -/
theorem inverse_eq_cyclicInverse (hr : 0 < r) (γ : ℝ) (hγ : 0 < γ) (u : H)
    (he : inverseEnergy μ p hp hn hmass hsym r C hu hc hCK γ u < ∞) :
    SpectralCutoffDomain.inverse μ p hp hn hmass hsym r C hu hc hCK γ hγ
      ⟨u, mem_domain_of_inverseEnergy_lt_top μ p hp hn hmass hsym r C hu hc hCK hr γ hγ u he⟩ =
        cyclicInverse μ p hp hn hmass hsym r C hu hc hCK γ hγ u he :=
  tendsto_nhds_unique
    (SpectralCutoffDomain.operator_tendsto_inverse μ p hp hn hmass hsym r C hu hc hCK γ hγ _)
    (operator_tendsto_cyclicInverse μ p hp hn hmass hsym r C hu hc hCK hr γ hγ u he)

/-- Cauchy convergence of the same actual original cutoffs forces genuine finite spectral energy. -/
theorem inverseEnergy_lt_top_of_mem_domain (hr : 0 < r) (γ : ℝ) (hγ : 0 < γ) (u : H)
    (hu' : u ∈ SpectralCutoffDomain.domain μ p hp hn hmass hsym r C hu hc hCK γ hγ) :
    inverseEnergy μ p hp hn hmass hsym r C hu hc hCK γ u < ∞ := by
  let q : ℕ → Lp ℝ 2 (ν u) := fun n ↦
    ContinuousMap.toLp 2 (ν u) ℝ (InverseSpectralCutoff.cutoff γ hγ n)
  have hC := (SpectralCutoffDomain.mem_domain_iff_cauchy
    μ p hp hn hmass hsym r C hu hc hCK γ hγ u).mp hu'
  have hq : CauchySeq q := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hC ε hε
    refine ⟨N, fun m hm n hn' ↦ ?_⟩
    rw [← (J u).dist_map]
    change dist (J u (ContinuousMap.toLp 2 (ν u) ℝ (InverseSpectralCutoff.cutoff γ hγ m)))
      (J u (ContinuousMap.toLp 2 (ν u) ℝ (InverseSpectralCutoff.cutoff γ hγ n))) < ε
    rw [ResolventCyclicCalculus.action_toLp, ResolventCyclicCalculus.action_toLp]
    exact hN m hm n hn'
  obtain ⟨g, hg⟩ : ∃ g, Tendsto q atTop (𝓝 g) := ⟨_, hq.tendsto_limUnder⟩
  have hpoint : ∀ᵐ (ρ : Coordinate) ∂ν u,
      Tendsto (fun n ↦ q n ρ) atTop (𝓝 (parameter ρ ^ (-γ))) := by
    have hrep : ∀ᵐ (ρ : Coordinate) ∂ν u, ∀ n,
        q n ρ = InverseSpectralCutoff.cutoff γ hγ n ρ :=
      ae_all_iff.mpr (fun n ↦ ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (ν u)
        (InverseSpectralCutoff.cutoff γ hγ n))
    filter_upwards [hrep, ae_interior μ p hp hn hmass hsym r C hu hc hCK hr u] with ρ hrep hρ
    exact (InverseSpectralCutoff.cutoff_tendsto γ hγ ρ hρ.1 hρ.2).congr
      (fun n ↦ (hrep n).symm)
  have heq := NestedL2Sections.ae_eq_of_L2_limit (ν u) q g
    (fun ρ ↦ parameter ρ ^ (-γ)) hg hpoint
  apply (one_mem_domain_iff μ p hp hn hmass hsym r C hu hc hCK γ hγ u).mp
  constructor
  · filter_upwards [ae_interior μ p hp hn hmass hsym r C hu hc hCK hr u] with ρ hρ
    intro hz
    exact False.elim (((parameter_eq_zero_iff ρ).mp hz).elim hρ.1 hρ.2)
  · have hw : SpectralInverseMultiplication.inverseValue γ parameter
        (one μ p hp hn hmass hsym r C hu hc hCK u) =ᵐ[ν u] g := by
      filter_upwards [heq, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (ν u)
        (1 : C(Coordinate, ℝ))] with ρ heq h1
      change parameter ρ ^ (-γ) * (one μ p hp hn hmass hsym r C hu hc hCK u) ρ = g ρ
      rw [show (one μ p hp hn hmass hsym r C hu hc hCK u) ρ = 1 from h1, mul_one]
      exact heq
    exact (Lp.memLp g).ae_eq hw.symm

/-- The common actual complex-linear inverse domain is exactly the source spectral energy domain. -/
theorem mem_domain_iff_inverseEnergy_lt_top (hr : 0 < r) (γ : ℝ) (hγ : 0 < γ) (u : H) :
    u ∈ SpectralCutoffDomain.domain μ p hp hn hmass hsym r C hu hc hCK γ hγ ↔
      inverseEnergy μ p hp hn hmass hsym r C hu hc hCK γ u < ∞ :=
  ⟨inverseEnergy_lt_top_of_mem_domain μ p hp hn hmass hsym r C hu hc hCK hr γ hγ u,
    mem_domain_of_inverseEnergy_lt_top μ p hp hn hmass hsym r C hu hc hCK hr γ hγ u⟩

include hc in
/-- The original source scalar norm condition is exactly actual weighted Bochner integrability. -/
theorem weightedHeat_integrable_iff (γ : ℝ) (u : H) :
    IntegrableOn (weightedHeat μ p hp hn hmass hsym r C hu γ u) (Ioi 0) ↔
      IntegrableOn (fun t : ℝ ↦ t ^ (γ - 1) *
        ‖HeatComplexEvolution.evolution μ p hp hn hmass hsym r C hu t u‖) (Ioi 0) := by
  have hm : AEStronglyMeasurable (weightedHeat μ p hp hn hmass hsym r C hu γ u)
      (volume.restrict (Ioi 0)) :=
    (measurable_id.pow_const (γ - 1)).aestronglyMeasurable.smul
      (HeatComplexEvolution.continuous_orbit μ p hp hn hmass hsym r C hu hc u).aestronglyMeasurable
  simp only [IntegrableOn]
  rw [← integrable_norm_iff hm]
  apply integrable_congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp only [weightedHeat, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg ht.le _)]

/-- Every original common inverse vector has exactly its genuine finite spectral energy norm. -/
theorem inverseEnergy_eq_norm_sq (hr : 0 < r) (γ : ℝ) (hγ : 0 < γ)
    (u : SpectralCutoffDomain.domain μ p hp hn hmass hsym r C hu hc hCK γ hγ) :
    inverseEnergy μ p hp hn hmass hsym r C hu hc hCK γ u =
      ENNReal.ofReal (‖SpectralCutoffDomain.inverse
        μ p hp hn hmass hsym r C hu hc hCK γ hγ u‖ ^ 2) := by
  have he := inverseEnergy_lt_top_of_mem_domain μ p hp hn hmass hsym r C hu hc hCK
    hr γ hγ u u.property
  have heq := inverse_eq_cyclicInverse μ p hp hn hmass hsym r C hu hc hCK hr γ hγ u he
  rw [heq]
  exact OriginalSpectralGamma.inverseEnergy_eq_norm_sq
    μ p hp hn hmass hsym r C hu hc hCK γ hγ u he

/-- Exact source-style Gamma formula for the common original complex-linear spectral inverse. -/
theorem bochner_gamma (hr : 0 < r) (γ : ℝ) (hγ : 0 < γ) (u : H)
    (hf : IntegrableOn (fun t : ℝ ↦ t ^ (γ - 1) *
      ‖HeatComplexEvolution.evolution μ p hp hn hmass hsym r C hu t u‖) (Ioi 0)) :
    ∃ hd : u ∈ SpectralCutoffDomain.domain μ p hp hn hmass hsym r C hu hc hCK γ hγ,
      SpectralCutoffDomain.inverse μ p hp hn hmass hsym r C hu hc hCK γ hγ ⟨u, hd⟩ =
        (Real.Gamma γ)⁻¹ • ∫ t in Ioi (0 : ℝ),
          weightedHeat μ p hp hn hmass hsym r C hu γ u t := by
  have hw := (weightedHeat_integrable_iff μ p hp hn hmass hsym r C hu hc γ u).mpr hf
  have he := OriginalSpectralGamma.inverseEnergy_lt_top
    μ p hp hn hmass hsym r C hu hc hCK γ hγ u hw
  refine ⟨mem_domain_of_inverseEnergy_lt_top
    μ p hp hn hmass hsym r C hu hc hCK hr γ hγ u he, ?_⟩
  rw [inverse_eq_cyclicInverse μ p hp hn hmass hsym r C hu hc hCK hr γ hγ u he]
  exact OriginalSpectralGamma.bochner_gamma μ p hp hn hmass hsym r C hu hc hCK γ hγ u hw

end BCCK.OriginalInverseLimit

module
public import BCCK.FundamentalColoredMixedTensor
public import BCCK.WeightedMixedCovariance

/-! Exact first-half covariance reduction to the signed original Hilbert pairing. -/

@[expose] public section
open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace BCCK.FundamentalColoredLatePairing
open PositiveMixedCovariance FundamentalColoredMixedTensor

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
local notation "G" => FundamentalColoredTensor.kernel μ p β hp hn hmass hsym hCK
  γ r C hγ h2γr hC hD hu
local notation "Late" => FundamentalColoredHalf.lateEnergy μ p β (K := RK)

def pairing (n : ℕ) (s : ℝ) (z z' y : X) : ℝ :=
  if hs : 0 < s then
    (n.factorial : ℝ) * inner ℝ (G n s hs z y).val (G n s hs z' y).val
  else 0

local notation "Pair" => pairing μ p β hp hn hmass hsym hCK γ r C hγ h2γr hC hD hu

private theorem reflected_interval_integral (T : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ s in Ico (T/2) T ∩ Ioi 0, f s) =
      ∫⁻ u in Ioc 0 (T/2), f (T-u) := by
  let R : ℝ ≃ᵐ ℝ :=
    ⟨⟨(fun s ↦ T-s), (fun s ↦ T-s), (fun s ↦ by ring), (fun s ↦ by ring)⟩,
      by change Measurable (fun s : ℝ ↦ T-s); fun_prop,
      by change Measurable (fun s : ℝ ↦ T-s); fun_prop⟩
  have hR : MeasurableEmbedding (fun s : ℝ ↦ T-s) := R.measurableEmbedding
  have he : (fun s : ℝ ↦ T-s) ⁻¹' (Ico (T/2) T ∩ Ioi 0) = Ioc 0 (T/2) := by
    ext s
    change ((T/2 ≤ T-s ∧ T-s < T) ∧ 0 < T-s) ↔ (0 < s ∧ s ≤ T/2)
    constructor
    · rintro ⟨⟨h₁,h₂⟩,_⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h₁,h₂⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  rw [← he]
  exact ((volume.measurePreserving_sub_left T).setLIntegral_comp_preimage_emb hR f _).symm

set_option maxHeartbeats 1250000 in
/-- On the first half-region the exact factorial-normalized energy integrates
the original signed Hilbert pairings of the preceding endpoint tensors. -/
theorem lateEnergy_eq_pairing (hβ : 0 ≤ β) (n : ℕ) (T : ℝ) (x y : X) :
    Late n T x y =
      ENNReal.ofReal (β^2) * ∫⁻ u in Ioc 0 (T/2), ∫⁻ z, ∫⁻ z',
        (ENNReal.ofReal (p u x z) * ENNReal.ofReal (p u x z') *
          RieszKernel.kernel (2*γ) p z z') *
          ENNReal.ofReal (Pair n (T-u) z z' y) ∂μ ∂μ := by
  let J := Ico (T/2) T ∩ Ioi (0:ℝ)
  let E := fun (s : ℝ) (a : Fin n → ℝ) ↦ AdmissibleTests.energy (μ.prod (PX n))
    (ProductFactorKernel.kernel (K := RK) (L := FK n))
    (fun q ↦ p (T-s) x q.1 * FundamentalColoredTensor.raw p β n s q.1 y (a,q.2))
  rw [FundamentalColoredHalf.lateEnergy_eq μ hRK p β hp n T x y]
  have hinner (s : ℝ) (hs : s ∈ J) :
      (∫⁻ a, AdmissibleTests.energy (μ.prod (PX n)) (ProductFactorKernel.kernel (K := RK) (L := FK n))
        (fun q ↦ ColoredHeatChainMeasure.weightedLast p (fun t z ↦ p t z y) β n T x ((s,a),q))
        ∂TM n) = ENNReal.ofReal (β^2) * ∫⁻ a, E s a ∂TM n := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro a
    have hs' : s ∈ Ioo 0 T := ⟨hs.2,hs.1.2⟩
    have hF : (fun q : X × (Fin n → X) ↦
        ColoredHeatChainMeasure.weightedLast p (fun t z ↦ p t z y) β n T x ((s,a),q)) =
        β • (fun q : X × (Fin n → X) ↦ p (T-s) x q.1 *
          FundamentalColoredTensor.raw p β n s q.1 y (a,q.2)) := by
      funext q
      simp only [ColoredHeatChainMeasure.weightedLast, AdditiveHeatConvolution.kernel,
        ite_eq_left hs', FundamentalColoredTensor.raw, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [hF, AdmissibleTests.energy_smul, abs_of_nonneg hβ, ← ENNReal.ofReal_pow hβ]
  have hflat (s : ℝ) (hs : s ∈ J) :
      (∫⁻ a, E s a ∂TM n) =
        ∫⁻ z, ∫⁻ z', (ENNReal.ofReal (p (T-s) x z) * ENNReal.ofReal (p (T-s) x z') *
            RieszKernel.kernel (2*γ) p z z') *
          ENNReal.ofReal (Pair n s z z' y) ∂μ ∂μ := by
    let F := fun q : ((Fin n → ℝ) × X) × (Fin n → X) ↦
      FundamentalColoredTensor.raw p β n s q.1.2 y (q.1.1,q.2)
    have hF : Measurable F := by
      have hmp := FundamentalWhiteJoint.measurable_ordered p β hp n
      have hmap : Measurable
          (fun q : ((Fin n → ℝ) × X) × (Fin n → X) ↦ ((s,(q.1.2,y)),fun i ↦ (q.1.1 i,q.2 i))) :=
        (measurable_const.prodMk (measurable_fst.snd.prodMk measurable_const)).prodMk
          (Measurable.of_eval fun i ↦
            ((measurable_pi_apply i).comp measurable_fst.fst).prodMk
              ((measurable_pi_apply i).comp measurable_snd))
      unfold F FundamentalColoredTensor.raw ColoredHeatChainMeasure.separatedChain
      simp_rw [← FundamentalKernel.ordered_eq_chain]
      exact hmp.comp hmap
    have hg : Measurable (p (T-s) x) :=
      hp.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have he := WeightedMixedCovariance.integrated_energy_eq (TM n) μ (PX n) hRK
      (FiniteFactorKernel.measurable_kernel hRK n) F hF (p (T-s) x) hg
    change (∫⁻ a, E s a ∂TM n) = _ at he
    rw [he]
    apply lintegral_congr
    intro z
    apply lintegral_congr
    intro z'
    rw [abs_of_nonneg (hn _ (sub_pos.mpr hs.1.2) x z),
      abs_of_nonneg (hn _ (sub_pos.mpr hs.1.2) x z'),
      RieszConvolution.factor_covariance μ γ hγ p hp hn hsym hCK]
    change _ * mixed (TM n) (PX n) (K := FK n) (FundamentalColoredTensor.raw p β n s z y)
      (FundamentalColoredTensor.raw p β n s z' y) = _
    have hm := factorial_inner_ofReal_eq μ p β hp hn hmass hsym hCK γ r C hγ h2γr hC hD hu hβ n s hs.2 z z' y
    simp only at hm
    rw [← hm]
    have hs0 : 0 < s := hs.2
    simp only [pairing, dite_eq_left hs0]
  calc
    _ = ∫⁻ s in J, ENNReal.ofReal (β^2) * ∫⁻ a, E s a ∂TM n := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_Ico.inter measurableSet_Ioi)] with s hs
      exact hinner s hs
    _ = ENNReal.ofReal (β^2) *
          ∫⁻ s in J, ∫⁻ z, ∫⁻ z',
            (ENNReal.ofReal (p (T-s) x z) * ENNReal.ofReal (p (T-s) x z') *
              RieszKernel.kernel (2*γ) p z z') * ENNReal.ofReal (Pair n s z z' y) ∂μ ∂μ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_Ico.inter measurableSet_Ioi)] with s hs
      exact hflat s hs
    _ = _ := by
      rw [reflected_interval_integral]
      simp only [sub_sub_cancel]

end BCCK.FundamentalColoredLatePairing

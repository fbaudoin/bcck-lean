module

public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Basic

/-! # Analytic consequences of normalized log-moment convexity

These are generic analytic bridges. Convexity is an explicit premise here;
no Gaussian convexity theorem, including Chen's theorem, is assumed proved.
-/

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section

namespace PAM.ConvexMomentSecants

/-- Secants based at one are monotone, including equal terminal orders. -/
theorem secant_mono (Φ : ℝ → ℝ) (hΦ : ConvexOn ℝ (Ici 1) Φ) (h1 : Φ 1 = 0)
    (r p : ℝ) (hr : 1 < r) (hrp : r ≤ p) : Φ r / (r - 1) ≤ Φ p / (p - 1) := by
  have h := hΦ.secant_mono (show (1 : ℝ) ∈ Ici 1 from le_rfl) hr.le (hr.le.trans hrp)
    (ne_of_gt hr) (ne_of_gt (hr.trans_le hrp)) hrp
  simpa only [h1, sub_zero] using h

/-- The finite positive moment parameters have the exact logarithmic comparison. -/
theorem log_moment_comparison (M : ℝ → ℝ)
    (hconv : ConvexOn ℝ (Ici 1) (fun p ↦ Real.log (M p) / p)) (h1 : M 1 = 1)
    (r p : ℝ) (hr : 1 < r) (hrp : r ≤ p) :
    p * (p - 1) / (r * (r - 1)) * Real.log (M r) ≤ Real.log (M p) := by
  have hp : 1 < p := hr.trans_le hrp
  have h := secant_mono (fun q ↦ Real.log (M q) / q) hconv (by simp [h1]) r p hr hrp
  simp only [div_div] at h
  have hrden : 0 < r * (r - 1) := mul_pos (by linarith) (by linarith)
  have hpden : 0 < p * (p - 1) := mul_pos (by linarith) (by linarith)
  have hh := (div_le_div_iff₀ hrden hpden).mp h
  calc
    _ = (Real.log (M r) * (p * (p - 1))) / (r * (r - 1)) := by ring
    _ ≤ _ := (div_le_iff₀ hrden).mpr hh

/-- Exact finite moment comparison, for genuinely positive real moment parameters. -/
theorem moment_comparison (M : ℝ → ℝ) (hM : ∀ p ≥ 1, 0 < M p)
    (hconv : ConvexOn ℝ (Ici 1) (fun p ↦ Real.log (M p) / p)) (h1 : M 1 = 1)
    (r p : ℝ) (hr : 1 < r) (hrp : r ≤ p) :
    M r ^ (p * (p - 1) / (r * (r - 1))) ≤ M p := by
  have h := log_moment_comparison M hconv h1 r p hr hrp
  rw [Real.rpow_def_of_pos (hM r hr.le)]
  apply (Real.le_log_iff_exp_le (hM p (hr.le.trans hrp))).mp
  simpa only [mul_comm] using h

/-- The exact exponential form has the same normalization. -/
theorem exp_moment_comparison (M : ℝ → ℝ) (hM : ∀ p ≥ 1, 0 < M p)
    (hconv : ConvexOn ℝ (Ici 1) (fun p ↦ Real.log (M p) / p)) (h1 : M 1 = 1)
    (r p : ℝ) (hr : 1 < r) (hrp : r ≤ p) :
    Real.exp (p * (p - 1) / (r * (r - 1)) * Real.log (M r)) ≤ M p :=
  (Real.le_log_iff_exp_le (hM p (hr.le.trans hrp))).mp
    (log_moment_comparison M hconv h1 r p hr hrp)

/-- A supplied positive-profile moment comparison transfers the exact finite secant bound. -/
theorem profile_moment_comparison (M U : ℝ → ℝ) (m₀ : ℝ) (hm₀ : 0 < m₀)
    (hM : ∀ p ≥ 1, 0 < M p)
    (hconv : ConvexOn ℝ (Ici 1) (fun p ↦ Real.log (M p) / p)) (h1 : M 1 = 1)
    (r p : ℝ) (hr : 1 < r) (hrp : r ≤ p) (hprofile : m₀ ^ p * M p ≤ U p) :
    m₀ ^ p * M r ^ (p * (p - 1) / (r * (r - 1))) ≤ U p :=
  (mul_le_mul_of_nonneg_left (moment_comparison M hM hconv h1 r p hr hrp)
    (Real.rpow_pos_of_pos hm₀ p).le).trans hprofile

/-- The second-moment specialization has exponent exactly p(p−1)/2. -/
theorem second_moment_comparison (M : ℝ → ℝ) (hM : ∀ p ≥ 1, 0 < M p)
    (hconv : ConvexOn ℝ (Ici 1) (fun p ↦ Real.log (M p) / p)) (h1 : M 1 = 1)
    (p : ℝ) (hp : 2 ≤ p) : M 2 ^ (p * (p - 1) / 2) ≤ M p := by
  simpa only [show (2 : ℝ) * (2 - 1) = 2 by norm_num] using
    moment_comparison M hM hconv h1 2 p (by norm_num) hp

/-- Convexity on [1,∞) passes through actual pointwise limits along any nontrivial filter. -/
theorem convexOn_of_tendsto {ι : Type*} (l : Filter ι) [l.NeBot]
    (F : ι → ℝ → ℝ) (Ψ : ℝ → ℝ) (hF : ∀ i, ConvexOn ℝ (Ici 1) (F i))
    (hlim : ∀ p ∈ Ici (1 : ℝ), Tendsto (fun i ↦ F i p) l (𝓝 (Ψ p))) :
    ConvexOn ℝ (Ici 1) Ψ := by
  refine ⟨convex_Ici 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxy := (convex_Ici (1 : ℝ)) hx hy ha hb hab
  apply le_of_tendsto_of_tendsto (hlim _ hxy)
    (((hlim x hx).const_mul a).add ((hlim y hy).const_mul b))
  exact Filter.Eventually.of_forall (fun i ↦ (hF i).2 hx hy ha hb hab)

/-- Eventual finite-time convexity suffices for the same pointwise-limit conclusion. -/
theorem convexOn_of_eventually_tendsto {ι : Type*} (l : Filter ι) [l.NeBot]
    (F : ι → ℝ → ℝ) (Ψ : ℝ → ℝ) (hF : ∀ᶠ i in l, ConvexOn ℝ (Ici 1) (F i))
    (hlim : ∀ p ∈ Ici (1 : ℝ), Tendsto (fun i ↦ F i p) l (𝓝 (Ψ p))) :
    ConvexOn ℝ (Ici 1) Ψ := by
  refine ⟨convex_Ici 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxy := (convex_Ici (1 : ℝ)) hx hy ha hb hab
  apply le_of_tendsto_of_tendsto (hlim _ hxy)
    (((hlim x hx).const_mul a).add ((hlim y hy).const_mul b))
  filter_upwards [hF] with i hi
  exact hi.2 hx hy ha hb hab

/-- Dividing finite-time normalized log-moment convexity by time gives convex normalized rates.
The finite-time convexity and the actual logarithmic limits remain explicit analytic premises. -/
theorem normalized_rate_convex (M : ℝ → ℝ → ℝ) (rate : ℝ → ℝ)
    (hconv : ∀ t > 0, ConvexOn ℝ (Ici 1) (fun p ↦ Real.log (M t p) / p))
    (hlim : ∀ p ≥ 1, Tendsto (fun t ↦ Real.log (M t p) / t) atTop (𝓝 (rate p))) :
    ConvexOn ℝ (Ici 1) (fun p ↦ rate p / p) := by
  apply convexOn_of_eventually_tendsto atTop
    (fun t p ↦ (Real.log (M t p) / p) / t) (fun p ↦ rate p / p)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hc := ConvexOn.smul (inv_nonneg.mpr ht.le) (hconv t ht)
    convert hc using 1
    funext p
    simp only [smul_eq_mul]
    ring
  · intro p hp
    simpa only [div_div, mul_comm] using (hlim p hp).div_const p

/-- A positive normalized rate gives the source's exact strict secant chain. -/
theorem strict_secant (Ψ : ℝ → ℝ) (hΨ : ConvexOn ℝ (Ici 1) Ψ) (h1 : Ψ 1 = 0)
    (p q : ℝ) (hp : 1 < p) (hpq : p < q) (hpos : 0 < Ψ p) :
    (q - 1) / (p - 1) * Ψ p ≤ Ψ q ∧ Ψ p < (q - 1) / (p - 1) * Ψ p := by
  have h := secant_mono Ψ hΨ h1 p q hp hpq.le
  have hdenp : 0 < p - 1 := by linarith
  have hdenq : 0 < q - 1 := by linarith
  constructor
  · have hh := (div_le_div_iff₀ hdenp hdenq).mp h
    calc
      _ = (Ψ p * (q - 1)) / (p - 1) := by ring
      _ ≤ _ := (div_le_iff₀ hdenp).mpr hh
  · have hratio : 1 < (q - 1) / (p - 1) := (one_lt_div hdenp).mpr (by linarith)
    nlinarith

/-- Exact SI01–02 analytic implication for Ψ(p)=λ(p)/p; positivity is an explicit premise. -/
theorem strict_normalized_rates (rate : ℝ → ℝ)
    (hconv : ConvexOn ℝ (Ici 1) (fun p ↦ rate p / p)) (h1 : rate 1 = 0)
    (p q : ℝ) (hp : 1 < p) (hpq : p < q) (hpos : 0 < rate p) :
    (q - 1) / (p - 1) * (rate p / p) ≤ rate q / q ∧
      rate p / p < (q - 1) / (p - 1) * (rate p / p) :=
  strict_secant (fun p ↦ rate p / p) hconv (by simp [h1]) p q hp hpq
    (div_pos hpos (by linarith))

end PAM.ConvexMomentSecants

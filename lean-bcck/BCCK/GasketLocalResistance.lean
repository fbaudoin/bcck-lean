module
public import BCCK.GasketInfiniteEnergyLimits
public import BCCK.GasketCellLattice

/-! # Oscillation of the actual infinite gasket energy on nearby cells -/

@[expose] public section
open Filter Set Function
open scoped ENNReal Topology BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketLocalResistance
open GasketCompactSet GasketDilationSpace GasketAddresses GasketInfinitePaths
open GasketSpatialCovers GasketBarycentric GasketCellLattice

local notation "E" => GasketInfiniteEnergy.energy
local notation "F" => GasketContinuousEnergy.formEnergy

/-- A literal cell in an arbitrary expanded compact copy. -/
def liftCell (m : ℤ) (n : ℕ) (v : Words n) (x : Compact) : Space :=
  dilation m (GasketSpatialCovers.cellMap n v x)

/-- The original global energy controls the resistance oscillation of each literal cell. -/
theorem same_cell (u : Space → ℝ) (hu : Continuous u) (hf : E u < ∞)
    (m : ℤ) (n : ℕ) (v : Words n) (x y : Compact) :
    |u (liftCell m n v x) - u (liftCell m n v y)| ≤
      2 * Real.sqrt (((3/5:ℝ)^n * (5/3:ℝ)^m) * (E u).toReal) := by
  let g : C(Compact, ℝ) := GasketInfiniteEnergyLimits.pullback u hu m
  let h : C(Compact, ℝ) :=
    ⟨fun z ↦ g ⟨word (extension v) n z.val, word_mem _ _ z.property⟩,
      g.continuous.comp (((lipschitz_word (extension v) n).continuous.comp
        continuous_subtype_val).subtype_mk _)⟩
  have he : F h = GasketEnergyLimit.limitEnergy
      (GasketContinuousEnergy.planeVersion g ∘ word (extension v) n) := by
    unfold GasketContinuousEnergy.formEnergy
    apply GasketContinuousEnergy.limitEnergy_congr
    intro w j
    let z := GasketMeshWords.cellWord w (GasketCellGluing.corner j)
    have hz : z.val = GasketCellResistance.cellMap w (vertex j) :=
      GasketMeshWords.cellWord_val w (GasketCellGluing.corner j)
    rw [← hz, GasketContinuousEnergy.planeVersion_at h z]
    exact (GasketContinuousEnergy.planeVersion_at g ⟨word (extension v) n z.val,
      word_mem _ _ z.property⟩).symm
  have hj := GasketCellResistance.word_energy (List.ofFn (fun i : Fin n ↦ extension v i))
    (GasketContinuousEnergy.planeVersion g)
  rw [GasketMeshWords.ofFn_word, List.length_ofFn] at hj
  have hbound : F h ≤ ENNReal.ofReal (3/5 : ℝ)^n * (ENNReal.ofReal ((5/3:ℝ)^m) * E u) :=
    (he.le.trans hj).trans ((mul_le_mul_right (GasketInfiniteEnergyLimits.formEnergy_pullback_le
      u hu m) _ : ENNReal.ofReal (3/5 : ℝ)^n * F g ≤ _))
  have hfinite : ENNReal.ofReal (3/5 : ℝ)^n *
      (ENNReal.ofReal ((5/3:ℝ)^m) * E u) < ∞ := ENNReal.mul_lt_top
    (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)
  have hreal := ENNReal.toReal_mono hfinite.ne hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 3/5),
    ENNReal.toReal_ofReal (zpow_nonneg (by norm_num : (0:ℝ) ≤ 5/3) m), ← mul_assoc] at hreal
  have hx := (GasketContinuousEnergy.value_bound h (hbound.trans_lt hfinite) x).trans
    (Real.sqrt_le_sqrt hreal)
  have hy := (GasketContinuousEnergy.value_bound h (hbound.trans_lt hfinite) y).trans
    (Real.sqrt_le_sqrt hreal)
  change |h x-h y| ≤ _
  calc
    _ ≤ |h x-h (GasketCellGluing.corner 0)| + |h y-h (GasketCellGluing.corner 0)| := by
      simpa only [sub_sub_sub_cancel_right] using
        abs_sub (h x-h (GasketCellGluing.corner 0)) (h y-h (GasketCellGluing.corner 0))
    _ ≤ _ := by linarith

/-- Every point in the compact copy is in an actual cell at the given depth. -/
theorem compact_cover (n : ℕ) (x : Compact) :
    ∃ (v : Words n) (z : Compact), GasketSpatialCovers.cellMap n v z = inclusion x := by
  have hx : inclusion x ∈ embeddedCompact := mem_range_self x
  rw [cover n] at hx
  obtain ⟨v,z,hz⟩ := mem_iUnion.mp hx
  exact ⟨v,z,hz⟩

/-- All three finite lattice coordinates at once. -/
private theorem near_code (n : ℕ) (v w : Words n) (x y : Compact)
    (h : dist (GasketSpatialCovers.cellMap n v x) (GasketSpatialCovers.cellMap n w y) <
      (1/2:ℝ)^n/2) (j : Fin 3) :
    |(code (extension v) j n : ℤ) - (code (extension w) j n : ℤ)| ≤ 1 := by
  have hWeight := weight_diff j (GasketSpatialCovers.cellMap n v x).val
    (GasketSpatialCovers.cellMap n w y).val
  change |weight j (word (extension v) n x.val)-weight j (word (extension w) n y.val)| ≤
    2*dist (GasketSpatialCovers.cellMap n v x) (GasketSpatialCovers.cellMap n w y) at hWeight
  rw [weight_word, weight_word] at hWeight
  have hp : 0 < (2:ℝ)^n := by positivity
  have hs := hWeight.trans_lt (mul_lt_mul_of_pos_left h (by norm_num : (0:ℝ) < 2))
  rw [← sub_div, abs_div, abs_of_pos hp, div_lt_iff₀ hp] at hs
  have he : 2*((1/2:ℝ)^n/2)*(2:ℝ)^n = 1 := by
    rw [show (2:ℝ)*((1/2:ℝ)^n/2) = (1/2:ℝ)^n by ring, ← mul_pow]
    norm_num
  rw [he] at hs
  have hx₁ := nonneg x j
  have hx₂ := le_one x j
  have hy₁ := nonneg y j
  have hy₂ := le_one y j
  have hh := abs_lt.mp hs
  have hh' : |(code (extension v) j n : ℝ)-(code (extension w) j n : ℝ)| < 2 :=
    abs_lt.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hh'' : |(code (extension v) j n : ℤ) - (code (extension w) j n : ℤ)| < 2 := by
    exact_mod_cast hh'
  omega

private theorem sum_code (a : ℕ → Fin 3) (n : ℕ) :
    (∑ j : Fin 3, (code a j n : ℤ)) = (2:ℤ)^n - 1 := by
  induction n with
  | zero => simp [GasketCellLattice.code]
  | succ n ih =>
    rw [Fin.sum_univ_three] at ih ⊢
    simp only [GasketCellLattice.code, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
    have hbits : (bit 0 (a n) : ℤ)+(bit 1 (a n) : ℤ)+(bit 2 (a n) : ℤ) = 1 := by
      generalize a n = i
      fin_cases i <;> norm_num [bit]
    linarith

private theorem corner_differences (d : Fin 3 → ℤ) (h : ∀ i, |d i| ≤ 1)
    (hs : d 0 + d 1 + d 2 = 0) :
    ∃ i j : Fin 3, ∀ k : Fin 3, (if k = j then (1:ℤ) else 0) -
      (if k = i then (1:ℤ) else 0) = d k := by
  have split (a : ℤ) (ha : |a| ≤ 1) : a = -1 ∨ a = 0 ∨ a = 1 := by have := abs_le.mp ha; omega
  obtain ⟨hl,hr⟩ := abs_le.mp (h 2)
  rcases split _ (h 0) with h₀ | h₀ | h₀ <;>
    rcases split _ (h 1) with h₁ | h₁ | h₁ <;>
    first
    | solve | exfalso; omega
    | solve | refine ⟨0,0,?_⟩; intro k; fin_cases k <;> norm_num <;> omega
    | solve | refine ⟨0,1,?_⟩; intro k; fin_cases k <;> norm_num <;> omega
    | solve | refine ⟨0,2,?_⟩; intro k; fin_cases k <;> norm_num <;> omega
    | solve | refine ⟨1,0,?_⟩; intro k; fin_cases k <;> norm_num <;> omega
    | solve | refine ⟨1,2,?_⟩; intro k; fin_cases k <;> norm_num <;> omega
    | solve | refine ⟨2,0,?_⟩; intro k; fin_cases k <;> norm_num <;> omega
    | solve | refine ⟨2,1,?_⟩; intro k; fin_cases k <;> norm_num <;> omega

/-- Cells reaching this near have a literal common corner. -/
theorem shared_corner_of_near (n : ℕ) (v w : Words n) (x y : Compact)
    (h : dist (GasketSpatialCovers.cellMap n v x) (GasketSpatialCovers.cellMap n w y) <
      (1/2:ℝ)^n/2) :
    ∃ i j : Fin 3, GasketSpatialCovers.cellMap n v (GasketCellGluing.corner i) =
      GasketSpatialCovers.cellMap n w (GasketCellGluing.corner j) := by
  let d := fun k ↦ (code (extension v) k n : ℤ)-(code (extension w) k n : ℤ)
  have hv := sum_code (extension v) n
  have hw := sum_code (extension w) n
  rw [Fin.sum_univ_three] at hv hw
  have hs : d 0 + d 1 + d 2 = 0 := by dsimp only [d]; linarith
  obtain ⟨i,j,hij⟩ := corner_differences d (near_code n v w x y h) hs
  refine ⟨i,j,Subtype.ext ?_⟩
  change word (extension v) n (vertex i) = word (extension w) n (vertex j)
  rw [← weighted_sum (word (extension v) n (vertex i)), ← weighted_sum (word (extension w) n (vertex j))]
  apply Finset.sum_congr rfl
  intro k _
  rw [weight_word,weight_word,weight_vertex,weight_vertex]
  congr 2
  have hh := hij k
  dsimp only [d] at hh
  have hhR : (if k = j then (1:ℝ) else 0) - (if k = i then (1:ℝ) else 0) =
      (code (extension v) k n : ℝ) - (code (extension w) k n : ℝ) := by
    by_cases hi : k = i <;> by_cases hj : k = j <;>
      simp only [hi, hj, ite_eq_left] at hh ⊢ <;> exact_mod_cast hh
  linarith

private theorem reciprocal_scale (a : ℝ) (n : ℕ) :
    (a⁻¹)^n = a ^ (-(n:ℤ)) := by
  rw [zpow_neg, zpow_natCast, inv_pow]

/-- Uniform oscillation on the infinite carrier below an arbitrary integer cell scale. -/
theorem dyadic (u : Space → ℝ) (hu : Continuous u) (hf : E u < ∞)
    (k : ℤ) (x y : Space) (h : dist x y < (2:ℝ)^k/2) :
    |u x-u y| ≤ 4 * Real.sqrt ((5/3:ℝ)^k * (E u).toReal) := by
  obtain ⟨m,x₀,y₀,hx₀,hy₀⟩ := GasketMetricComparison.common_level x y
  let M := max m k.toNat
  have hmk : m ≤ M := le_max_left _ _
  have hkM : k ≤ (M:ℤ) := by
    have hm' : k.toNat ≤ M := le_max_right _ _
    omega
  obtain ⟨x',hx'⟩ := GasketMetricComparison.enlarge m M hmk x₀
  obtain ⟨y',hy'⟩ := GasketMetricComparison.enlarge m M hmk y₀
  have hx : dilation (M:ℤ) (inclusion x') = x := hx'.trans hx₀
  have hy : dilation (M:ℤ) (inclusion y') = y := hy'.trans hy₀
  let n : ℕ := ((M:ℤ)-k).toNat
  have hn : (n:ℤ) = (M:ℤ)-k := Int.toNat_of_nonneg (sub_nonneg.mpr hkM)
  obtain ⟨v,a,ha⟩ := compact_cover n x'
  obtain ⟨w,b,hb⟩ := compact_cover n y'
  have hx' : liftCell (M:ℤ) n v a = x := (congrArg (dilation (M:ℤ)) ha).trans hx
  have hy' : liftCell (M:ℤ) n w b = y := (congrArg (dilation (M:ℤ)) hb).trans hy
  have hscale : (2:ℝ)^(M:ℤ) * ((1/2:ℝ)^n/2) = (2:ℝ)^k/2 := by
    rw [← mul_div_assoc, show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num,
      reciprocal_scale (2:ℝ) n,
      ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
      show (M:ℤ) + -(n:ℤ) = k by omega]
  have hdist : dist x y = (2:ℝ)^(M:ℤ) *
      dist (GasketSpatialCovers.cellMap n v a) (GasketSpatialCovers.cellMap n w b) := by
    rw [← hx', ← hy']
    exact dist_dilation _ _ _
  have hnear : dist (GasketSpatialCovers.cellMap n v a) (GasketSpatialCovers.cellMap n w b) <
      (1/2:ℝ)^n/2 := by
    rw [← hscale, hdist] at h
    exact (mul_lt_mul_iff_right₀ (zpow_pos (by norm_num : (0:ℝ) < 2) _)).mp h
  obtain ⟨i,j,hij⟩ := shared_corner_of_near n v w a b hnear
  have hcorner : liftCell (M:ℤ) n v (GasketCellGluing.corner i) =
      liftCell (M:ℤ) n w (GasketCellGluing.corner j) := congrArg (dilation (M:ℤ)) hij
  have hE : (3/5:ℝ)^n * (5/3:ℝ)^(M:ℤ) = (5/3:ℝ)^k := by
    rw [show (3/5:ℝ) = (5/3:ℝ)⁻¹ by norm_num,
      reciprocal_scale (5/3:ℝ) n, ← zpow_add₀ (by norm_num : (5/3:ℝ) ≠ 0),
      show -(n:ℤ) + (M:ℤ) = k by omega]
  have hl := same_cell u hu hf (M:ℤ) n v a (GasketCellGluing.corner i)
  have hr := same_cell u hu hf (M:ℤ) n w b (GasketCellGluing.corner j)
  rw [hx', hcorner, hE] at hl
  rw [hy', hE] at hr
  let z := liftCell (M:ℤ) n w (GasketCellGluing.corner j)
  calc
    _ ≤ |u x - u z| + |u y - u z| := by
      simpa only [sub_sub_sub_cancel_right] using abs_sub (u x - u z) (u y - u z)
    _ ≤ _ := by unfold z; linarith

/-- The distance exponent in the square-root energy oscillation bound. -/
def resistanceExponent : ℝ := Real.log (5/3) / Real.log 2

theorem resistanceExponent_pos : 0 < resistanceExponent :=
  div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

theorem scale_rpow : (2:ℝ) ^ resistanceExponent = 5/3 := by
  rw [resistanceExponent, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  have hl : Real.log 2 * (Real.log (5/3) / Real.log 2) = Real.log (5/3) := by
    field_simp [(Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  rw [hl, Real.exp_log (by norm_num : (0:ℝ) < 5/3)]

/-- A uniform ball oscillation bound at every positive Euclidean scale. -/
theorem oscillation_euclidean (u : Space → ℝ) (hu : Continuous u) (hf : E u < ∞)
    (r : ℝ) (hr : 0 < r) (x y : Space) (h : dist x y ≤ r) :
    |u x-u y| ≤ 4 * Real.sqrt ((4*r)^resistanceExponent) * Real.sqrt (E u).toReal := by
  obtain ⟨n,hn⟩ := exists_mem_Ico_zpow (x := 2*r) (y := (2:ℝ)) (by positivity) (by norm_num)
  have hn₁ : (2:ℝ)^n ≤ 2*r := hn.1
  have hn₂ : 2*r < (2:ℝ)^(n+1) := hn.2
  have hnear : dist x y < (2:ℝ)^(n+1)/2 := by linarith
  have hupper : (2:ℝ)^(n+1) ≤ 4*r := by
    rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one]
    linarith
  have hscale : (5/3:ℝ)^(n+1) ≤ (4*r)^resistanceExponent := by
    rw [← scale_rpow, Real.rpow_zpow_comm (by norm_num : (0:ℝ) ≤ 2)]
    exact Real.rpow_le_rpow (by positivity) hupper resistanceExponent_pos.le
  refine (dyadic u hu hf (n+1) x y hnear).trans ?_
  rw [mul_assoc, ← Real.sqrt_mul (by positivity : 0 ≤ (4*r)^resistanceExponent)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hscale
    ENNReal.toReal_nonneg)) (by norm_num)

/-- The same uniform ball bound holds for the actual named intrinsic metric. -/
theorem oscillation_intrinsic (u : Space → ℝ) (hu : Continuous u) (hf : E u < ∞)
    (r : ℝ) (hr : 0 < r) (x y : Space) (h : GasketIntrinsicMetric.distance x y ≤ r) :
    |u x-u y| ≤ 4 * Real.sqrt ((4*r)^resistanceExponent) * Real.sqrt (E u).toReal :=
  oscillation_euclidean u hu hf r hr x y ((GasketIntrinsicMetric.euclidean_le x y).trans h)

theorem resistanceExponent_eq_dimension_difference :
    resistanceExponent = Real.log 5 / Real.log 2 - Real.log 3 / Real.log 2 := by
  rw [resistanceExponent, ← sub_div, Real.log_div (by norm_num : (5:ℝ) ≠ 0)
    (by norm_num : (3:ℝ) ≠ 0)]

/-- The explicit constant in the all-scale square-root energy estimate. -/
def resistanceConstant : ℝ := 4 * (4:ℝ)^(resistanceExponent/2)

theorem resistanceConstant_pos : 0 < resistanceConstant := by
  unfold resistanceConstant
  positivity

/-- Exact source resistance exponent in point-centered intrinsic balls. -/
theorem oscillation_intrinsic_power (u : Space → ℝ) (hu : Continuous u) (hf : E u < ∞)
    (r : ℝ) (hr : 0 < r) (x y : Space) (h : GasketIntrinsicMetric.distance x y ≤ r) :
    |u x-u y| ≤ resistanceConstant * r^(resistanceExponent/2) *
      Real.sqrt (E u).toReal := by
  have h' := oscillation_intrinsic u hu hf r hr x y h
  rw [Real.sqrt_eq_rpow ((4*r)^resistanceExponent), ← Real.rpow_mul (by positivity),
    show resistanceExponent * (1/2) = resistanceExponent/2 by ring,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hr.le, ← mul_assoc] at h'
  exact h'

/-- The same exponent yields a uniform two-point modulus in the named intrinsic metric. -/
theorem pair_intrinsic_power (u : Space → ℝ) (hu : Continuous u) (hf : E u < ∞)
    (x y : Space) :
    |u x-u y| ≤ resistanceConstant * (GasketIntrinsicMetric.distance x y)^(resistanceExponent/2) *
      Real.sqrt (E u).toReal := by
  by_cases hxy : x = y
  · subst y
    rw [sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg resistanceConstant_pos.le
      (Real.rpow_nonneg ENNReal.toReal_nonneg _)) (Real.sqrt_nonneg _)
  · have hd : 0 < GasketIntrinsicMetric.distance x y :=
      (dist_pos.mpr hxy).trans_le (GasketIntrinsicMetric.euclidean_le x y)
    exact oscillation_intrinsic_power u hu hf _ hd x y le_rfl

end BCCK.GasketLocalResistance

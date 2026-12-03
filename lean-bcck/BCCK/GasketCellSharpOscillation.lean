module
public import BCCK.GasketHarmonicBoxes
public import BCCK.GasketCellPoissonBound
public import BCCK.GasketScaledCellSubdivision

/-! # Iteration of the exact harmonic contraction with a bounded generator source -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal BCCK.GasketDilationSpace
noncomputable section

namespace BCCK.GasketCellSharpOscillation
open GasketDilationSpace GasketAddresses GasketSpatialCovers GasketEnergyHilbert
open GasketNormalizedMeasure GasketCellGluing GasketScaledCellFormLimit
open GasketHarmonicBoxes GasketScaledCellSubdivision GasketCellFormLimit
open GasketDyadicCellPartition GasketGlobalHarmonicWeight GasketCellZeroTest
open GasketZeroTestRefinement GasketDyadicArithmetic GasketDimensions

local notation "μ" => normalized
local notation "j" => GasketEnergyHilbert.inclusion
local notation "𝓔" => ClosedFormAssociation.energy GasketEnergyHilbert.inclusion

/-- The literal one-cell source estimate has the resistance contraction factor 3/5.
The forced residual is absorbed by the faster walk factor 1/5 at each division. -/
theorem bound_on_cells :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℤ) (k n : ℕ) (w : Words n)
      (u : Domain) (g : Lp ℝ 2 μ) (A B : ℝ), 0 ≤ B →
      (∀ x, |profile u x| ≤ A) → (∀ᵐ x ∂μ, |g x| ≤ B) →
      (∀ v : Domain, 𝓔 u v = -inner ℝ g (j v)) →
      ∀ x y : Compact,
        |onCell m u n w x-onCell m u n w y| ≤
          (3/5:ℝ)^k*(2*A+5*C*(5:ℝ)^(m+(k:ℤ))*B) := by
  obtain ⟨C,hC,hres⟩ := GasketCellPoissonBound.exists_bound
  refine ⟨C,hC,fun m k n w u g A B hB hA hg hw x y ↦ ?_⟩
  have hr (m' : ℤ) (n' : ℕ) (a : Words n') (z : Compact) :
      |(GasketCompactHarmonicResidual.residual (onCell m' u n' a)).val z| ≤
        C*(5:ℝ)^m'*B := by
    rw [← scale_walk]
    exact hres m' n' a u g B hg hw z
  have hbase (m' : ℤ) (n' : ℕ) (a : Words n') : width (onCell m' u n' a) ≤ 2*A := by
    have h' := width_le (onCell m' u n' a) (l := -A) (r := A) (fun i ↦
      abs_le.mp (hA (scaledCell m' n' a (corner i))))
    linarith
  have hiter (k' : ℕ) :
      ∀ (m' : ℤ) (n' : ℕ) (a : Words n'), k' ≤ n' →
        width (onCell m' u n' a)+5*C*(5:ℝ)^m'*B ≤
          (3/5:ℝ)^k'*(2*A+5*C*(5:ℝ)^(m'+(k':ℤ))*B) := by
    induction k' with
    | zero =>
      intro m' n' a _
      simp only [pow_zero,Int.ofNat_zero,add_zero,one_mul]
      exact add_le_add_left (hbase m' n' a) _
    | succ k' ih =>
      intro m' n' a hk
      cases n' with
      | zero => omega
      | succ N =>
        have hkN : k' ≤ N := by omega
        let b := Fin.init a
        let i := a (Fin.last N)
        have hsub (z : Compact) : onCell m' u (N+1) a z = onCell (m'+1) u N b (cell i z) := by
          simpa only [add_sub_cancel_right, b, i,Fin.snoc_init_self] using
            onCell_snoc (m'+1) N u b i z
        have hchild := child_width (onCell (m'+1) u N b) (onCell m' u (N+1) a)
          i (C*(5:ℝ)^(m'+1)*B) hsub (hr (m'+1) N b)
        have hpow : (5:ℝ)^(m'+1) = (5:ℝ)^m'*5 := by
          rw [zpow_add₀ (by norm_num : (5:ℝ) ≠ 0),zpow_one]
        have ht : width (onCell m' u (N+1) a)+5*C*(5:ℝ)^m'*B ≤
            (3/5:ℝ)*(width (onCell (m'+1) u N b)+5*C*(5:ℝ)^(m'+1)*B) := by
          rw [hpow] at hchild ⊢
          linarith
        have hreach := mul_le_mul_of_nonneg_left (ih (m'+1) N b hkN)
          (by norm_num : (0:ℝ) ≤ 3/5)
        apply ht.trans
        rw [pow_succ']
        have he : m'+1+(k':ℤ) = m'+((k'+1:ℕ):ℤ) := by omega
        rwa [he,← mul_assoc] at hreach
  let N := n+k
  let dummy : ZeroCorner := ⟨0,fun _ ↦ rfl⟩
  obtain ⟨a,ha,_⟩ := exists_refine n N (by dsimp [N]; omega) w dummy
  have hcell : onCell m u n w = onCell m u N a := by
    ext z
    simp only [onCell_apply]
    change profile u (dilation m (unitCell n w z)) = profile u (dilation m (unitCell N a z))
    rw [ha]
  rw [hcell]
  have hosc := actual_oscillation (onCell m u N a) (C*(5:ℝ)^m*B) (hr m N a) x y
  apply hosc.trans (le_trans _ (hiter k m N a (by dsimp [N]; omega)))
  have hnon : 0 ≤ C*(5:ℝ)^m*B := by positivity
  linarith

end BCCK.GasketCellSharpOscillation

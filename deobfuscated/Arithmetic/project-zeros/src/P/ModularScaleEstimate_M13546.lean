module

public import P.NegMulErrorBound_M48366
public import P.SquareCornerBounds_M08298
public import P.AnalyticMatrixBoundsMono_M00916
public import P.ResidueModulusGrowthBound_M78812

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem modular_scale_estimate {qs Qs : σ → ℕ} [∀ α, NeZero (qs α)] [∀ α, NeZero (Qs α)]
    {as : σ → ℕ → ℝ → ℝ≥0} (hQ : ∀ α, (qs α : ℝ) * sc.T ^ 10 ≤ Qs α) (h_loc_21966 : ∀ α, Real.log (Qs α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : modular_divisibility_data_condition_1 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (_J : ∀ α, w.InvariantPairApproximation sc (Qs α) (as α)) {ζ : ∀ α, ResidueCellEstimate w sc (qs α) (as α)} (hζ : ∀ α, ResidueMomentBounds (ζ α))
    {S : ℝ} (hS : ∑ α, Real.log (Qs α) ≤ S) :
    dist_le_of_observable_family_close (Inv_100.wei_100 fun α => (ζ α).toInv_100) S 2 (2 * neg_mul_error_bound sc 1 * √(Fintype.card σ)) := by
  have hR := residue_modulus_growth_bound (w := w) (sc := sc) hQ h_loc_21966 hT hσ _J hζ
  have hM : dist_le_of_observable_family_close (exists_algebraically_closed_lift 1 qs (Inv_100.wei_100 fun α => (_J α).toEquivariantApproximation.toInv_100)) S 2 0 := by
    have h := analytic_bounds_of_lift (q' := qs) (1 : ℝ≥0) (Inv_100.wei_100 fun α => (_J α).toEquivariantApproximation.toInv_100) (S := S)
      (by
        rw [Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Qs α))]
        exact hS)
    have h2 : (2 : ℝ) * ((1 : ℝ≥0) : ℝ) = 2 := by norm_num
    rwa [h2] at h
  intro X X' hX hX' τ h_le_4907 hτ1 hpr
  have h1 := hR X hX
  have h2 := hR X' hX'
  have h3 := hM X X' hX hX' τ h_le_4907 hτ1 hpr
  have t := dist_triangle4 ((Inv_100.wei_100 fun α => (ζ α).toInv_100).Y X)
    ((exists_algebraically_closed_lift 1 qs (Inv_100.wei_100 fun α => (_J α).toEquivariantApproximation.toInv_100)).Y X)
    ((exists_algebraically_closed_lift 1 qs (Inv_100.wei_100 fun α => (_J α).toEquivariantApproximation.toInv_100)).Y X')
    ((Inv_100.wei_100 fun α => (ζ α).toInv_100).Y X')
  rw [dist_comm] at h1
  linarith

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

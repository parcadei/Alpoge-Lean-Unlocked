import P.WeightedIrreducibilityBounds_M79516
import P.ValueDirectSumGeLogCard_M72776
import P.ExistsMonicDivisionDegreeBound_M62684
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison
open finite_scale_index.RankedValueSpace ValuedAbsoluteValue

theorem witt_period_evaluation (exists_bounded_degree_coefficients : automorphic_norm_condition_1) : analytic_polynomial_family_condition := fun p e m => by
  obtain ⟨-, -, pd, -, -, -, derivation_residue_set, -⟩ := exists_bounded_degree_coefficients.2 p e
  have hp : e.v.ν (p : e.w.V) = (p : ℝ)⁻¹ := e.v.hp.2
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 e.v.hp.1.one_lt
  have h0 := (inv_pos.2 (one_pos.trans p1)).trans_eq hp.symm
  have h1 := hp.trans_lt (inv_lt_one_of_one_lt₀ p1)
  refine ⟨height_aeval_le e.valuation_le_pow_of_mem_pow pd.2 h0 h1 (fun _ _ _ _ _ _ _ c => analytic_slice_decomposition.exists_power_series_eval_hom c) fun _ _ _ _ _ c _ _ => analytic_slice_decomposition.lift_unique_1 c,
    exists_partial_specialization_lift e.valuation_le_pow_of_mem_pow pd.2 h0 h1 (fun _ _ _ _ _ _ _ c => analytic_slice_decomposition.exists_power_series_eval_hom c) (fun _ _ _ _ _ c _ _ => analytic_slice_decomposition.lift_unique_1 c) e.ι derivation_residue_set,
    fun G ev eval_sum_eq_zero_map A ρ B constantZero_1 r1 r2 d h => power_series_evaluation e.valuation_le_pow_of_mem_pow pd.2 h0 h1 (fun _ _ _ _ _ _ _ c => analytic_slice_decomposition.exists_power_series_eval_hom c) (fun _ _ _ _ _ c _ _ => analytic_slice_decomposition.lift_unique_1 c)
      e.v.nonarchimedean_sum_le_one_mul (fun _ c => analytic_slice_decomposition.adic_complete_mv_power_series c) G ev eval_sum_eq_zero_map A ρ B constantZero_1 (by rwa [hp]) r2 d ?_⟩
  rwa [hp, Real.inv_rpow p.cast_nonneg, ← Real.rpow_neg p.cast_nonneg]
end finite_scale_index.PadicLieComparison

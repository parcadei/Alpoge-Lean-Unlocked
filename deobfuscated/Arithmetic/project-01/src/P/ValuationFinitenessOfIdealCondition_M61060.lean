import P.EtaleSolutionProductRatio_M43977
import P.LinearFactorPowDvdOfWeightGap_M62919

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.FiniteFieldExtension
open Set
theorem valuation_finiteness_of_ideal_condition (exists_unique_power_series_lift : UniformBounds_1.intermediate_field_ideal_condition_2) : UniformBounds_1.box_specialization_span_condition := by
  intro k F K _ _ _ _ _ _ _ _ _ _ _ coordinate_bound_of_growth complex_function_space _ U N ⟨σ, ist_101, ite_101, z, D, τ, ω, γ₀, ty, hω, f, hf, a0, exi_136⟩ β κ _ _ _ _ s y residue_approximation_of_discrete_norm tb
  obtain ⟨Ω, L, S, h_arg_9176, iL, coefficient_ring_hom_1, h_arg_1744, h_arg_8845, h_arg_4413, h_arg_7967, h_arg_392, tez_100, twm_100, h_arg_2674, h_arg_8229, h_arg_11084, analytic_tensor_entry, invariant_period_coefficient, O, φ, t, ξ, coordinate_values, j, h1, h2, h3, h4, h5, abv_100, h7, h_loc_9582, h_loc_102, hlo_156, h_loc_5274, h12, h13, h_le_3817, h_lt_190, h_lt_382, h_loc_7572⟩ :=
    finite_generation_change_base (fg_top_of_tower coordinate_bound_of_growth ty.fg) complex_function_space ty.tb residue_approximation_of_discrete_norm tb τ ty.const ((exists_unique_power_series_lift.1 k F ty.fg σ z D ty.toOrthogonalTripotentDecomposition).2 τ ty) ω fun i => (hω i).1
  refine ⟨Ω, L, S, σ, h_arg_9176, iL, coefficient_ring_hom_1, ist_101, ite_101, h_arg_1744, h_arg_8845, h_arg_4413, h_arg_7967, h_arg_392, tez_100, twm_100, h_arg_2674, h_arg_8229, h_arg_11084, analytic_tensor_entry, invariant_period_coefficient, O, φ, t, z, ξ, coordinate_values, j, MvPowerSeries.coeff γ₀ f,
    h1, ty.tb, h2, h3, h4, ⟨h5, h7.2.1, abv_100⟩, h7, h_loc_9582, h_loc_102, hlo_156, h_loc_5274, h12, h13, h_le_3817, h_lt_190, h_lt_382, a0, fun γ l => ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, γ₀ = Finsupp.equivFunOnFinite.symm γ + δ := exists_add_of_le fun i => (l i).trans_eq (hω i).2.symm
  obtain ⟨_, ⟨n, u, c, hU, rfl⟩, m⟩ := exists_prime_le_of_derivative_det_not_mem ω (MvPowerSeries.coeff γ₀ f) (FilteredRationalSection τ U) (by
    rintro _ ⟨n, u, c, hU, rfl⟩ i
    refine ⟨_, ⟨n, u, fun l => D i (c l), hU, rfl⟩, fun α => ?_⟩
    simp only [valuation_bound_of_derivation_stability, map_sum, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_map, ty.aev_100, map_mul, map_add, map_natCast, map_one, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _) δ (Finsupp.equivFunOnFinite.symm γ) ⟨f, hf, by
      rw [← hδ]
      exact ⟨⟨1, one_ne_zero, by rw [Nat.cast_one, one_mul]⟩, exi_136⟩⟩
  exact h_loc_7572 U _ _ n u c hU m
end UniformBounds_1.FiniteFieldExtension

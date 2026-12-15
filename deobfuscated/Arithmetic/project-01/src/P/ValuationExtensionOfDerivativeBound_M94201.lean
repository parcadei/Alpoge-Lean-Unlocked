import P.PrimeWeightBoundHolds_M75789
import P.FgAdjoinAndIsTranscendenceBasis_M46533
import P.SymmetricVanishingCriterion_M39413
import P.ExistsRingMapsWithNilpotentImages_M58304
import P.FiltrationSplitIff_M01579
import P.TrdegOfIndependentCoordinatePolynomial_M92900
import P.FgAdjoinAndIsTranscendenceBasis_M63070

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4.C
open SiegelGeometry SiegelGeometry.holds_for_admissible_forms SiegelGeometry.Count_1 SiegelGeometry.Count_1.is_dependent_over_set Matrix MvPolynomial Filter Topology
variable {g : ℕ}

theorem valuation_extension_of_derivative_bound (h_loc_1412 : mv_polynomial_condition_4) (bounded_weighted_family_estimate : AnalyticFieldExtensions_2.tripotent_extension_condition) (analytic_independence_3 : analytic_independence_condition_2) (tensor_valuation_bound : continuous_derivative_bound_3) : intermediate_field_valuation_extension_property := by
  classical
  rintro g M b - hb ⟨I, _, _, L, K, τ, s, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds, valuation_extension_of_approximation, polynomial_reduction_of_finite_count, polynomial_criterion_of_valuation_bounds⟩ δ e V he ⟨𝒢, extend_with_witnesses, rfl⟩ T S v hT hS hc
  have al := LinearApproximation.A.number_field_valuation_condition_holds_10
  obtain ⟨F, f1, f2⟩ := exists_finite_zero_set_basis 𝒢
  obtain ⟨c, shifted_commutator_sandwich_eq_zero, mul_106⟩ := completion_limit_of_lie_relations (g := g)
  obtain ⟨X, x1, deformed_anticommutator, cubic_parameter_bound, delta_le_initial_mul_pow_two, differential_criterion_of_chordal_bounds⟩ := exists_exponential_counting_parameters al δ e (multilinear_map_list_sum _ _ ▸ hb)
  have auxiliary_polynomial_substitution_1 : ∀ t, sym (scalar_tower_polynomial_comparison (τ t)) = τ t := fun t => sym_of_symmetric (curve_point_bound_of_auxiliary_bounds t).1.1
  have hs : ∀ t, scalar_tower_polynomial_comparison (τ t) ∈ weight_submonoid g := fun t => show sym _ ∈ exi_130 g from (auxiliary_polynomial_substitution_1 t).symm ▸ (curve_point_bound_of_auxiliary_bounds t).1
  have cd : Fintype.card (genus_index g) = 16 * g ^ 4 := by simp; ring
  choose k ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq using fun n : F => (extend_with_witnesses n.1 (f1 n.2)).1
  choose! tt ht using fun p hp => valuation_extension_of_approximation p (hS p hp).2.1
  obtain ⟨_, a1, _, a2, a3⟩ := count_1 (φ := fun (n : F) z => eval (number_field_evaluation_estimate M (sym z)) n.1) (cf := fun l a z => eval z (c l a))
    prime_weight_bound_holds al bounded_weighted_family_estimate K (y := fun t => scalar_tower_polynomial_comparison (τ t)) (continuous_pi fun p => curve_point_vanishing_of_fiber_hypotheses.matrix_elem _ _)
    (fun t t' h => integer_ring_criterion_of_saturation ((auxiliary_polynomial_substitution_1 t).symm.trans ((congrArg sym h).trans (auxiliary_polynomial_substitution_1 t'))))
    (fun n t => (AnalyticOnNhd.eval_mvPolynomial n.1 _ trivial).comp (analyticAt_pi_iff.2 fun i =>
      (analytic_independence_3 g fun j => ((i j : ℕ) : ℚ) / M).1.1 _ (hs t))) (fun l a t => AnalyticOnNhd.eval_mvPolynomial _ _ trivial)
    (u := ∑ n : F, fun t => ‖eval (fun i => s t * number_field_evaluation_estimate M (τ t) i) n.1‖ ^ 2) (sum_mem fun n _ => (al.1 I L 0 _).1 X deformed_anticommutator
      ((h_loc_1412 I L _ 0 _ 0).2.2.1 ((h_loc_1412 I L b δ 0 0).2.2.2.1 _ _ n.1 polynomial_criterion_of_valuation_bounds ((scaled_product_le_scaled_sq n).totalDegree_le.trans (ad_mul_vec_eq_inclusion_mul_ad_mul_projection n)))).2.2.2.1)
    (fun t => by rw [Finset.sum_apply]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) (fun t => by
      rw [Finset.sum_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
      refine forall_congr' fun n => ?_
      rw [homogeneous_ideal_vanishes_smul (scaled_product_le_scaled_sq n), auxiliary_polynomial_substitution_1]
      simp [(curve_point_bound_of_auxiliary_bounds t).2])
    (fun l a => (h_loc_1412 I L b 4 0 0).2.2.2.1 _ (fun (p : right_index_finset g) t => τ t p.1.1 p.1.2) (c l a) (fun p => polynomial_reduction_of_finite_count _ _) (shifted_commutator_sandwich_eq_zero l a)) cubic_parameter_bound
    (c2 _ .inr X (by omega) (by rw [Fintype.card_sum, cd]; omega)) hT (S.image tt) (fun t a => v (τ t) a.1 a.2)
    (Finset.forall_mem_image.2 fun p hp => by
      rw [mul_106, auxiliary_polynomial_substitution_1, ht p hp]
      exact ⟨fun n => (hS p hp).1.2 _ (f1 n.2), (twisted_action_period_identity _ _).1 (hS p hp).2.2.1, fun a => (hS p hp).2.2.2 _ _⟩) (by
      rw [Finset.card_image_of_injOn fun p hp q hq h => (ht p hp).symm.trans ((congrArg τ h).trans (ht q hq)), cd, differential_criterion_of_chordal_bounds,
        ← multilinear_map_list_sum]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT (one_div_le_one_div_of_le
        (Nat.cast_pos.2 he) (Nat.cast_le.2 delta_le_initial_mul_pow_two))) (Nat.cast_nonneg _)).trans_lt hc)
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 a1
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 a2
  have := symmetric_vanishing_criterion (Q := fun d σ => (∀ P ∈ 𝒢, eval (number_field_evaluation_estimate M σ) P = 0) ∧ preserves_product_and_polynomial (congruent_twisted_action_condition d) (period_block_projection σ))
    (fun d z h => ⟨f2 _ h.1, (mul_106 d z).1 h.2⟩) ((tensor_valuation_bound g).1.mem_nhds (hs _)) a3
  rw [auxiliary_polynomial_substitution_1, ht p hp, ht q hq] at this
  exact ⟨p, hp, q, hq, exists_integral_power_series_model _ _ _ this⟩

end PolynomialMatrix_4.C

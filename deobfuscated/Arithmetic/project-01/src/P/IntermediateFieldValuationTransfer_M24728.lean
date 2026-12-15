import P.ExistsFiniteFiberOffExceptionalSet_M69158

open MvPolynomial w_arith w_arith.V.SchemeSetting_1 w_arith.Hyperbolic_1

namespace SmoothHypersurfaces_1

theorem intermediate_field_valuation_transfer : dyadic_derivation_condition.point_transfer_valuation_condition → EquivariantDomainMap → projective_height_bound_of_valuation_tests → valuation_approximation_condition_3 := by
  intro group_action_of_lie_data weierstrass_invariants_and_torsion_mem permuted_coordinate_valuation_gap K ι _ _ _ s p m x ψ τ f adjoin_image_eq_top_of_base_change psi_cast_add ind pair_eq_code_of_equality fr
  rcases p.eq_zero_or_pos with rfl | p0
  · exact ⟨1, fun a => a.elim0, by simp, fun a => a.elim0, fun _ _ _ _ _ => Set.subsingleton_of_subsingleton.finite⟩
  obtain ⟨Y, Δ, j, π, h_loc_21154, hπ, wei_121, alt, one_le_valuation_div_pow, -⟩ := permuted_coordinate_valuation_gap K ι s x ψ adjoin_image_eq_top_of_base_change psi_cast_add
  obtain ⟨e, q, c, c0, hq⟩ := sum_finite_place_le_height.filtered_piece_le_homogeneous_image Y.x_zero Y.integral_comparison_eq fun i => f * tendsto_of_flat_valuation_transfer τ i
  obtain ⟨G, g, -, symmetric_shear_conjugation, h⟩ := group_action_of_lie_data ℚ K Y Δ p m e τ _ q c ⟨∅, eq_top_iff.2 fun a _ => IntermediateField.algebraMap_mem _ a⟩ (sum_finite_place_le_height.exi_113 weierstrass_invariants_and_torsion_mem wei_121 alt p0 ind pair_eq_code_of_equality fr) c0 hq
  obtain ⟨u, w, u0, hw, t⟩ := sum_finite_place_le_height.pull h_loc_21154 hπ c0 pair_eq_code_of_equality (fun i => (hq i).2) symmetric_shear_conjugation
  refine ⟨u, w, u0, hw, fun F _ _ T fg => (h F T fg).subset ?_⟩
  rintro v ⟨y, on, n, good, wed_100⟩
  obtain ⟨t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, valuation_of_lie_reduction_1⟩ := t F y _ rfl on n
  exact ⟨_, ⟨t1, fun P _ _ => t2 P⟩, matrix_submodule_bound_combined, one_le_valuation_div_pow F T y on good, fun i => by rw [wed_100, valuation_of_lie_reduction_1, div_mul_cancel₀ _ integral_base_of_positive_level]⟩

end SmoothHypersurfaces_1

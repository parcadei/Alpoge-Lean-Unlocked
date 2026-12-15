import P.PeriodUniformization_M86938
import P.IterateGrowthBounds_M05918
import P.IntegralLieMatrixRealization_M04758
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis
open Matrix AlgebraicSpectra

theorem exists_bounded_polynomial_constant (auxiliary_polynomial_substitution_1 : polynomial_differentiation_condition_1.substitution_intermediate_valuation_condition) : intermediate_field_polynomial_condition_85 := fun m => by
  choose c hc using irreducible_minpoly_of_pair_compatibility auxiliary_polynomial_substitution_1 m
  refine ⟨(Finset.range (m + 1)).sup c, fun ψ a X u h1 h2 h3 h4 h5 abv_100 h7 h_loc_9582 h_loc_102 ⟨Q₀, q0, bracket_quadratic_form_le⟩ => ?_⟩
  obtain ⟨g, exists_congruent_lift_of_small_coordinates, U, Z, z, k⟩ := hc (coefficient_bound_of_algebraic_independence a) _ (Finset.le_sup (Finset.mem_range_succ_iff.2 ((Polynomial.natDegree_le_of_dvd (minpoly_dvd_charpoly a)
    a.charpoly_monic.ne_zero).trans_eq ((charpoly_natDegree_eq_dim a).trans (Fintype.card_fin m))))) ψ a X u rfl h1 h2
    ((eq_neg_of_add_eq_zero_left h3).trans (mul_neg _ _).symm) h4 h5 abv_100 h7 h_loc_9582 h_loc_102 ⟨Q₀, pos_def_iff_bounded_comparison.1 q0, bracket_quadratic_form_le.trans (mul_neg _ _).symm⟩
  have : ∀ i, ∃ τ ∈ SiegelGeometry.exi_130 g, SiegelGeometry.complex_of_rooted_direction_system τ = U i := fun i => by
    obtain ⟨x, y, a, b, e⟩ := exists_polynomial_relation_of_periodic (z i).1.1 (z i).1.2
    exact ⟨of fun i j => ⟨x i j, y i j⟩, ⟨Matrix.ext fun i j => Complex.ext (congrFun₂ a i j) (congrFun₂ (pos_def_iff_bounded_comparison.1 b).1 i j), b⟩, e.symm⟩
  choose τ t1 t2 using this
  refine ⟨g, exists_congruent_lift_of_small_coordinates, τ, Z, fun i => ⟨t1 i, (t2 i).symm ▸ (z i).2.1, (z i).2.2⟩, fun Q j e B p1 p2 projection_eq_of_bracket_eq_zero transpose_mul_form_eq_form_mul closed_pair_orbit_bound mul_vec_mem meromorphic_data => ?_⟩
  obtain ⟨φ, φ', a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := k Q j e B (pos_def_iff_bounded_comparison.1 p1) p2 ((eq_neg_of_add_eq_zero_left projection_eq_of_bracket_eq_zero).trans (mul_neg _ _).symm)
    (fun i => have ⟨a, b, c, d, f, g, h⟩ := transpose_mul_form_eq_form_mul i; ⟨a, b, c, d, f, g, h⟩) closed_pair_orbit_bound mul_vec_mem meromorphic_data
  exact ⟨φ, φ', a1, a2, a3, by rw [t2, t2]; exact le_one_sub_inv_mul, by exact_mod_cast iterate_two_pow_le_ack⟩
end finite_scale_index.is_adjoint_weight_basis

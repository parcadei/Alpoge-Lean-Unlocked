import P.FermionicVacuumRelations_M45729
import P.ExistsBoundedLocalIdealExpansion_M92101

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.Z.PolynomialMatrixSpaces
open MvPolynomial PolynomialMethods.AckermannBounds_1
open finite_scale_index.Z (upper_half_plane_quadruple)
open scoped Classical

theorem absolute_value_of_valuation_closure (integer_constraint_entry : relation_ideal_span_zero_free_polydisc) (rel_index_eq_map_mul_ker : K.minimal_prime_count_and_generator_bounds) (he : K.polynomial_matrix_kernel_and_preimage_bounds) (finite_closure_of_mul_sub_mul : K.number_field_valuation_condition_21) : compatible_ring_lift_degree_bounds := fun s κ _ η I R b n pr a₁ a₂ S Q d₁ d₂ ⟨m, h⟩ => by
  obtain ⟨c₁, rfl⟩ := exists_polynomial_coordinates_of_degree_le d₁
  obtain ⟨c₂, rfl⟩ := exists_polynomial_coordinates_of_degree_le d₂
  have y := integer_constraint_entry s κ η I R b n pr
  have definable_vector_combination : ∀ k, ContainsSpecialLinear_1 (A k R) := fun k => le_trans b (le_expanded_bound_of_level_le k R)
  have l : 2 ≤ A 11 R := le_trans (by omega) (show 65536 ≤ _ from definable_vector_combination 11)
  have l1 := one_le_two.trans l
  have r := le_expanded_bound_of_level_le 11 R
  let α := ((κ → Fin (R + 1)) → ℂ) × ((κ → Fin (R + 1)) → ℂ)
  have scale_cutoff_1 : Fintype.card S ≤ R := (Fintype.card_subtype_le _).trans n
  have e0 : smooth_transition_chain_rule ℂ α = (R + 1) ^ Fintype.card κ + (R + 1) ^ Fintype.card κ := (Fintype.card_congr
    (.refl ((κ → Fin (R + 1)) × Unit ⊕ (κ → Fin (R + 1)) × Unit))).trans (by simp)
  have e1 : smooth_transition_chain_rule ℂ (Option S → ℂ) = Fintype.card S + 1 := (Fintype.card_congr (.refl (Option S × Unit))).trans (by simp)
  have e2 : smooth_transition_chain_rule ℂ (κ → ℂ) = Fintype.card κ := Fintype.card_congr (Equiv.prodPUnit κ)
  have spe_100 : smooth_transition_chain_rule ℂ (α × (Option S → ℂ)) = smooth_transition_chain_rule ℂ α + smooth_transition_chain_rule ℂ (Option S → ℂ) := Fintype.card_sum
  have finite_prime_condition_of_max_valuation_diff : smooth_transition_chain_rule ℂ ((α × (Option S → ℂ)) × (κ → ℂ)) = smooth_transition_chain_rule ℂ (α × (Option S → ℂ)) + smooth_transition_chain_rule ℂ (κ → ℂ) := Fintype.card_sum
  have n0 : smooth_transition_chain_rule ℂ ((α × (Option S → ℂ)) × (κ → ℂ)) ≤ A 11 R := by
    have := pow_le_span_bounded_monomials (a := R + 1) (b := Fintype.card κ) (x := R) (by omega) (by omega)
    have := translated_subobject_le R
    have := reduced_gram_coordinate_bound (exists_uniform_valuation_bound_of_is_algebraic R)
    rw [finite_prime_condition_of_max_valuation_diff, spe_100, e2, e1, e0]
    exact le_trans (show _ ≤ exists_uniform_valuation_bound_of_is_algebraic (exists_uniform_valuation_bound_of_is_algebraic R) by nlinarith) ((special_linear_small_rank (k := 2) b).trans (valuation_bound_mono_3 (by omega) R))
  have co := indexed_substitution_condition.co (α := (α × (Option S → ℂ)) × (κ → ℂ)) l1
  have v : ∀ j, indexed_substitution_condition (A 11 R) fun p : (α × (Option S → ℂ)) × (κ → ℂ) => p.2 j := fun j => (co (Sum.inr (j, ())) :)
  have x : ∀ j, indexed_substitution_condition (A 11 R) fun p : (α × (Option S → ℂ)) × (κ → ℂ) => p.1.2 j := fun j => (co (Sum.inl (Sum.inr (j, ()))) :)
  have p1 := indexed_substitution_condition.cont_diff_and_polynomial_of_linear_generators n0 l (n.trans r) v r (c := fun p => p.1.1.1) fun j => (co (Sum.inl (Sum.inl (Sum.inl (j, ())))) :)
  have p2 := indexed_substitution_condition.cont_diff_and_polynomial_of_linear_generators n0 l (n.trans r) v r (c := fun p => p.1.1.2) fun j => (co (Sum.inl (Sum.inl (Sum.inr (j, ())))) :)
  have projection_eq_of_bracket_eq_zero := indexed_substitution_condition.mul (n0.trans (le_iterate_bounded_step 28 _)) (l.trans (le_iterate_bounded_step 28 _)) ((x none).mono (le_iterate_bounded_step 28 _)) p1
  have u : ∀ k ≤ 99, exists_uniform_valuation_bound_of_is_algebraic^[k] (A 11 R) ≤ A 12 R := fun k h => (special_linear_small_rank (definable_vector_combination 11)).trans_eq (iterate_bound_add 1 11 R)
  have r1 : A 11 R ≤ A 12 R := valuation_bound_mono_3 (by omega) R
  have z := indexed_substitution_condition.exists_bounded_local_ideal_expansion (α := (α × (Option S → ℂ)) × (κ → ℂ)) (l1.trans r1)
  have polynomial_bound_by_sixth_power := (Nat.le_add_right _ _).trans (finite_prime_condition_of_max_valuation_diff.ge.trans n0)
  have yz := Set.ext_iff.1 ((congrArg (zeroLocus ℂ) y).trans (zeroLocus_span _))
  have D := bounded_automorphy_exists finite_closure_of_mul_sub_mul (definable_vector_combination 12) (polynomial_bound_by_sixth_power.trans r1) (e2.trans_le (n.trans (r.trans r1)))
    (S := fun p : (α × (Option S → ℂ)) × (κ → ℂ) => p.2 ∈ upper_half_plane_quadruple η ∧ eval p.2 (cont_diff_and_polynomial_of_linear_generators R p.1.1.2) ≠ 0 ∧
      p.1.2 none * eval p.2 (cont_diff_and_polynomial_of_linear_generators R p.1.1.1) = eval p.2 (cont_diff_and_polynomial_of_linear_generators R p.1.1.2) ∧ ∀ j : S, p.1.2 (some j) = p.2 j) fun _ p _ p' q k =>
    ⟨(yz _).2 fun f t => (((indexed_substitution_condition.ev n0 l (n.trans r) v t.2).mono (u 28 (by omega))).eq z q).1 ((yz _).1 k.1 f t),
    ((p2.mono (u 28 (by omega))).eq z q).not.1 k.2.1,
    ((projection_eq_of_bracket_eq_zero.mono ((Function.iterate_add_apply exists_uniform_valuation_bound_of_is_algebraic 8 28 _).ge.trans (u _ (by omega)))).eq (p2.mono (u 28 (by omega))) q).1 k.2.2.1,
    fun j => (((x (some j)).mono r1).eq ((v j).mono r1) q).1 (k.2.2.2 j)⟩
  rw [iterate_bound_add] at D
  have r2 : A 11 R ≤ A (1 + 12) R := valuation_bound_mono_3 (by omega) R
  have power_growth_estimate_of_le_pow : Fintype.card (Option S) ≤ A (1 + 12) R := Fintype.card_option.trans_le (e1.ge.trans ((Nat.le_add_left _ _).trans (spe_100.ge.trans (polynomial_bound_by_sixth_power.trans r2))))
  have G := ((rel_index_eq_map_mul_ker α (Option S) _ _ (c₁, c₂) (definable_vector_combination _) ((Nat.le_add_right _ _).trans (spe_100.ge.trans (polynomial_bound_by_sixth_power.trans r2))) power_growth_estimate_of_le_pow D).2 _ (Set.mem_insert _ _)).1
  rw [iterate_bound_add] at G
  obtain ⟨B, hB⟩ := exists_inverse_mod_vanishing_ideal m (T := {x | ∃ y, y ∈ upper_half_plane_quadruple η ∧ eval y (cont_diff_and_polynomial_of_linear_generators R c₂) ≠ 0 ∧ x none * eval y (cont_diff_and_polynomial_of_linear_generators R c₁) = eval y (cont_diff_and_polynomial_of_linear_generators R c₂) ∧
    ∀ j : S, x (some j) = y j}) fun x ⟨y, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ =>
      ⟨eval y (cont_diff_and_polynomial_of_linear_generators R c₁) / eval y (cont_diff_and_polynomial_of_linear_generators R c₂), by rw [← mul_div_assoc, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, div_self mul_106], by rw [funext scaled_product_le_scaled_sq]; exact h y shifted_commutator_sandwich_eq_zero mul_106⟩
  obtain ⟨B, vector_submodule_of_matrix, differential_field_condition_11⟩ := exists_adjoin_coeffs_of_valuation_cover (power_growth_estimate_of_le_pow.trans (valuation_bound_mono_3 (by omega) R)) he (definable_vector_combination _) G none hB
  rw [iterate_bound_add] at vector_submodule_of_matrix
  obtain ⟨Q', bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data⟩ := exists_monic_of_bounded_degree vector_submodule_of_matrix differential_field_condition_11
  refine ⟨Q', ⟨bracket_quadratic_form_le, fun y shifted_commutator_sandwich_eq_zero mul_106 => definable_exists_finite_coefficient_data _ _ fun ad_mul_vec_eq_inclusion_mul_ad_mul_projection => ⟨y, shifted_commutator_sandwich_eq_zero, mul_106, ?_, fun _ => rfl⟩⟩, definable_formula_exists_arrays.trans ?_,
    fun i => (eva_104 i).trans (valuation_bound_mono_3 (by omega) R)⟩
  · exact (congrArg (· * _) (inv_div _ _)).trans (div_mul_cancel₀ _ (div_ne_zero_iff.1 ad_mul_vec_eq_inclusion_mul_ad_mul_projection).1)
  · exact ((Nat.le_mul_self _).trans ((reduced_gram_coordinate_bound _).trans (special_linear_small_rank (k := 1) (definable_vector_combination _)))).trans ((iterate_bound_add 1 _ R).trans_le (valuation_bound_mono_3 (by omega) R))

end PolynomialMethods.Z.PolynomialMatrixSpaces

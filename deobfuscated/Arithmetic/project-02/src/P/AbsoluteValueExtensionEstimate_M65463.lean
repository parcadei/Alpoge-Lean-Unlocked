module
public import P.MaxEntryValuationLtInverseBound_M11831
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
namespace finite_place_bound_2
open MvPolynomial w_arith.V.EffectiveForm_1

theorem absolute_value_extension_estimate {G G' : ℕ → ℕ} (h : theta_locus_at 1 G G') (g : ℕ) :
    g ≤ G g ∧ G (G g) ≤ polynomial_index_count G g ∧ 1 ≤ polynomial_index_count G g ∧ g ≤ max_101 G g * g + polynomial_index_count G g ∧
      G (G g) ≤ max_101 G g * g + polynomial_index_count G g ∧ max_101 G g * g + polynomial_index_count G g ≤ polynomial_complexity_bound_of_functions G g ∧
      polynomial_complexity_bound_of_functions G g ≤ genus_bound_of_growth G g ∧ max_101 G g ≤ degree_bound_of_growth G g ∧ 2 * genus_bound_of_growth G g ≤ degree_bound_of_growth G g ∧
      G (G g) ≤ degree_bound_of_growth G g ∧ coset_polynomial_size G g ≤ G' g ∧ 2 * degree_bound_of_growth G g ≤ G' g ∧
      (max_101 G g + 1) ^ g * (2 * degree_bound_of_growth G g + 1) ^ g + 1 ≤ G' g := by
  have hG := h.1
  have hL : Lift G G' := theta_locus_at.lift (i := 0) h
  have k : 1000 ≤ G^[2] g := hG.thousand_le_majorant g
  have c : ∀ {n i : ℕ}, n ≤ 1000 → 2 ≤ i → n ≤ G^[i] g := fun hn hi =>
    (hn.trans k).trans (hG.iterate_le_size_add_mul hi le_rfl)
  have l1 : g < G g := hG.weight_lt_of_boundary_bound g
  have exists_square_decomposition_of_quartic : G g < G (G g) := hG.weight_lt_of_boundary_bound _
  have exi_119 : G (G g) < polynomial_index_count G g := hG.weight_lt_of_boundary_bound _
  have exists_affine_fourth_power_repr : max_101 G g * g + polynomial_index_count G g < polynomial_complexity_bound_of_functions G g := hG.weight_lt_of_boundary_bound _
  have count_le_succ_height_mul_pi : polynomial_complexity_bound_of_functions G g < genus_bound_of_growth G g := hG.weight_lt_of_boundary_bound _
  have height_succ_le_pow_two : 2 * genus_bound_of_growth G g + 1 ≤ (2 * genus_bound_of_growth G g + 1) ^ (genus_bound_of_growth G g + 1) :=
    Nat.le_self_pow (by omega) _
  have base_le_threshold : (2 * genus_bound_of_growth G g + 1) ^ (genus_bound_of_growth G g + 1) < degree_bound_of_growth G g := by
    unfold degree_bound_of_growth growth_index_bound
    exact lt_of_le_of_lt (Nat.le_add_left _ _) (hG.weight_lt_of_boundary_bound _)
  have h_loc_10482 : max_101 G g ≤ max_101 G g * g + polynomial_index_count G g := by
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp only [max_101, pow_zero, mul_zero, zero_add]
      omega
    · have := Nat.le_mul_of_pos_right (max_101 G g) hg
      omega
  have d3 : polynomial_index_count G g ≤ G^[3] g := le_rfl
  have determinant_product_equations_of_pos : max_101 G g ≤ G^[4] g := hG.pow_le_span_bounded_monomials d3 (hG.le_iterate_of_growth 3 g)
  have det_102 : max_101 G g * g ≤ G^[5] g := hG.mat_101 determinant_product_equations_of_pos (hG.le_iterate_of_growth 4 g)
  have dominates_ackermann_of_graded_generators : max_101 G g * g + polynomial_index_count G g ≤ G^[6] g := hG.lev_100 det_102 (hG.up d3 (by norm_num))
  have trace_matrix_mul_vec_eq_zero : polynomial_complexity_bound_of_functions G g ≤ G^[7] g := hG.apply_le_iterate_succ dominates_ackermann_of_graded_generators
  have number_field_eq : genus_bound_of_growth G g ≤ G^[8] g := hG.apply_le_iterate_succ trace_matrix_mul_vec_eq_zero
  have hierarchy_le_of_domain_vector : 2 * genus_bound_of_growth G g ≤ G^[9] g := hG.mat_101 (c (n := 2) (i := 8) (by norm_num) (by norm_num)) number_field_eq
  have h_le_4510 : 2 * genus_bound_of_growth G g + 1 ≤ G^[10] g := hG.lev_100 hierarchy_le_of_domain_vector (c (n := 1) (i := 9) (by norm_num) (by norm_num))
  have h_loc_24637 : genus_bound_of_growth G g + 1 ≤ G^[10] g :=
    hG.up (hG.lev_100 number_field_eq (c (n := 1) (i := 8) (by norm_num) (by norm_num))) (by norm_num)
  have p11 : (2 * genus_bound_of_growth G g + 1) ^ (genus_bound_of_growth G g + 1) ≤ G^[11] g := hG.pow_le_span_bounded_monomials h_le_4510 h_loc_24637
  have h_le_2049 : 2 * (2 * genus_bound_of_growth G g + 1) ^ (genus_bound_of_growth G g + 1) ≤ G^[12] g :=
    hG.mat_101 (c (n := 2) (i := 11) (by norm_num) (by norm_num)) p11
  have h_le_7086 : 2 * (2 * genus_bound_of_growth G g + 1) ^ (genus_bound_of_growth G g + 1) + 2 ≤ G^[13] g :=
    hG.lev_100 h_le_2049 (c (n := 2) (i := 12) (by norm_num) (by norm_num))
  have h_loc_19949 : G (2 * (2 * genus_bound_of_growth G g + 1) ^ (genus_bound_of_growth G g + 1) + 2) +
      (2 * genus_bound_of_growth G g + 1) ^ (genus_bound_of_growth G g + 1) ≤ G^[15] g :=
    hG.lev_100 (hG.apply_le_iterate_succ h_le_7086) (hG.up p11 (by norm_num))
  have h_le_6573 : degree_bound_of_growth G g ≤ G^[16] g := hG.apply_le_iterate_succ h_loc_19949
  have h_le_6009 : degree_bound_of_growth G g + 2 ≤ G^[17] g := hG.lev_100 h_le_6573 (c (n := 2) (i := 16) (by norm_num) (by norm_num))
  have h_le_6802 : degree_bound_of_growth G g + 4 ≤ G^[17] g := hG.lev_100 h_le_6573 (c (n := 4) (i := 16) (by norm_num) (by norm_num))
  have h_le_4725 : coset_polynomial_size G g ≤ G^[19] g := hG.apply_le_iterate_succ (hG.pow_le_span_bounded_monomials h_le_6009 h_le_6802)
  have h_lt_260 : 2 * degree_bound_of_growth G g ≤ G^[17] g := hG.mat_101 (c (n := 2) (i := 16) (by norm_num) (by norm_num)) h_le_6573
  have h_le_8213 : 2 * degree_bound_of_growth G g + 1 ≤ G^[18] g := hG.lev_100 h_lt_260 (c (n := 1) (i := 17) (by norm_num) (by norm_num))
  have h_le_80 : max_101 G g + 1 ≤ G^[17] g :=
    hG.up (hG.lev_100 determinant_product_equations_of_pos (c (n := 1) (i := 4) (by norm_num) (by norm_num))) (by norm_num)
  have h_le_3702 : (max_101 G g + 1) ^ g ≤ G^[19] g := hG.up (hG.pow_le_span_bounded_monomials h_le_80 (hG.le_iterate_of_growth 17 g)) (by norm_num)
  have h_le_7285 : (2 * degree_bound_of_growth G g + 1) ^ g ≤ G^[19] g := hG.pow_le_span_bounded_monomials h_le_8213 (hG.le_iterate_of_growth 18 g)
  have h_le_6258 : (max_101 G g + 1) ^ g * (2 * degree_bound_of_growth G g + 1) ^ g + 1 ≤ G^[21] g :=
    hG.lev_100 (hG.mat_101 h_le_3702 h_le_7285) (c (n := 1) (i := 20) (by norm_num) (by norm_num))
  refine ⟨l1.le, exi_119.le, by omega, by omega, by omega, exists_affine_fourth_power_repr.le, count_le_succ_height_mul_pi.le, by omega, by omega, by omega,
    hL.le h_le_4725 (by norm_num), hL.le h_lt_260 (by norm_num), hL.le h_le_6258 (by norm_num)⟩

end finite_place_bound_2
end Corollaries_1.LogCotangent_1

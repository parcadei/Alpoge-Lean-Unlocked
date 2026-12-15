import P.IsWeightedHomogeneousRename_M18250
import P.MemWeightFiltrationMono_M61570
import P.WeightMapDomain_M22378
import P.WeightedHomogeneousPow_M68125
import P.MemBinaryPadicWeightFiltrationOfLe_M60646
import P.FgAdjoinAndIsTranscendenceBasis_M04365

noncomputable section
namespace w_arith.D
open Polynomial Ari_102.Pri_101.PolynomialElimination_2
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

theorem degree_sum_le_polynomial_bound {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    2 * cross_ratios_in_subfield a N * (a * N * (N - 1)) + 3 * degree_sum_le_cubic_bound a N + 2 + (cross_ratios_in_subfield a N * (a * N * (N - 1)) + degree_sum_le_cubic_bound a N) ≤ polynomial_degree_bound_1 a N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hM : 1 ≤ M := by omega
  simp only [cross_ratios_in_subfield, degree_sum_le_cubic_bound, polynomial_degree_bound_1, Nat.add_sub_cancel]
  have h1 : a * (M + 1) ^ 2 ≤ a ^ 2 * (M + 1) ^ 4 := by
    have : 1 ≤ a * (M + 1) ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc a * (M + 1) ^ 2 ≤ (a * (M + 1) ^ 2) * (a * (M + 1) ^ 2) := Nat.le_mul_of_pos_right _ this
      _ = a ^ 2 * (M + 1) ^ 4 := by ring
  have h2 : a * M ≤ a ^ 2 * (M + 1) ^ 4 := by
    calc a * M ≤ a * (M + 1) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ _ := h1
  nlinarith [h1, h2]

theorem ternary_substitution_identity {K : Type} [CommRing K] (f : MvPolynomial (Fin 2) K) :
    block_polynomial_hom K (block_matrix_eval K (MvPolynomial.rename ![(0 : Fin 3), 2] f)) =
      MvPolynomial.aeval ![MvPolynomial.X (scalar_tower_polynomial_comparison 0 0), MvPolynomial.X (scalar_tower_polynomial_comparison 2 0)] f := by
  have h : (block_polynomial_hom K).comp ((block_matrix_eval K).comp (MvPolynomial.rename ![(0 : Fin 3), 2])) =
      MvPolynomial.aeval ![MvPolynomial.X (scalar_tower_polynomial_comparison 0 0), MvPolynomial.X (scalar_tower_polynomial_comparison 2 0)] := by
    refine MvPolynomial.algHom_ext fun i => ?_
    fin_cases i <;> simp [block_polynomial_hom, block_matrix_eval, three_to_five_index]
  exact DFunLike.congr_fun h f

theorem specialization_homogeneous_of_weighted_coeffs (hW : polynomial_identity_condition_3) (hP : polynomial_degree_condition_31) (hF : polynomial_specialization_condition_122)
    (hR : ∀ (K : Type) [Field K] (a N w : ℕ) (G H : (OrthogonalTripotentDecomposition K)[X]), CommonFormallyEtaleHypersurfaceChart a N G →
      (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) → (∀ i, w < a * i → H.coeff i = 0) →
      (exists_residue_specialization G H).IsHomogeneous (N * w)) : filtered_nonvanishing_of_elimination := by
  intro h0 _ _ _ _ _ h5 abv_100 h7 h_loc_9582 h_loc_102 hlo_156 h_arg_12410 h_loc_5274 h_arg_11004 a N p _ hp G m0 ζ α β lam hG hD hei_103 hΔ hx hm hrel
  have ha : 1 ≤ a := hD.a1
  have hN : 2 ≤ N := hD.N2
  have h12 : 12 * a * N ^ 2 < p := by
    refine lt_of_le_of_lt ?_ hp
    unfold polynomial_degree_bound_1 degree_sum_le_cubic_bound cross_ratios_in_subfield
    nlinarith [Nat.zero_le (a * N ^ 2 * (a * N)), Nat.zero_le (a * (N - 1)), Nat.zero_le (a ^ 2 * N ^ 4)]
  obtain ⟨hhom, log_height_nat_cast_le_finrank_mul, h_loc_6245, h_prime, exi_115, house_zero_2, exists_weighted_homogeneous_monic_relation, h_loc_16210⟩ := hW p (padic_matrix_set_transform p) a N G m0 ζ hG
  obtain ⟨C0, analytic_geometry, hc0, hc1, h_loc_9808⟩ := h7 p (padic_matrix_set_transform p) a (a * N) (to_trivariate_polynomial G) hhom
  have h_le_8207 : Lift p (padic_matrix_set_transform p) a N G C0 := ⟨hG, ⟨α, β, lam, hD⟩, hei_103, analytic_geometry, hc1, h_loc_9808⟩
  obtain ⟨b, h_loc_19655⟩ := h_loc_9582 p (padic_matrix_set_transform p) a N G C0 h_le_8207
  have h_loc_15054 : (exists_residue_specialization (G.map (MvPolynomial.map witt_constant_coeff_1)) (derivative (G.map (MvPolynomial.map witt_constant_coeff_1)))).IsHomogeneous
      (a * N * (N - 1)) := by
    have h := hR (padic_matrix_set_transform p) a N (a * (N - 1)) _ _ hD.form (is_homogeneous_coeff_derivative hD.form)
      (derivative_coeff_zero_of_weight_lt hD.form)
    rwa [show N * (a * (N - 1)) = a * N * (N - 1) by ring] at h
  have h_ne_zero_699 : MvPolynomial.eval (witt_coordinate_array ζ) (block_matrix_eval (padic_matrix_set_transform p) (to_trivariate_polynomial (G.map (MvPolynomial.map witt_constant_coeff_1)))) = 0 := by
    have h := house_zero_2 (hrel 0) 0 (by norm_num)
    unfold witt_polynomial_component at h
    rwa [hc0, log_height_nat_cast_le_finrank_mul] at h
  have polynomial_condition_6 := house_zero_2 (hrel 0) 1 (by norm_num)
  have hx' : witt_coordinate_array ζ (0, 0) ≠ 0 := hx
  have h_loc_21985 : MvPolynomial.eval ![witt_coordinate_array ζ (0, 0), witt_coordinate_array ζ (2, 0)]
      (exists_residue_specialization (G.map (MvPolynomial.map witt_constant_coeff_1)) (derivative (G.map (MvPolynomial.map witt_constant_coeff_1)))) ≠ 0 := hΔ
  obtain ⟨h_arg_12129, h_loc_18451, h_arg_7061, h_arg_9909, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := exists_bounded_degree_rename p (padic_matrix_set_transform p) a N G C0 b (witt_coordinate_array ζ) h_le_8207 hhom h_loc_19655 h_loc_15054
  obtain ⟨hat, h_ne_zero_111, hg⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings h_ne_zero_699 hx' h_loc_21985
  obtain ⟨q, qs, definable_chart_fiber_condition, R, R', h_loc_4793, h_loc_22687, eva_108⟩ := h5 (padic_matrix_set_transform p) p a N _ b _ _ h_loc_19655 h12 _ _
    (MvPolynomial.eval (witt_coordinate_array ζ) (adjoint_mem_and_neg_eigenvalue p) / witt_coordinate_array ζ (0, 0) ^ (2 * p)) hat h_ne_zero_111
  have h_le_4991 : WeightedIrreducibilityBounds p a N 0 R R' :=
    ⟨(h0 (padic_matrix_set_transform p) a).2.2.1 _ _ _ (by omega) h_loc_22687.1, (h0 (padic_matrix_set_transform p) a).2.2.1 _ _ _ (by omega) h_loc_22687.2⟩
  obtain ⟨q', h_arg_14021, h_arg_8318, h_arg_11636, hq', h_arg_3990, h_arg_11719⟩ := abv_100 (padic_matrix_set_transform p) p a N _ b _ _ h_loc_19655 h12 q qs definable_chart_fiber_condition R R' h_loc_4793 h_le_4991
  obtain ⟨h_loc_6632, h_loc_25165, h_arg_7861⟩ := h_loc_102 p (padic_matrix_set_transform p) a N G C0 b h_le_8207 h12 h_loc_19655 q' h_arg_14021 h_arg_8318 R R' h_arg_11636 h_loc_22687 hq' h_arg_3990 h_arg_11719
  have h_ne_zero_983 := h_arg_7861 (witt_coordinate_array ζ) h_ne_zero_699 polynomial_condition_6 hx' h_loc_21985 eva_108
  have hg0 : block_derivation p (padic_matrix_set_transform p) (block_matrix_eval (padic_matrix_set_transform p) (to_trivariate_polynomial (G.map (MvPolynomial.map witt_constant_coeff_1)))) ≠ 0 := by
    intro h; apply hg; rw [h, map_zero]
  obtain ⟨P, A, inverse_matrix_relations, decode_assignment, h_loc_15897, h_arg_14505, h_loc_19951, hA, h_loc_1940, number_field_polynomial_4⟩ := hP p (padic_matrix_set_transform p) a N (a * N * (N - 1)) _ (witt_polynomial_component p (padic_matrix_set_transform p) G 1)
    (bounded_ideal_neighborhood p a N q' h_arg_14021 h_arg_8318) _ hlo_156 h_arg_12410 h_loc_5274 ha (by omega) hg0 h_arg_12129 h_loc_18451 h_arg_7061 h_arg_9909 h_loc_6632 h_loc_15054 h_loc_25165
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_loc_17362 := exists_weighted_homogeneous_monic_relation ha _ P h_loc_15897
  have form_nonneg_of_mem : ((p * degree_sum_le_cubic_bound a N : ℕ) : ℝ) / p = degree_sum_le_cubic_bound a N := by
    push_cast; field_simp
  rw [form_nonneg_of_mem] at h_loc_17362
  have h_loc_11972 : ∀ (e : ℕ) (E : block_matrix_data (padic_matrix_set_transform p)), E.IsWeightedHomogeneous (exponent_table a p) e →
      e ≤ p * (cross_ratios_in_subfield a N * (a * N * (N - 1)) + degree_sum_le_cubic_bound a N) →
      block_polynomial_hom (padic_matrix_set_transform p) E ∈ weight_filtration_1 p not_independent_of_single_generator (padic_matrix_set_transform p) 1 ((cross_ratios_in_subfield a N * (a * N * (N - 1)) + degree_sum_le_cubic_bound a N : ℕ) : ℝ) := by
    intro e E hE he
    refine meb_100 (exists_weighted_homogeneous_monic_relation ha e E hE).2 ?_
    rw [div_le_iff₀ hp0]
    have : (e : ℝ) ≤ ((p * (cross_ratios_in_subfield a N * (a * N * (N - 1)) + degree_sum_le_cubic_bound a N) : ℕ) : ℝ) := by exact_mod_cast he
    push_cast at this ⊢
    linarith
  have h_loc_12689 : block_polynomial_hom (padic_matrix_set_transform p) (block_matrix_eval (padic_matrix_set_transform p) (to_trivariate_polynomial (G.map (MvPolynomial.map witt_constant_coeff_1)))) =
      (witt_coordinate_pair_2 p (padic_matrix_set_transform p) G m0 0).coeff 0 := by
    rw [← h_loc_6245 0 (by norm_num)]
    unfold witt_polynomial_component
    rw [hc0, log_height_nat_cast_le_finrank_mul]
  have heq := congrArg (block_polynomial_hom (padic_matrix_set_transform p)) h_loc_19951
  simp only [map_mul, map_pow, map_add] at heq
  rw [ternary_substitution_identity, h_loc_12689, h_loc_6245 1 (by norm_num), pow_mul (block_polynomial_hom (padic_matrix_set_transform p) (MvPolynomial.X (0, 0))), ← h_loc_16210] at heq
  have h_loc_22109 := hF p (padic_matrix_set_transform p) (witt_coordinate_pair_2 p (padic_matrix_set_transform p) G m0) (witt_constant_coeff_1 m0) _ (block_polynomial_hom _ P) (block_polynomial_hom _ A) (block_polynomial_hom _ inverse_matrix_relations) (block_polynomial_hom _ decode_assignment)
    (a * N * (N - 1)) (cross_ratios_in_subfield a N) (degree_sum_le_cubic_bound a N) (cross_ratios_in_subfield a N * (a * N * (N - 1)) + degree_sum_le_cubic_bound a N) (polynomial_degree_bound_1 a N) h_arg_11004 hm h_prime h_loc_15054 hei_103
    h_loc_17362.2 (h_loc_11972 _ A hA (Nat.sub_le _ _)) (h_loc_11972 _ inverse_matrix_relations h_loc_1940 (Nat.sub_le _ _)) (h_loc_11972 _ decode_assignment number_field_polynomial_4 (Nat.sub_le _ _)) heq
    (by unfold polynomial_degree_bound_1; omega) (degree_sum_le_polynomial_bound ha hN)
  refine ⟨block_polynomial_hom _ P, meb_100 h_loc_17362.2 (by exact_mod_cast (by unfold polynomial_degree_bound_1; omega : degree_sum_le_cubic_bound a N ≤ polynomial_degree_bound_1 a N)), h_loc_17362.1,
    h_loc_22109, ?_⟩
  rw [exi_115, h_arg_14505 _ h_ne_zero_699]
  exact mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ h_ne_zero_983)

theorem multivariate_polynomial_criterion_24 : filtered_nonvanishing_of_elimination :=
  specialization_homogeneous_of_weighted_coeffs multivariate_polynomial_criterion_7 block_polynomial_estimate multivariate_polynomial_comparison fun _ _ _ _ _ _ _ hG hH h_le_7456 => residue_specialization_homogeneous hG hH h_le_7456

end w_arith.D

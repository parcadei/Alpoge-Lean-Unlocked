import P.FiniteOfSeparatingValuations_M72322
import P.HomogeneousBoundProdPow_M07551
import P.ExistsRingMapsWithNilpotentImages_M62718

set_option autoImplicit false
namespace is_admissible_matrix.period_block_projection
open SiegelGeometry differentiable_function_integral_estimate PolynomialMatrix_4
open PolynomialMatrix_4.U (ackermann_step_le)

theorem prime_bound_of_valuation_reduction {m x k n a : ℕ} (uniform_arithmetic_bounds : ContainsSpecialLinear_1 x) (hn : U.A m x k n) (h : U.A m x k a) : U.A m x (k + 3) (E n a) :=
  (U.error_le_of_box_approximation n a).trans (U.A.bounded_aeval_of_common_denominator uniform_arithmetic_bounds (Le.add (Le.measure_singleton_eq_zero h) (Le.mul Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero hn)))).le_succ_of_le_ack
theorem admissible_matrix_card_bound {m x k g r M : ℕ} (uniform_arithmetic_bounds : ContainsSpecialLinear_1 x) (hg : U.A m x k g) (hr : U.A m x k r) (hM : U.A m x k M) :
    U.A m x (k + 2) (Fintype.card (is_admissible_complex_matrix g r M)) := (differentiable_function_integral_estimate.subfield_descent.card_admissible_matrix_le g r M).trans (U.A.bounded_aeval_of_common_denominator uniform_arithmetic_bounds (Le.mul
      (Le.add (Le.mul (Le.measure_singleton_eq_zero hr) (Le.measure_singleton_eq_zero hr)) Le.exists_exponential_counting_parameters) (Le.pow (Le.measure_singleton_eq_zero hM) (Le.add (Le.measure_singleton_eq_zero hg) (Le.measure_singleton_eq_zero hg)))))

theorem separating_levels_of_arithmetic_bounds (lm : ∀ g M, Ari_100 7 g M → SeparatingLevelCoordinates g M ∧ complex_parameter_condition_1 g M) (eq : finite_polynomial_family_for_frames) (z : square_corner_polynomial_hypothesis_1) (finite_of_separating_valuations : witt_lift_matrix_condition) (key : arithmetic_family_specialization_condition) {g r M : ℕ} (lv : Ari_100 9 g M)
    (e : ℕ) (V : Set (WittCoordinateLift (g + r))) (hV : valuation_tuple_equivalent M V) (he : theta_family_bound (co M) (mollify_support_and_fderiv M V) e V) : locus_degree_bound M (ack 6 (e + (M + r) + 40)) V := by
  have uniform_arithmetic_bounds : ContainsSpecialLinear_1 (e + (M + r)) := lv.indexed_integral_expression.mono (by omega)
  have polynomial_size_bound_5 := lv.standard_growth_le
  have commute_ad : ∀ {k}, U.A 0 (e + (M + r)) k e := U.A.measure_singleton_eq_zero (by omega)
  have xM : ∀ {k}, U.A 0 (e + (M + r)) k M := U.A.measure_singleton_eq_zero (by omega)
  have conditional_height_data : ∀ {k}, U.A 0 (e + (M + r)) k g := U.A.measure_singleton_eq_zero (by omega)
  have real_coordinates : ∀ {k}, U.A 0 (e + (M + r)) k r := U.A.measure_singleton_eq_zero (by omega)
  generalize e + (M + r) = x at uniform_arithmetic_bounds commute_ad xM conditional_height_data real_coordinates ⊢
  have nm : ∀ {k} a, a ≤ 65536 → U.A 0 x k a := fun a h => U.A.measure_singleton_eq_zero (h.trans uniform_arithmetic_bounds)
  have definable_bounded_exists : U.A 0 x 2 (Fintype.card (is_admissible_complex_matrix g r M)) := admissible_matrix_card_bound uniform_arithmetic_bounds conditional_height_data real_coordinates xM
  obtain ⟨j, hj, xj⟩ : ∃ j, exists_bounded_conjugate_cocharacter (Fintype.card (is_admissible_complex_matrix g r M)) e + (g + r) ^ 2 < j ∧ U.A 0 x 4 j :=
    ⟨_, Nat.lt_succ_self _, U.A.bounded_aeval_of_common_denominator uniform_arithmetic_bounds (Le.add (Le.add (Le.mul (Le.measure_singleton_eq_zero definable_bounded_exists) (Le.pow (Le.add (Le.measure_singleton_eq_zero commute_ad) Le.exists_exponential_counting_parameters)
      (Le.add (Le.measure_singleton_eq_zero definable_bounded_exists) Le.exists_exponential_counting_parameters))) (Le.pow (Le.add (Le.measure_singleton_eq_zero conditional_height_data) (Le.measure_singleton_eq_zero real_coordinates)) Le.exists_exponential_counting_parameters)) (Le.exists_exponential_counting_parameters (a := 1)))⟩
  have h_loc_23127 : U.A 0 x 6 (g * j) := U.A.bounded_aeval_of_common_denominator uniform_arithmetic_bounds (Le.mul (Le.measure_singleton_eq_zero conditional_height_data) (Le.measure_singleton_eq_zero xj))
  have xR : U.A 0 x 6 (r * j) := U.A.bounded_aeval_of_common_denominator uniform_arithmetic_bounds (Le.mul (Le.measure_singleton_eq_zero real_coordinates) (Le.measure_singleton_eq_zero xj))
  have row_state_condition : U.A 0 x 8 (g * j + r * j) := U.A.bounded_aeval_of_common_denominator uniform_arithmetic_bounds (Le.add (Le.measure_singleton_eq_zero h_loc_23127) (Le.measure_singleton_eq_zero xR))
  obtain ⟨N, h_le_6819, d1, exists_square_decomposition_of_quartic⟩ : ∃ N, U.A 0 x 13 N ∧ M ∣ N ∧ Ari_100 9 (g * j) N :=
    ⟨M * (E 9 (g * j + 65536)).factorial, U.A.bounded_aeval_of_common_denominator uniform_arithmetic_bounds (Le.mul (Le.measure_singleton_eq_zero xM) (Le.norm_group_error_le (Le.measure_singleton_eq_zero (prime_bound_of_valuation_reduction (k := 8) uniform_arithmetic_bounds (nm 9 (by norm_num))
      (U.A.bounded_aeval_of_common_denominator uniform_arithmetic_bounds (Le.add (Le.measure_singleton_eq_zero h_loc_23127) Le.exists_exponential_counting_parameters)))))), dvd_mul_right _ _, Nat.mul_pos lv.1 (Nat.factorial_pos _), dvd_mul_left _ _⟩
  have l1 := lv.galois_prime_set_estimate exists_square_decomposition_of_quartic.1 d1
  have scaled_product_le_constant : U.A 0 x 16 (E 95 N) := prime_bound_of_valuation_reduction uniform_arithmetic_bounds (nm 95 (by norm_num)) h_le_6819
  have q := eq g N (l1.mono (by norm_num) le_rfl) r _
    ⟨scaled_product_le_constant, (U.A.bounded_aeval_of_common_denominator (k := 14) uniform_arithmetic_bounds (Le.add (Le.measure_singleton_eq_zero conditional_height_data) (Le.measure_singleton_eq_zero real_coordinates)) : U.A 0 x 16 _)⟩
  have up : ∀ {a}, U.A 0 x 16 a → a ≤ E 9 (ack (0 + 6) (x + 16)) := fun h => h.trans (le_expansion 9 _)
  have x0 : U.A 0 x 19 (E 9 (ack (0 + 6) (x + 16))) := prime_bound_of_valuation_reduction uniform_arithmetic_bounds (nm 9 (by norm_num)) le_rfl
  generalize E 9 (ack (0 + 6) (x + 16)) = R at q up x0
  have h_loc_15954 : U.A 0 x 25 (E (700 * ((g * j + r * j) ^ 2 + 3)) (E 3 R)) :=
    prime_bound_of_valuation_reduction (k := 22) uniform_arithmetic_bounds (U.A.bounded_aeval_of_common_denominator (k := 20) uniform_arithmetic_bounds (Le.mul Le.exists_exponential_counting_parameters (Le.add (Le.pow (Le.measure_singleton_eq_zero row_state_condition.mono) Le.exists_exponential_counting_parameters) Le.exists_exponential_counting_parameters)))
      (prime_bound_of_valuation_reduction uniform_arithmetic_bounds (nm 3 (by norm_num)) x0)
  obtain ⟨Θ, ⟨⟨k, h1, h2⟩, h3⟩, h4⟩ := key g r j M N e R _ V (lm g M (lv.mono (by norm_num) le_rfl)).1
    (lm g M (lv.mono (by norm_num) le_rfl)).2 (lm g N (l1.mono (by norm_num) le_rfl)).1
    (fun i hi => (lm _ N (exists_square_decomposition_of_quartic.mono (by norm_num) (Nat.mul_le_mul_left g hi))).1) d1 (up (nm _ le_rfl)) hj (up xj.mono) (up commute_ad)
    (up h_le_6819.mono) (up definable_bounded_exists.mono) (up (admissible_matrix_card_bound uniform_arithmetic_bounds conditional_height_data real_coordinates h_le_6819).mono) (up (admissible_matrix_card_bound uniform_arithmetic_bounds h_loc_23127.mono xR.mono h_le_6819).mono) q
    ((le_expansion 3 R).trans (le_expansion _ _)) hV he fun w hw => finite_of_separating_valuations z _ N exists_square_decomposition_of_quartic (lm _ N (exists_square_decomposition_of_quartic.mono (by norm_num) le_rfl)).1 _ w _
      ⟨(up scaled_product_le_constant).trans (le_expansion 3 R), (up row_state_condition.mono).trans (le_expansion 3 R)⟩ (hw.trans (exp_bound_mono (by norm_num) R))
  exact ⟨Θ, ⟨⟨k, h1.trans (prime_bound_of_valuation_reduction uniform_arithmetic_bounds (nm 6 (by norm_num)) h_loc_15954).mono, h2⟩, h3⟩, h4⟩

theorem period_projection_of_finite_system (l : ComplexMatrixIdentities) (fb : ComplexMatrixHypotheses) (exists_nonzero_specialization_factor : valuative_field_condition_2) : polynomial_family_condition_36 := by
  intro lm eq dg z finite_of_separating_valuations key trace_sum_mul_of_commute g M lv r δ V hV
  obtain ⟨bM, base_le_threshold, s⟩ := exists_nonzero_specialization_factor g M lv
  have polynomial_size_bound_5 := lv.standard_growth_le
  have uniform_arithmetic_bounds : ContainsSpecialLinear_1 (M + r) := bM.mono (Nat.le_add_right _ _)
  obtain ⟨D, e, lie_representation_subquotient, d2⟩ := exists_bounded_theta_encoding (r := r) l fb (lm g M base_le_threshold).1 (uniform_arithmetic_bounds.E 95)
    ⟨bound_mono_right 95 (Nat.le_add_right _ _), exists_alg_hom_of_relations 95 (Nat.add_le_add_right polynomial_size_bound_5 r)⟩
  have polynomial_matrix_data_1 := (uniform_arithmetic_bounds.E 95).E 1
  have d := theta_family_bound_mono e d2 ((dg g M base_le_threshold r ⊥ D _ lie_representation_subquotient _).2 _ (s r ⊥ D).1.top ((s r ⊥ D).2 _ lie_representation_subquotient.1))
  rw [show D.exists_valuation_comparison_family = F.exists_valuation_comparison_family (co M) from weighted_eval_image e d2 _] at d
  have t := trace_sum_mul_of_commute g r M _ (fun e => ack 6 (e + (M + r) + 40)) (lm g M base_le_threshold).1 (polynomial_matrix_data_1.E 31)
    (exists_alg_hom_of_relations 31 ((Fintype.card_congr e).symm.trans_le ((Fintype.card_fin _).trans_le lie_representation_subquotient.2.1)))
    (A.theta_family_bound.mono d (con_101 polynomial_matrix_data_1 (Le.pow (Le.add (Le.measure_singleton_eq_zero (up le_rfl)) Le.exists_exponential_counting_parameters) (Le.measure_singleton_eq_zero le_rfl))))
    (fun a b h => ack_le_ack le_rfl (by omega)) (fun x => le_trans (by omega) (lt_ack_right 6 _).le)
    (separating_levels_of_arithmetic_bounds lm eq z finite_of_separating_valuations key lv) δ V hV
  refine ⟨_, ?_, t⟩
  rw [exp_iterate_add, exp_iterate_add, add_assoc δ]
  clear t d polynomial_matrix_data_1 lie_representation_subquotient
  generalize M + r = x at uniform_arithmetic_bounds ⊢
  have it : ∀ y, ContainsSpecialLinear_1 y → x ≤ y → ∀ n, U.A 1 y (7 * n) ((fun e => E 1 (ack 6 (E 1 e + x + 40)))^[n] y) := fun y h_loc_18709 my n => by
    induction n with
    | zero => exact U.A.measure_singleton_eq_zero le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact U.A.decode_assignment h_loc_18709 (U.A.bounded_aeval_of_common_denominator h_loc_18709 (Le.add (Le.add (Le.measure_singleton_eq_zero (U.A.decode_assignment h_loc_18709 ih)) (Le.measure_singleton_eq_zero (U.A.measure_singleton_eq_zero my))) Le.exists_exponential_counting_parameters)).le_succ_of_le_ack
  have exists_common_pullback_ring : ContainsSpecialLinear_1 (δ + x) := uniform_arithmetic_bounds.mono (Nat.le_add_left _ _)
  have filtration_height_data : U.A 0 (δ + x) 3 (E (31 + 1 + 95) x) :=
    prime_bound_of_valuation_reduction exists_common_pullback_ring (U.A.measure_singleton_eq_zero (le_trans (by norm_num) exists_common_pullback_ring)) (U.A.measure_singleton_eq_zero (Nat.le_add_left _ _))
  have lb := le_expansion (31 + 1 + 95) x
  generalize E (31 + 1 + 95) x = b at filtration_height_data lb ⊢
  have my : x ≤ δ + E 1 b := (lb.trans (le_expansion 1 b)).trans (Nat.le_add_left _ _)
  have h0 := it _ (uniform_arithmetic_bounds.mono my) my (b + 2)
  refine (U.A.bounded_aeval_of_common_denominator (uniform_arithmetic_bounds.mono my) (Le.mul (Le.measure_singleton_eq_zero h0) (Le.measure_singleton_eq_zero h0))).trans ?_
  have h2 : U.A 0 (δ + x) 7 (δ + E 1 b + (7 * (b + 2) + 2)) :=
    U.A.bounded_aeval_of_common_denominator exists_common_pullback_ring (Le.add (Le.add (Le.measure_singleton_eq_zero (U.A.measure_singleton_eq_zero (Nat.le_add_right δ x))) (Le.measure_singleton_eq_zero (U.A.decode_assignment exists_common_pullback_ring filtration_height_data)))
      (Le.add (Le.mul Le.exists_exponential_counting_parameters (Le.add (Le.measure_singleton_eq_zero filtration_height_data.mono) Le.exists_exponential_counting_parameters)) Le.exists_exponential_counting_parameters))
  generalize δ + E 1 b + (7 * (b + 2) + 2) = y at h2 ⊢
  obtain ⟨w, hw⟩ : ∃ w, δ + x = w + 1 + 1 := ⟨δ + x - 2, by have : 65536 ≤ δ + x := exists_common_pullback_ring; omega⟩
  rw [hw] at h2 ⊢
  refine ackermann_step_le 7 (h2.trans ((ack_le_ack (show 0 + 6 ≤ 7 by norm_num) le_rfl).trans (ackermann_step_le 7 ?_)))
  exact le_trans (by omega) (Nat.succ_le_of_lt (add_lt_ack (7 + 1) w))

end is_admissible_matrix.period_block_projection
